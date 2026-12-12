import CausalLib.DoCalculus

/-! Structural intervention kernels and ancestral marginalization for full-DAG ID. -/

namespace CausalLib

namespace StructuralEquations

variable {V Ω : Type*} [Fintype V] [DecidableEq V] {State : V → Type*}
variable (S : StructuralEquations V State Ω)

/-- Additional interventions leave a vertex unchanged when their targets are
neither that vertex nor its ancestors after the baseline intervention. -/
theorem solve_override_eq_of_no_ancestor (I J : Intervention State) (ω : Ω)
    {v : V} (hn : v ∉ J.domain)
    (h : ∀ u ∈ J.domain, v ∉ (S.graph.cutIncoming I.domain).descendants u) :
    S.solve (I.override J) ω v = S.solve I ω v := by
  let G := S.graph.cutIncoming I.domain
  have unchanged : ∀ n v, S.rank v = n → v ∉ J.domain →
      (∀ u ∈ J.domain, v ∉ G.descendants u) →
      S.solve (I.override J) ω v = S.solve I ω v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv hn hd
      have hj : J v = none := by
        cases he : J v with
        | none => rfl
        | some a => exact False.elim (hn (by simp [Intervention.domain, he]))
      rw [S.solve_eq (I.override J), S.solve_eq I]
      cases hi : I v with
      | some a => simp [Intervention.override, hj, hi]
      | none =>
        simp only [Intervention.override, hj, hi, Option.none_or]
        apply congrArg (fun parents => S.equation v parents ω)
        funext u
        have edge : G.hasEdge u v = true := by
          change (S.graph.hasEdge u v && decide (v ∉ I.domain)) = true
          simp [u.property, Intervention.domain, hi]
        have hreach := G.hasEdge_mem_descendants edge
        apply ih (S.rank u) (hv ▸ S.parent_rank u v u.property) u rfl
        · exact fun hu => hd u hu hreach
        · exact fun w hw huw => hd w hw (G.descendants_trans huw hreach)
  exact unchanged _ v rfl hn h

end StructuralEquations

namespace CausalModel

universe u

variable {V L : Type u} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
variable {State : V → Type*} {Ω : Type*} [Fintype Ω]
variable (M : CausalModel V L State Ω)

/-- The intervention that fixes every observed coordinate outside a set. -/
def fixOutside (vertices : Finset V) (f : ∀ v, State v) : Intervention State :=
  fun v => if v ∈ vertices then none else some (f v)

/-- The ID kernel Q[S] at an assignment. Coordinates outside S are interventions. -/
noncomputable def kernelMass (vertices : Finset V) (f : ∀ v, State v) : ℝ :=
  M.law.prob (fun ω =>
    covariates (M.intervene (fixOutside vertices f) ω) vertices = covariates f vertices)

private theorem lift_fixOutside_domain (vertices : Finset V) (f : ∀ v, State v) :
    (M.liftIntervention (fixOutside vertices f)).domain =
      (Finset.univ \ vertices).map Function.Embedding.inl := by
  ext w
  cases w with
  | inl v => by_cases hv : v ∈ vertices <;>
      simp [Intervention.domain, liftIntervention, fixOutside, hv]
  | inr l => simp [Intervention.domain, liftIntervention, Finset.mem_map, Function.Embedding.inl]

private theorem lift_fixOutside_override {A B : Finset V} (hAB : A ⊆ B) (f : ∀ v, State v) :
    (M.liftIntervention (fixOutside B f)).override
      (M.liftIntervention (Intervention.assign (B \ A) (covariates f (B \ A)))) =
      M.liftIntervention (fixOutside A f) := by
  funext w
  cases w with
  | inr l => rfl
  | inl v =>
    by_cases hb : v ∈ B
    · by_cases ha : v ∈ A <;>
        simp [Intervention.override, liftIntervention, fixOutside, Intervention.assign,
          covariates, ha, hb]
    · have ha : v ∉ A := fun ha => hb (hAB ha)
      simp [Intervention.override, liftIntervention, fixOutside, Intervention.assign, ha, hb]

/-- Solved values on an ancestral set agree before and after fixing the
remaining vertices in the current kernel. -/
theorem covariates_fixOutside_eq_of_ancestral {A B : Finset V} (hAB : A ⊆ B) (f : ∀ v, State v)
    (ancestral : ∀ j ∈ B \ A, ∀ v ∈ A, Sum.inl v ∉
      (M.equations.graph.cutIncoming ((Finset.univ \ B).map Function.Embedding.inl)).descendants
        (Sum.inl j)) (ω : Ω) :
    covariates (M.intervene (fixOutside A f) ω) A =
      covariates (M.intervene (fixOutside B f) ω) A := by
  let I := M.liftIntervention (fixOutside B f)
  let J := M.liftIntervention (Intervention.assign (B \ A) (covariates f (B \ A)))
  have he : I.override J = M.liftIntervention (fixOutside A f) :=
    M.lift_fixOutside_override hAB f
  funext v
  change M.equations.solve (M.liftIntervention (fixOutside A f)) ω (.inl ↑v) =
    M.equations.solve I ω (.inl ↑v)
  rw [← he]
  apply M.equations.solve_override_eq_of_no_ancestor I J ω
  · simp [J, Intervention.domain, liftIntervention, Intervention.assign, v.property]
  · intro j hj
    cases j with
    | inr l => simp [J, Intervention.domain, liftIntervention] at hj
    | inl j =>
      have hj' : j ∈ B \ A := Finset.mem_sdiff.mpr
        (by simpa [J, Intervention.domain, liftIntervention, Intervention.assign] using hj)
      simpa [I, M.lift_fixOutside_domain] using ancestral j hj' v v.property

/-- Sum a kernel over coordinates outside the query while keeping the
intervention fixed. -/
theorem prob_covariates_eq_sum_kernelMass {A B : Finset V} (hAB : A ⊆ B)
    [∀ v, Fintype (State v)] (f : ∀ v, State v) :
    M.law.prob (fun ω =>
      covariates (M.intervene (fixOutside B f) ω) A = covariates f A) =
      ∑ z : CovariateValues State (B \ A),
      M.kernelMass B (fun v => if h : v ∈ B \ A then z ⟨v, h⟩ else f v) := by
  classical
  rw [← M.law.prob_partition (Z := fun ω =>
    covariates (M.intervene (fixOutside B f) ω) (B \ A))]
  apply Finset.sum_congr rfl
  intro z _
  let f' : ∀ v, State v := fun v => if h : v ∈ B \ A then z ⟨v, h⟩ else f v
  have he : fixOutside B f' = fixOutside B f := by
    funext v
    by_cases h : v ∈ B
    · simp [fixOutside, h]
    · simp [fixOutside, f', h]
  change _ = M.law.prob (fun ω =>
    covariates (M.intervene (fixOutside B f') ω) B = covariates f' B)
  rw [he]
  apply M.law.prob_congr
  intro ω
  constructor
  · intro ⟨ha, hd⟩
    funext v
    by_cases hv : (v : V) ∈ A
    · simpa [f', hv, covariates] using congrFun ha ⟨v, hv⟩
    · have hv' : (v : V) ∈ B \ A := Finset.mem_sdiff.mpr ⟨v.property, hv⟩
      simpa [f', hv', hv, v.property, covariates] using congrFun hd ⟨v, hv'⟩
  · intro h
    constructor
    · funext v
      simpa [f', v.property, covariates] using congrFun h ⟨v, hAB v.property⟩
    · funext v
      obtain ⟨hb, ha⟩ := Finset.mem_sdiff.mp v.property
      simpa [f', hb, ha, covariates] using congrFun h ⟨v, hb⟩

/-- Ancestral marginalization, using the full DAG with incoming arrows into
the fixed observed coordinates removed. -/
theorem kernelMass_marginalize {A B : Finset V} (hAB : A ⊆ B) (f : ∀ v, State v)
    [∀ v, Fintype (State v)]
    (ancestral : ∀ j ∈ B \ A, ∀ v ∈ A, Sum.inl v ∉
      (M.equations.graph.cutIncoming ((Finset.univ \ B).map Function.Embedding.inl)).descendants
        (Sum.inl j)) :
    M.kernelMass A f = ∑ z : CovariateValues State (B \ A),
      M.kernelMass B (fun v => if h : v ∈ B \ A then z ⟨v, h⟩ else f v) := by
  rw [kernelMass]
  simp only [M.covariates_fixOutside_eq_of_ancestral hAB f ancestral]
  exact M.prob_covariates_eq_sum_kernelMass hAB f

@[simp] theorem fixOutside_univ (f : ∀ v, State v) :
    fixOutside Finset.univ f = Intervention.empty := by
  funext v
  simp [fixOutside, Intervention.empty]

@[simp] theorem kernelMass_univ [∀ v, Fintype (State v)] (f : ∀ v, State v) :
    M.kernelMass Finset.univ f = M.observationalDist.weight f := by
  unfold kernelMass observationalDist
  simp only [fixOutside_univ, intervene_empty, FiniteDistribution.map]
  apply M.law.prob_congr
  intro ω
  constructor
  · intro h
    funext v
    exact congrFun h ⟨v, Finset.mem_univ v⟩
  · intro h
    rw [h]

end CausalModel
end CausalLib
