import CausalLib.IDKernel
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Independent equation-level noise and the events underlying ID kernels. -/

namespace CausalLib

namespace FiniteDistribution

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Noise : I → Type*} [∀ i, Fintype (Noise i)]

/-- An event depends on a block if agreement on that block preserves the event. -/
def DependsOn (E : (∀ i, Noise i) → Prop) (B : Finset I) : Prop :=
  ∀ x y, (∀ i ∈ B, x i = y i) → (E x ↔ E y)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Noise i)] in
theorem DependsOn.mono {E : (∀ i, Noise i) → Prop} {A B : Finset I}
    (h : DependsOn E A) (hAB : A ⊆ B) : DependsOn E B :=
  fun x y he => h x y (fun i hi => he i (hAB hi))

omit [DecidableEq I] in
/-- The joint law of a finite family of independent noises. -/
noncomputable def independentProduct (localLaw : ∀ i, FiniteDistribution (Noise i)) :
    FiniteDistribution (∀ i, Noise i) := by
  classical
  refine ⟨fun ω => ∏ i, (localLaw i).weight (ω i),
    fun ω => Finset.prod_nonneg (fun i _ => (localLaw i).nonneg _), ?_⟩
  rw [← Fintype.prod_sum]
  simp [(localLaw _).total]

/-- Events supported on disjoint coordinate sets factor under independent noise. -/
theorem independentProduct_prob_and (localLaw : ∀ i, FiniteDistribution (Noise i))
    {E F : (∀ i, Noise i) → Prop} {A B : Finset I}
    (eA : DependsOn E A) (fB : DependsOn F B) (hAB : Disjoint A B) :
    (independentProduct localLaw).prob (fun x => E x ∧ F x) =
      (independentProduct localLaw).prob E * (independentProduct localLaw).prob F := by
  classical
  let p := independentProduct localLaw
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) Noise
  have inhabited : Nonempty (∀ i, Noise i) := by
    by_contra h
    haveI : IsEmpty (∀ i, Noise i) := not_nonempty_iff.mp h
    simpa using p.total
  let base := e (Classical.choice inhabited)
  let EA := fun x => E (e.symm (x, base.2))
  let FB := fun y => F (e.symm (base.1, y))
  have he (x : ∀ i, Noise i) : E x ↔ EA (e x).1 := by
    apply eA
    intro i hi
    simp [e, Equiv.piEquivPiSubtypeProd, hi]
  have hf (x : ∀ i, Noise i) : F x ↔ FB (e x).2 := by
    apply fB
    intro i hi
    have hn : i ∉ A := fun ha => Finset.disjoint_left.mp hAB ha hi
    simp [e, Equiv.piEquivPiSubtypeProd, hn]
  let wA := (independentProduct (fun i : {i // i ∈ A} => localLaw i)).weight
  let wB := (independentProduct (fun i : {i // i ∉ A} => localLaw i)).weight
  have wA_total : (∑ x, wA x) = 1 := (independentProduct (fun i : {i // i ∈ A} => localLaw i)).total
  have wB_total : (∑ y, wB y) = 1 := (independentProduct (fun i : {i // i ∉ A} => localLaw i)).total
  have factor (H : (∀ i : {i // i ∈ A}, Noise i) → Prop)
      (K : (∀ i : {i // i ∉ A}, Noise i) → Prop) :
      p.prob (fun x => H (e x).1 ∧ K (e x).2) =
        (∑ x, if H x then wA x else 0) * (∑ y, if K y then wB y else 0) := by
    unfold prob
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type (fun z => (if H z.1 then wA z.1 else 0) *
      (if K z.2 then wB z.2 else 0))]
    apply Fintype.sum_equiv e
    intro x
    have hw : p.weight x = wA (e x).1 * wB (e x).2 := by
      convert (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ A)
        (fun i => (localLaw i).weight (x i))).symm using 1 <;>
        simp [wA, wB, independentProduct, e, Equiv.piEquivPiSubtypeProd]
      left
      apply Finset.prod_congr _ (fun _ _ => rfl)
      ext; simp
    by_cases hh : H (e x).1 <;> by_cases hk : K (e x).2 <;> simp [hh, hk, hw]
  have both : p.prob (fun x => E x ∧ F x) = p.prob (fun x => EA (e x).1 ∧ FB (e x).2) :=
    p.prob_congr (fun x => and_congr (he x) (hf x))
  have left : p.prob E = p.prob (fun x => EA (e x).1 ∧ True) :=
    p.prob_congr (fun x => by simpa using he x)
  have right : p.prob F = p.prob (fun x => True ∧ FB (e x).2) :=
    p.prob_congr (fun x => by simpa using hf x)
  change p.prob (fun x => E x ∧ F x) = p.prob E * p.prob F
  rw [both, left, right, factor EA FB, factor EA (fun _ => True), factor (fun _ => True) FB]
  simp [wA_total, wB_total]

end FiniteDistribution

namespace DAG

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- Graph of dependencies when observed values are supplied as constants. -/
def responseGraph (D : DAG (V ⊕ L)) : DAG (V ⊕ L) :=
  D.cutOutgoing (Finset.univ.map Function.Embedding.inl)

/-- Equation noises that can affect fixed-parent responses in an observed set. -/
def responseNoiseSupport (D : DAG (V ⊕ L)) (S : Finset V) : Finset (V ⊕ L) :=
  Finset.univ.filter fun w => (match w with
    | .inl v => decide (v ∈ S)
    | .inr l => decide (∃ v ∈ S, Sum.inl v ∈ D.responseGraph.descendants (.inr l))) = true

@[simp] theorem inl_mem_responseNoiseSupport (D : DAG (V ⊕ L)) (S : Finset V) (v : V) :
    Sum.inl v ∈ D.responseNoiseSupport S ↔ v ∈ S := by simp [responseNoiseSupport]

@[simp] theorem inr_mem_responseNoiseSupport (D : DAG (V ⊕ L)) (S : Finset V) (l : L) :
    Sum.inr l ∈ D.responseNoiseSupport S ↔
      ∃ v ∈ S, Sum.inl v ∈ D.responseGraph.descendants (.inr l) := by
  simp [responseNoiseSupport]

theorem responseNoiseSupport_mono (D : DAG (V ⊕ L)) {A B : Finset V} (h : A ⊆ B) :
    D.responseNoiseSupport A ⊆ D.responseNoiseSupport B := by
  intro w hw
  cases w with
  | inl v => simpa using h ((D.inl_mem_responseNoiseSupport A v).mp hw)
  | inr l =>
    obtain ⟨v, hv, he⟩ := (D.inr_mem_responseNoiseSupport A l).mp hw
    exact (D.inr_mem_responseNoiseSupport B l).mpr ⟨v, h hv, he⟩

@[simp] theorem responseNoiseSupport_union (D : DAG (V ⊕ L)) (A B : Finset V) :
    D.responseNoiseSupport (A ∪ B) = D.responseNoiseSupport A ∪ D.responseNoiseSupport B := by
  ext w
  cases w <;> simp only [Finset.mem_union, inl_mem_responseNoiseSupport,
    inr_mem_responseNoiseSupport] <;> grind

@[simp] theorem responseGraph_hasEdge_inr (D : DAG (V ⊕ L)) (l : L) (v : V ⊕ L) :
    D.responseGraph.hasEdge (.inr l) v = D.hasEdge (.inr l) v := by
  change (D.hasEdge (.inr l) v && decide (Sum.inr l ∉
      (Finset.univ : Finset V).map Function.Embedding.inl)) = _
  simp [Finset.mem_map, Function.Embedding.inl]

@[simp] theorem responseGraph_hasEdge_inl (D : DAG (V ⊕ L)) (a : V) (b : V ⊕ L) :
    D.responseGraph.hasEdge (.inl a) b = false := by
  change (D.hasEdge (.inl a) b && decide (Sum.inl a ∉
      (Finset.univ : Finset V).map Function.Embedding.inl)) = _
  simp

end DAG

namespace CausalModel

universe u

variable {V L : Type u} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
variable {State : V → Type*} {Ω : Type*} [Fintype Ω]
variable (M : CausalModel V L State Ω)

/-- Evaluate one natural equation with every observed parent fixed at the
query assignment. Latent parents still follow their structural equations. -/
def fixedResponse (f : ∀ v, State v) (ω : Ω) (v : V) : State v :=
  M.equations.equation (.inl v)
    (fun u => M.equations.solve (M.liftIntervention (fixOutside ∅ f)) ω u) ω

/-- The simultaneous solution agrees with the target exactly when every
unfixed observed equation matches after fixing all observed values. -/
theorem kernel_event_iff_fixedResponse (S : Finset V) (f : ∀ v, State v) (ω : Ω) :
    covariates (M.intervene (fixOutside S f) ω) S = covariates f S ↔
      ∀ v ∈ S, M.fixedResponse f ω v = f v := by
  let I := M.liftIntervention (fixOutside S f)
  let J := M.liftIntervention (fixOutside ∅ f)
  let F := M.equations.solve I ω
  let G := M.equations.solve J ω
  have forced (v : V) : G (.inl v) = f v :=
    M.equations.solve_forced J ω (.inl v) (f v) (by simp [J, liftIntervention, fixOutside])
  constructor
  · intro h v hv
    have obs (v : V) : F (.inl v) = f v := by
      by_cases hs : v ∈ S
      · exact congrFun h ⟨v, hs⟩
      · exact M.equations.solve_forced I ω (.inl v) (f v)
          (by simp [I, liftIntervention, fixOutside, hs])
    have same : F = G := by
      apply M.equations.solution_unique J ω
      intro w
      cases w with
      | inl v => simpa [J, liftIntervention, fixOutside] using obs v
      | inr l => exact M.equations.solve_eq I ω (.inr l)
    have eqn := M.equations.solve_eq I ω (.inl v)
    change M.equations.equation (.inl v) (fun u => G u) ω = f v
    rw [← same, ← obs v]
    simpa [I, liftIntervention, fixOutside, hv] using eqn.symm
  · intro h
    have same : G = F := by
      apply M.equations.solution_unique I ω
      intro w
      cases w with
      | inr l => exact M.equations.solve_eq J ω (.inr l)
      | inl v =>
        by_cases hv : v ∈ S
        · simp only [I, liftIntervention, fixOutside, if_pos hv, forced v]
          exact (h v hv).symm
        · simpa [I, fixOutside, liftIntervention, hv] using forced v
    funext v
    exact (congrFun same.symm (.inl v)).trans (forced v)

theorem kernelMass_eq_response (S : Finset V) (f : ∀ v, State v) :
    M.kernelMass S f = M.law.prob (fun ω => ∀ v ∈ S, M.fixedResponse f ω v = f v) :=
  M.law.prob_congr (M.kernel_event_iff_fixedResponse S f)

theorem kernelMass_mono_sets {S T : Finset V} (h : S ⊆ T) (f : ∀ v, State v) :
    M.kernelMass T f ≤ M.kernelMass S f := by
  rw [M.kernelMass_eq_response, M.kernelMass_eq_response]
  exact M.law.prob_mono (fun _ hω v hv => hω v (h hv))

@[simp] theorem kernelMass_empty (f : ∀ v, State v) : M.kernelMass ∅ f = 1 := by
  rw [M.kernelMass_eq_response]
  simp

section LocalNoise

variable {Noise : (V ⊕ L) → Type*} [∀ i, Fintype (Noise i)]

/-- Each natural equation reads the noise attached to its own full-DAG vertex. -/
def HasLocalNoise (N : CausalModel V L State (∀ i, Noise i)) : Prop :=
  ∀ v parents (ω ω' : ∀ i, Noise i), ω v = ω' v →
    N.equations.equation v parents ω = N.equations.equation v parents ω'

/-- Fixed responses depend only on noise at the target and its hidden
ancestors through paths with entirely hidden interiors. -/
theorem fixedResponse_dependsOn (N : CausalModel V L State (∀ i, Noise i))
    (locality : N.HasLocalNoise) (S : Finset V) (f : ∀ v, State v) :
    FiniteDistribution.DependsOn (fun ω => ∀ v ∈ S, N.fixedResponse f ω v = f v)
      (N.equations.graph.responseNoiseSupport S) := by
  intro ω ω' same
  let D := N.equations.graph
  let J := N.liftIntervention (fixOutside ∅ f)
  have obs (v : V) (η : ∀ i, Noise i) : N.equations.solve J η (.inl v) = f v :=
    N.equations.solve_forced J η (.inl v) (f v) (by simp [J, liftIntervention, fixOutside])
  have hidden : ∀ n l, N.equations.rank (.inr l) = n →
      Sum.inr l ∈ D.responseNoiseSupport S →
      N.equations.solve J ω (.inr l) = N.equations.solve J ω' (.inr l) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hr hs
      obtain ⟨v, hv, hdesc⟩ := (D.inr_mem_responseNoiseSupport S l).mp hs
      simp only [N.equations.solve_eq J _ (.inr l)]
      change N.equations.equation (.inr l) _ ω = N.equations.equation (.inr l) _ ω'
      rw [locality _ _ ω ω' (same _ hs)]
      congr 1
      funext ⟨parent, hp⟩
      cases parent with
      | inl u => rw [obs, obs]
      | inr k =>
        apply ih (N.equations.rank (.inr k)) (hr ▸ N.equations.parent_rank _ _ hp) k rfl
        exact (D.inr_mem_responseNoiseSupport S k).mpr ⟨v, hv,
          D.responseGraph.descendants_trans
            (D.responseGraph.hasEdge_mem_descendants (by simpa using hp)) hdesc⟩
  have eq (v : V) (hv : v ∈ S) :
      N.fixedResponse f ω v = N.fixedResponse f ω' v := by
    change N.equations.equation (.inl v) (fun u => N.equations.solve J ω u) ω =
      N.equations.equation (.inl v) (fun u => N.equations.solve J ω' u) ω'
    rw [locality _ _ ω ω' (same _ ((D.inl_mem_responseNoiseSupport S v).mpr hv))]
    congr 1
    funext ⟨parent, hp⟩
    cases parent with
    | inl u => rw [obs, obs]
    | inr l =>
      exact hidden _ l rfl ((D.inr_mem_responseNoiseSupport S l).mpr ⟨v, hv,
        D.responseGraph.hasEdge_mem_descendants (by simpa using hp)⟩)
  exact ⟨fun h v hv => (eq v hv).symm.trans (h v hv), fun h v hv => (eq v hv).trans (h v hv)⟩

/-- Kernels on two sets multiply when their fixed responses read disjoint noises. -/
theorem kernelMass_union_of_independentNoise (N : CausalModel V L State (∀ i, Noise i))
    (locality : N.HasLocalNoise) (laws : ∀ i, FiniteDistribution (Noise i))
    (independent : N.law = FiniteDistribution.independentProduct laws)
    (A B : Finset V) (disj : Disjoint (N.equations.graph.responseNoiseSupport A)
      (N.equations.graph.responseNoiseSupport B)) (f : ∀ v, State v) :
    N.kernelMass (A ∪ B) f = N.kernelMass A f * N.kernelMass B f := by
  simp only [N.kernelMass_eq_response, independent]
  rw [← FiniteDistribution.independentProduct_prob_and laws
    (N.fixedResponse_dependsOn locality A f) (N.fixedResponse_dependsOn locality B f) disj]
  exact (FiniteDistribution.independentProduct laws).prob_congr (fun _ => Finset.forall_mem_union)

end LocalNoise
end CausalModel
end CausalLib
