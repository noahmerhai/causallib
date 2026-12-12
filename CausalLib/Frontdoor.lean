import CausalLib.DoCalculus
import CausalLib.Identification

namespace CausalLib

variable {A : Type*} [Fintype A] [DecidableEq A]
variable {T : A → Type*}

private def singletonValues (x : A) (a : T x) : CovariateValues T {x} :=
  fun v => (Finset.mem_singleton.mp v.property).symm ▸ a

omit [Fintype A] [DecidableEq A] in
private theorem covariates_empty_eq (f : ∀ v, T v) (z : CovariateValues T ∅) :
    covariates f ∅ = z := by
  funext v
  exact False.elim (Finset.notMem_empty _ v.property)

omit [Fintype A] [DecidableEq A] in
@[simp] private theorem covariates_singleton_eq (f : ∀ v, T v) (x : A) (a : T x) :
    covariates f {x} = singletonValues x a ↔ f x = a := by
  constructor
  · intro h
    exact congrFun h ⟨x, Finset.mem_singleton_self x⟩
  · intro h
    funext ⟨v, hv⟩
    obtain rfl := Finset.mem_singleton.mp hv
    exact h

omit [Fintype A] in
@[simp] private theorem assign_singleton (x : A) (a : T x) :
    Intervention.assign {x} (singletonValues x a) = Intervention.single x a := by
  funext v
  by_cases hv : v = x
  · subst v
    simp [Intervention.assign, singletonValues]
  · simp [Intervention.assign, hv]

@[simp] private theorem single_domain (x : A) (a : T x) :
    (Intervention.single x a).domain = {x} := by
  rw [← assign_singleton, Intervention.domain_assign]

namespace StructuralEquations

variable {Ω : Type*} (S : StructuralEquations A T Ω)

/-- After an additional intervention, the original action is irrelevant at
a vertex that is unreachable in the incoming-deleted graph. -/
theorem solve_override_single_of_no_descendant (x : A) (a : T x) (J : Intervention T)
    (ω : Ω) {y : A} (hne : y ≠ x)
    (hd : y ∉ (S.graph.cutIncoming J.domain).descendants x) :
    S.solve ((Intervention.single x a).override J) ω y = S.solve J ω y := by
  let G := S.graph.cutIncoming J.domain
  have agree : ∀ n v, S.rank v = n → v ≠ x → v ∉ G.descendants x →
      S.solve ((Intervention.single x a).override J) ω v = S.solve J ω v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv hne hnd
      rw [S.solve_eq ((Intervention.single x a).override J), S.solve_eq J]
      cases hj : J v with
      | some b => simp [Intervention.override, hj]
      | none =>
        simp only [Intervention.override, hj, Option.none_or, Intervention.single_other hne]
        apply congrArg (fun f => S.equation v f ω)
        funext u
        have he : G.hasEdge u v = true := by
          change (S.graph.hasEdge u v && decide (v ∉ J.domain)) = true
          simp [u.property, Intervention.domain, hj]
        have hreach := G.hasEdge_mem_descendants he
        apply ih (S.rank u) (hv ▸ S.parent_rank u v u.property) u rfl
        · intro hu
          exact hnd (hu ▸ hreach)
        · exact fun hu => hnd (G.descendants_trans hu hreach)
  exact agree _ y rfl hne hd

end StructuralEquations

namespace DAG

/-- Full-DAG front-door criterion for one mediator. -/
structure FrontdoorCriterion (D : DAG A) (x m y : A) : Prop where
  treatmentMediator : D.backdoorCriterion x m ∅
  mediatorOutcome : D.backdoorCriterion m y {x}
  intercepts : y ∉ (D.cutIncoming {m}).descendants x

end DAG

universe u

variable {V L : Type u} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
variable {State : V → Type*} [∀ v, Fintype (State v)]

noncomputable section

namespace FiniteDistribution

/-- Support for the two observed conditionals used by the front-door formula. -/
def FrontdoorOverlap (p : FiniteDistribution (∀ v, State v)) (x : V) (a : State x)
    (m : V) : Prop :=
  p.prob (fun f => f x = a) ≠ 0 ∧
    ∀ t (c : State m), p.prob (fun f => f m = c ∧ f x = a) ≠ 0 →
      p.prob (fun f => f x = t) ≠ 0 →
      p.prob (fun f => f m = c ∧ f x = t) ≠ 0

/-- Standardize the mediator–outcome association over treatment, then average
it over the mediator law conditional on the target treatment. -/
def frontdoorFunctional (p : FiniteDistribution (∀ v, State v)) (x : V) (a : State x)
    (m y : V) (b : State y) : ℝ :=
  ∑ c : State m, p.cond (fun f => f m = c) (fun f => f x = a) *
    ∑ t : State x, p.cond (fun f => f y = b) (fun f => f m = c ∧ f x = t) *
      p.prob (fun f => f x = t)

end FiniteDistribution

namespace CausalModel

variable {Ω : Type*} [Fintype Ω] (M : CausalModel V L State Ω)

theorem frontdoor_adjustment {D : DAG (V ⊕ L)} (hc : M.Compatible D)
    (hm : M.equations.SplitMarkov M.law) {x m y : V}
    (h : D.FrontdoorCriterion (.inl x) (.inl m) (.inl y))
    (a : State x) (b : State y) (overlap : M.observationalDist.FrontdoorOverlap x a m) :
    M.doProb x a y b = M.observationalDist.frontdoorFunctional x a m y b := by
  have hx : M.law.prob (fun ω => M.observed ω x = a) ≠ 0 := by
    simpa [observationalDist] using overlap.1
  have hsupport (t : State x) (c : State m)
      (hc : M.law.prob (fun ω => M.observed ω m = c ∧ M.observed ω x = a) ≠ 0)
      (ht : M.law.prob (fun ω => M.observed ω x = t) ≠ 0) :
      M.law.prob (fun ω => M.observed ω m = c ∧ M.observed ω x = t) ≠ 0 := by
    simpa [observationalDist] using overlap.2 t c (by simpa [observationalDist] using hc)
      (by simpa [observationalDist] using ht)
  have hxm : D.backdoorCriterion (.inl x) (.inl m)
      ((∅ : Finset V).map Function.Embedding.inl) := by
    simpa using h.treatmentMediator
  have hmy : D.backdoorCriterion (.inl m) (.inl y)
      (({x} : Finset V).map Function.Embedding.inl) := by
    simpa using h.mediatorOutcome
  have mediator (c : State m) :
      M.law.prob (fun ω => M.intervened x a ω m = c) =
        M.law.cond (fun ω => M.observed ω m = c) (fun ω => M.observed ω x = a) := by
    let z : CovariateValues State ∅ := fun v => False.elim (Finset.notMem_empty _ v.property)
    have hci := M.exchangeability_of_backdoor hc hxm a
    have hadj := M.law.adjustment (fun ω => M.observed ω m) (fun ω => M.intervened x a ω m)
      (fun ω => M.observed ω x) (fun _ => ()) a c
      (fun ω hw => congrFun (M.consistency x a ω hw) m)
      (by
        intro c t w
        cases w
        simpa [covariates_empty_eq _ z] using hci c t z)
      (by simpa using hx)
    simpa using hadj
  have outcome (c : State m)
      (supported : M.law.prob (fun ω => M.observed ω m = c ∧ M.observed ω x = a) ≠ 0) :
      M.law.prob (fun ω => M.intervened m c ω y = b) =
        ∑ t : State x, M.law.cond (fun ω => M.observed ω y = b)
          (fun ω => M.observed ω m = c ∧ M.observed ω x = t) *
            M.law.prob (fun ω => M.observed ω x = t) := by
    have hci := M.exchangeability_of_backdoor hc hmy c
    exact M.law.adjustment (fun ω => M.observed ω y) (fun ω => M.intervened m c ω y)
      (fun ω => M.observed ω m) (fun ω => M.observed ω x) c b
      (fun ω hw => congrFun (M.consistency m c ω hw) y)
      (fun b c t => by simpa using hci b c (singletonValues x t))
      (fun t ht => hsupport t c supported ht)
  have hm_x : (Sum.inl m : V ⊕ L) ≠ .inl x := h.treatmentMediator.1.symm
  have hy_m : (Sum.inl y : V ⊕ L) ≠ .inl m := h.mediatorOutcome.1.symm
  have hy_x : (Sum.inl y : V ⊕ L) ≠ .inl x := by
    intro he
    exact h.mediatorOutcome.2.2.1 (Finset.mem_singleton.mpr he)
  have conditional (c : State m) (support : M.law.prob (fun ω => M.intervened x a ω m = c) ≠ 0) :
      M.law.cond (fun ω => M.intervened x a ω y = b)
        (fun ω => M.intervened x a ω m = c) =
      M.law.prob (fun ω => M.intervened m c ω y = b) := by
    let I := Intervention.single (Sum.inl x : V ⊕ L) (State := Sum.elim State M.latentState) a
    let J := Intervention.single (Sum.inl m : V ⊕ L) (State := Sum.elim State M.latentState) c
    let w := singletonValues (T := Sum.elim State M.latentState) (.inl x) a
    have hs : ((M.equations.graph.cutIncoming I.domain).cutOutgoing
        {Sum.inl m}).dSepSet {Sum.inl y} {Sum.inl m} {Sum.inl x} := by
      have hd := D.dSep_cutOutgoing_of_backdoorSep h.mediatorOutcome.1 h.mediatorOutcome.2.2.2.2
      have hs : ((D.cutIncoming {.inl x}).cutOutgoing {.inl m}).dSep (.inl y) (.inl m) {.inl x} := by
        apply DAG.dSep_of_edge_subset _ ((D.cutOutgoing {.inl m}).dSep_symm _ _ _ hd)
        intro u v he
        change ((D.hasEdge u v && decide (v ∉ ({.inl x} : Finset (V ⊕ L)))) &&
          decide (u ∉ ({.inl m} : Finset (V ⊕ L)))) = true at he
        exact Bool.and_eq_true_iff.mpr
          ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).1,
            (Bool.and_eq_true_iff.mp he).2⟩
      simpa [I, hc.graph_eq, DAG.dSepSet] using hs
    have hRule := M.equations.do_rule2 M.law hm I
      (singletonValues (T := Sum.elim State M.latentState) (.inl y) b)
      (singletonValues (T := Sum.elim State M.latentState) (.inl m) c)
      w (by simp [I, Ne.symm hm_x])
      (by simp [hy_m]) (by simp [Ne.symm hm_x]) hs (by
        simpa [w, I, intervened, intervene] using! support)
    have he (ω : Ω) : M.equations.solve (I.override J) ω (.inl y) =
        M.equations.solve J ω (.inl y) := by
      apply M.equations.solve_override_single_of_no_descendant _ _ J ω hy_x
      simpa [J, hc.graph_eq] using h.intercepts
    have forced (ω : Ω) : M.equations.solve (I.override J) ω (.inl x) = a :=
      M.equations.solve_forced _ ω _ _ (by simp [I, J, Intervention.override, Ne.symm hm_x])
    simpa [StructuralEquations.query, FiniteDistribution.cond, w, I, J, he, forced,
      intervened, intervene] using! hRule
  rw [doProb_eq, ← M.law.prob_partition (Z := fun ω => M.intervened x a ω m)]
  unfold FiniteDistribution.frontdoorFunctional
  apply Finset.sum_congr rfl
  intro c _
  simp only [FiniteDistribution.cond_map, FiniteDistribution.prob_map, observationalDist,
    ← mediator c]
  by_cases hc : M.law.prob (fun ω => M.intervened x a ω m = c) = 0
  · rw [hc, zero_mul]
    exact M.law.prob_zero_of_subset (fun _ h => h.2) hc
  · have hz : M.law.prob (fun ω => M.observed ω m = c ∧ M.observed ω x = a) ≠ 0 := by
      intro hz
      apply hc
      simp [mediator, FiniteDistribution.cond, hz]
    rw [← outcome c hz, ← conditional c hc, mul_comm, FiniteDistribution.cond,
      div_mul_cancel₀ _ hc]

end CausalModel

theorem frontdoor_identifiable {D : DAG (V ⊕ L)} {p : FiniteDistribution (∀ v, State v)}
    {x m y : V} (h : D.FrontdoorCriterion (.inl x) (.inl m) (.inl y))
    (a : State x) (overlap : p.FrontdoorOverlap x a m) :
    ∀ {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
      (M₁ : CausalModel V L State Ω₁) (M₂ : CausalModel V L State Ω₂),
      M₁.Compatible D → M₂.Compatible D →
      M₁.equations.SplitMarkov M₁.law → M₂.equations.SplitMarkov M₂.law →
      M₁.observationalDist = p → M₂.observationalDist = p →
      ∀ b, M₁.doProb x a y b = M₂.doProb x a y b := by
  intro Ω₁ Ω₂ _ _ M₁ M₂ hc₁ hc₂ hm₁ hm₂ hp₁ hp₂ b
  rw [M₁.frontdoor_adjustment hc₁ hm₁ h a b (hp₁.symm ▸ overlap),
    M₂.frontdoor_adjustment hc₂ hm₂ h a b (hp₂.symm ▸ overlap), hp₁, hp₂]

end
end CausalLib
