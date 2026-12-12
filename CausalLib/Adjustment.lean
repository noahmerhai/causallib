import CausalLib.CausalModel

/-! Adjustment is a functional of an observational distribution. -/

namespace CausalLib

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {State : V → Type*} [∀ v, Fintype (State v)]

noncomputable section

namespace FiniteDistribution

/-- Treatment support on every non-null observed covariate stratum. -/
def Overlap (p : FiniteDistribution (∀ v, State v)) (x : V) (a : State x)
    (Z : Finset V) : Prop :=
  ∀ z : CovariateValues State Z,
    p.prob (fun f => covariates f Z = z) ≠ 0 →
    p.prob (fun f => f x = a ∧ covariates f Z = z) ≠ 0

/-- The right side depends only on the observed joint distribution. -/
def adjustmentFunctional (p : FiniteDistribution (∀ v, State v))
    (x : V) (a : State x) (y : V) (b : State y) (Z : Finset V) : ℝ :=
  ∑ z : CovariateValues State Z,
    p.cond (fun f => f y = b) (fun f => f x = a ∧ covariates f Z = z) *
      p.prob (fun f => covariates f Z = z)

end FiniteDistribution

namespace CausalModel

variable {L : Type u} [Fintype L] [DecidableEq L] {Ω : Type*} [Fintype Ω]
variable (M : CausalModel V L State Ω)

abbrev Overlap (x : V) (a : State x) (Z : Finset V) : Prop :=
  M.observationalDist.Overlap x a Z

omit [∀ v, Fintype (State v)] in
/-- Backdoor blocking in the full DAG gives exchangeability given observed covariates. -/
theorem exchangeability_of_backdoor {D : DAG (V ⊕ L)} (hc : M.Compatible D)
    {x y : V} {Z : Finset V}
    (h : D.backdoorCriterion (.inl x) (.inl y) (Z.map Function.Embedding.inl))
    (a : State x) :
    M.law.CondIndep (fun ω => M.intervened x a ω y) (fun ω => M.observed ω x)
      (fun ω => covariates (M.observed ω) Z) := by
  have hxy : x ≠ y := fun e => h.1 (congrArg Sum.inl e)
  rw [← hc.graph_eq] at h
  have hm := (M.semantics hc.markov).exchangeability_of_backdoor
    ((M.equations.graph.toADMG_backdoorCriterion_iff _ _ _).mpr h) a
  intro b t z
  let zFull : CovariateValues (Sum.elim State M.latentState) (Z.map Function.Embedding.inl) :=
    fun w => match w with
    | ⟨.inl v, hv⟩ => z ⟨v, (Finset.mem_map' Function.Embedding.inl).mp hv⟩
    | ⟨.inr l, hl⟩ => False.elim (by
        obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hl
        cases hv)
  have hz (ω : Ω) :
      covariates (M.equations.solve Intervention.empty ω) (Z.map Function.Embedding.inl) =
        zFull ↔ covariates (M.observed ω) Z = z := by
    simp only [funext_iff, Subtype.forall, Finset.forall_mem_map]
    rfl
  simpa only [semantics, fullRandomWorld_observed, randomWorld, Function.update_of_ne hxy.symm,
    hz] using! hm b t zFull

/-- Backdoor adjustment for a structural model with a full intervention-Markov DAG. -/
theorem backdoor_adjustment {D : DAG (V ⊕ L)} (hc : M.Compatible D)
    {x y : V} {Z : Finset V}
    (h : D.backdoorCriterion (.inl x) (.inl y) (Z.map Function.Embedding.inl))
    (a : State x) (b : State y) (overlap : M.Overlap x a Z) :
    M.doProb x a y b = M.observationalDist.adjustmentFunctional x a y b Z := by
  have ho : ∀ z : CovariateValues State Z,
      M.law.prob (fun ω => covariates (M.observed ω) Z = z) ≠ 0 →
      M.law.prob (fun ω => M.observed ω x = a ∧ covariates (M.observed ω) Z = z) ≠ 0 := by
    simpa [Overlap, FiniteDistribution.Overlap, observationalDist] using overlap
  have hadj := M.law.adjustment (fun ω => M.observed ω y)
    (fun ω => M.intervened x a ω y) (fun ω => M.observed ω x)
    (fun ω => covariates (M.observed ω) Z) a b
    (fun ω ht => congrFun (M.consistency x a ω ht) y)
    (M.exchangeability_of_backdoor hc h a) ho
  simpa [doProb_eq, FiniteDistribution.adjustmentFunctional, observationalDist] using hadj

end CausalModel
end
end CausalLib
