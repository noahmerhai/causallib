import CausalLib.CausalModel

/-! Adjustment is a functional of an observational distribution. -/

namespace CausalLib

variable {V : Type*} [Fintype V] [DecidableEq V]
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

variable {Ω : Type*} [Fintype Ω] (M : CausalModel V State Ω)

abbrev Overlap (x : V) (a : State x) (Z : Finset V) : Prop :=
  M.observationalDist.Overlap x a Z

/-- Back-door adjustment for a structural model in the compatible model class.
The compatibility hypothesis includes the intervention Markov assumption. -/
theorem backdoor_adjustment {G : ADMG V} (hc : M.Compatible G)
    {x y : V} {Z : Finset V} (h : G.backdoorCriterion x y Z)
    (a : State x) (b : State y) (overlap : M.Overlap x a Z) :
    M.doProb x a y b = M.observationalDist.adjustmentFunctional x a y b Z := by
  have ho : (M.semantics hc).Overlap x a Z := by
    simpa [Overlap, FiniteDistribution.Overlap, observationalDist,
      InterventionSemantics.Overlap, semantics] using overlap
  have hadj := (M.semantics hc).backdoor_adjustment h a b ho
  have hd : (M.semantics hc).doProb x a y b = M.doProb x a y b := by
    rw [doProb_eq]
    unfold InterventionSemantics.doProb
    apply M.law.prob_congr
    intro ω
    simp [InterventionSemantics.intervened, semantics, randomWorld, h.1.symm]
  rw [hd] at hadj
  simpa [FiniteDistribution.adjustmentFunctional, observationalDist,
    InterventionSemantics.adjustmentFunctional, semantics] using hadj

end CausalModel
end
end CausalLib
