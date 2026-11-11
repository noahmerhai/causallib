import CausalLib.GraphSurgery
import CausalLib.FiniteProbability

/-! Finite single-world causal models. The random part of an intervention world
retains the natural treatment value and deletes its outgoing directed arrows.
The actual intervened assignment replaces that retained value by the assigned
value. Causal assumptions are explicit: consistency, invariance of
non-descendants, and the single-world global Markov property. No adjustment
identity is a field of this structure.
-/

namespace CausalLib

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {State : V → Type*} {Ω : Type*} [Fintype Ω]

/-- Values of the variables in `Z`. Different vertices may have different
state spaces. -/
abbrev CovariateValues (State : V → Type*) (Z : Finset V) := ∀ v : Z, State v

/-- Restrict a complete assignment to a covariate set. -/
def covariates (f : ∀ v, State v) (Z : Finset V) : CovariateValues State Z :=
  fun v => f v

/-- A finite causal model specified by single-world potential assignments.
`randomWorld x a` retains the natural treatment at `x`; other vertices carry
their potential values under `do(x := a)`. The Markov contract is on this
random-vertex graph, not on the observational graph alone.

This is a semantic model class, not a construction from structural equations.
An independent-error SCM-to-single-world-model theorem is a separate result.
-/
structure InterventionSemantics (G : ADMG V) (State : V → Type*) (Ω : Type*) [Fintype Ω] where
  law : FiniteDistribution Ω
  observed : Ω → ∀ v, State v
  randomWorld : (x : V) → State x → Ω → ∀ v, State v
  natural_treatment : ∀ x a ω, randomWorld x a ω x = observed ω x
  consistency : ∀ x a ω, observed ω x = a → ∀ v,
    randomWorld x a ω v = observed ω v
  nonDescendants : ∀ x a v, v ≠ x → v ∉ G.descendants x → ∀ ω,
    randomWorld x a ω v = observed ω v
  markov : ∀ x a u v Z, u ≠ v → u ∉ Z → v ∉ Z →
    (G.cutOutgoing {x}).dSep u v Z →
    law.CondIndep (fun ω => randomWorld x a ω u) (fun ω => randomWorld x a ω v)
      (fun ω => covariates (randomWorld x a ω) Z)

namespace InterventionSemantics

variable {G : ADMG V} (M : InterventionSemantics G State Ω)

/-- The actual assignment under intervention, including the forced treatment. -/
def intervened (x : V) (a : State x) (ω : Ω) : ∀ v, State v :=
  Function.update (M.randomWorld x a ω) x a

@[simp] lemma intervened_treatment (x : V) (a : State x) (ω : Ω) :
    M.intervened x a ω x = a := by simp [intervened]

lemma intervened_other {x y : V} (h : y ≠ x) (a : State x) (ω : Ω) :
    M.intervened x a ω y = M.randomWorld x a ω y := by simp [intervened, h]

noncomputable section

/-- Probability of an outcome value in an actual intervention world. -/
def doProb (x : V) (a : State x) (y : V) (b : State y) : ℝ :=
  M.law.prob (fun ω => M.intervened x a ω y = b)

/-- The observational adjustment functional. It refers only to observed
variables, the observational law, and the supplied treatment/outcome values. -/
def adjustmentFunctional (x : V) (a : State x) (y : V) (b : State y)
    (Z : Finset V) [∀ v, Fintype (State v)] : ℝ :=
  ∑ z : CovariateValues State Z,
    M.law.cond (fun ω => M.observed ω y = b)
      (fun ω => M.observed ω x = a ∧ covariates (M.observed ω) Z = z) *
    M.law.prob (fun ω => covariates (M.observed ω) Z = z)

/-- Treatment support on every observational covariate stratum with positive
mass. This does not require global strict positivity of the joint law. -/
def Overlap (x : V) (a : State x) (Z : Finset V) : Prop :=
  ∀ z : CovariateValues State Z,
    M.law.prob (fun ω => covariates (M.observed ω) Z = z) ≠ 0 →
    M.law.prob (fun ω => M.observed ω x = a ∧ covariates (M.observed ω) Z = z) ≠ 0

lemma covariates_invariant {x : V} (a : State x) {Z : Finset V}
    (hx : x ∉ Z) (hd : Disjoint (G.descendants x) Z) (ω : Ω) :
    covariates (M.randomWorld x a ω) Z = covariates (M.observed ω) Z := by
  funext v
  apply M.nonDescendants x a v
  · intro he
    exact hx (he ▸ v.property)
  · intro hv
    exact Finset.disjoint_left.mp hd hv v.property

/-- Backdoor blocking yields conditional exchangeability in every model
satisfying the single-world Markov contract. -/
theorem exchangeability_of_backdoor {x y : V} {Z : Finset V}
    (h : G.backdoorCriterion x y Z) (a : State x) :
    M.law.CondIndep (fun ω => M.randomWorld x a ω y)
      (fun ω => M.observed ω x) (fun ω => covariates (M.observed ω) Z) := by
  have hs := G.dSep_cutOutgoing_of_backdoorSep h.1 h.2.2.2.2
  have hm := M.markov x a y x Z h.1.symm h.2.2.1 h.2.1
    ((G.cutOutgoing {x}).dSep_symm x y Z hs)
  simpa only [M.natural_treatment,
    M.covariates_invariant a h.2.1 h.2.2.2.1] using hm

/-- The backdoor adjustment formula, including its graphical criterion,
causal-model assumptions, and observational overlap requirement. -/
theorem backdoor_adjustment [∀ v, Fintype (State v)] {x y : V} {Z : Finset V}
    (h : G.backdoorCriterion x y Z) (a : State x) (b : State y)
    (overlap : M.Overlap x a Z) :
    M.doProb x a y b = M.adjustmentFunctional x a y b Z := by
  have hadj := M.law.adjustment (fun ω => M.observed ω y)
    (fun ω => M.randomWorld x a ω y) (fun ω => M.observed ω x)
    (fun ω => covariates (M.observed ω) Z) a b
    (fun ω ht => M.consistency x a ω ht y)
    (M.exchangeability_of_backdoor h a) overlap
  simpa only [doProb, M.intervened_other h.1.symm, adjustmentFunctional] using hadj

end
end InterventionSemantics

namespace DAG

/-- DAG specialization through the separation-preserving ADMG embedding. -/
theorem backdoor_adjustment (D : DAG V) (M : InterventionSemantics D.toADMG State Ω)
    [∀ v, Fintype (State v)] {x y : V} {Z : Finset V}
    (h : D.backdoorCriterion x y Z) (a : State x) (b : State y)
    (overlap : M.Overlap x a Z) :
    M.doProb x a y b = M.adjustmentFunctional x a y b Z :=
  M.backdoor_adjustment ((D.toADMG_backdoorCriterion_iff x y Z).mpr h) a b overlap

end DAG
end CausalLib
