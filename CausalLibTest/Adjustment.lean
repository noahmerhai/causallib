import CausalLib
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

namespace CausalLibTest.Adjustment

noncomputable section

open CausalLib
open scoped BigOperators

private def edge : DAG (Fin 2) where
  adj a b := decide (a = 0 ∧ b = 1)
  no_self_loop := by decide
  acyclic := by decide

-- Graph surgery distinguishes deleting incoming from outgoing arrowheads.
example : (edge.toADMG.cutOutgoing {0}).directed 0 1 = false := by decide
example : (edge.toADMG.cutIncoming {0}).directed 0 1 = true := by decide

private def bow : ADMG (Fin 2) where
  toDAG := edge
  bidirected a b := decide (a ≠ b)
  bid_no_loop := by decide
  bid_symm := by decide

example : (bow.cutOutgoing {0}).bidirected 0 1 = true := by decide
example : (bow.cutIncoming {0}).bidirected 0 1 = false := by decide

private def half : FiniteDistribution Bool where
  weight _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

private def point : FiniteDistribution Bool where
  weight ω := if ω then 0 else 1
  nonneg ω := by cases ω <;> norm_num
  total := by norm_num [Fintype.sum_bool]

-- Observationally X = Y = ω. Setting X to a makes Y = a. The random
-- treatment slot retains ω, even though the actual intervention forces X.
private def world (x : Fin 2) (a ω : Bool) (v : Fin 2) : Bool :=
  if x = 0 ∧ v = 1 then a else ω

private def model (p : FiniteDistribution Bool) :
    InterventionSemantics edge.toADMG (fun _ => Bool) Bool where
  law := p
  observed ω _ := ω
  randomWorld := world
  natural_treatment := by
    intro x a ω
    fin_cases x <;> simp [world]
  consistency := by
    intro x a ω ha v
    change ω = a at ha
    simp [world, ha]
  nonDescendants := by
    intro x a v hne hd ω
    fin_cases x <;> fin_cases v
    · exact False.elim (hne rfl)
    · have hm : (1 : Fin 2) ∈ edge.toADMG.descendants 0 := by decide
      exact False.elim (hd hm)
    · rfl
    · exact False.elim (hne rfl)
  markov := by
    intro x a u v Z hne _ _ hs
    fin_cases u <;> fin_cases v
    · exact False.elim (hne rfl)
    · fin_cases x
      · simpa [world] using p.condIndep_const_right a (fun ω : Bool => ω)
          (fun ω => covariates (world 0 a ω) Z)
      · have hf := hs [0, 1] [.dirFwd] (by decide) rfl rfl
        change false = true at hf
        contradiction
    · fin_cases x
      · simpa [world] using p.condIndep_const_left a (fun ω : Bool => ω)
          (fun ω => covariates (world 0 a ω) Z)
      · have hf := hs [1, 0] [.dirBack] (by decide) rfl rfl
        change false = true at hf
        contradiction
    · exact False.elim (hne rfl)

private lemma backdoor : edge.backdoorCriterion 0 1 ∅ := by
  refine ⟨by decide, by simp, by simp, by simp, ?_⟩
  apply edge.backdoorSep_of_no_parents
  intro p
  fin_cases p <;> decide

private lemma empty_covariates (f : Fin 2 → Bool)
    (z : CovariateValues (fun _ : Fin 2 => Bool) ∅) : covariates f ∅ = z := by
  funext v
  exact False.elim (Finset.notMem_empty v.val v.property)

private lemma overlap (a : Bool) : (model half).Overlap 0 a ∅ := by
  intro z _
  have hz : ∀ f : Fin 2 → Bool, covariates f ∅ = z := fun f => empty_covariates f z
  change half.prob (fun ω => ω = a ∧ covariates ((model half).observed ω) ∅ = z) ≠ 0
  simp only [hz, and_true]
  cases a <;> norm_num [FiniteDistribution.prob, half, Fintype.sum_bool]

-- An end-to-end graphical-to-probabilistic result, with a concrete causal
-- model whose consistency and graphical Markov assumptions are all proved.
example (a b : Bool) :
    (model half).doProb 0 a 1 b = (model half).adjustmentFunctional 0 a 1 b ∅ :=
  edge.backdoor_adjustment (model half) backdoor a b (overlap a)

example : (model half).doProb 0 true 1 true = 1 := by
  norm_num [InterventionSemantics.doProb, InterventionSemantics.intervened, model, world,
    FiniteDistribution.prob, half, Fintype.sum_bool]

example : half.prob (fun ω => (model half).observed ω 1 = true) = 1 / 2 := by
  norm_num [FiniteDistribution.prob, model, half, Fintype.sum_bool]

-- Intervention really forces the treatment slot, unlike the random SWIG slot.
example (a ω : Bool) : (model half).intervened 0 a ω 0 = a := by simp

-- Overlap is necessary. An unobserved treatment can have an intervention
-- probability of one while the zero-denominator convention returns zero.
example : (model point).doProb 0 true 1 true = 1 := by
  norm_num [InterventionSemantics.doProb, InterventionSemantics.intervened, model, world,
    FiniteDistribution.prob, point, Fintype.sum_bool]

example : ¬ (model point).Overlap 0 true ∅ := by
  intro h
  let z : CovariateValues (fun _ : Fin 2 => Bool) ∅ := fun _ => false
  have hz : ∀ f : Fin 2 → Bool, covariates f ∅ = z := fun f => empty_covariates f z
  have hp := h z (by simp only [hz]; change point.prob (fun _ => True) ≠ 0; simp)
  change point.prob (fun ω => ω = true ∧ covariates (fun _ : Fin 2 => ω) ∅ = z) ≠ 0 at hp
  simp only [hz, and_true] at hp
  norm_num [FiniteDistribution.prob, point, Fintype.sum_bool] at hp

example : (model point).adjustmentFunctional 0 true 1 true ∅ = 0 := by
  unfold InterventionSemantics.adjustmentFunctional
  apply Finset.sum_eq_zero
  intro z _
  have hz : ∀ f : Fin 2 → Bool, covariates f ∅ = z := fun f => empty_covariates f z
  norm_num [FiniteDistribution.cond, FiniteDistribution.prob, model, point, hz,
    Fintype.sum_bool]

-- Null covariate strata need no treatment support.
example : half.prob (fun _ => False) = 0 := by simp

-- A genuinely confounded probability table: the outcome equals the
-- covariate, and treatment assignment favors the same value with probability
-- 3/4. Conditioning gives 3/4; standardization correctly recovers 1/2.
private def confounded : FiniteDistribution (Fin 4) where
  weight ω := if ω.val = 0 ∨ ω.val = 3 then 3 / 8 else 1 / 8
  nonneg ω := by split_ifs <;> norm_num
  total := by norm_num [Fin.sum_univ_succ]

private def cov (ω : Fin 4) : Bool := decide (2 ≤ ω.val)
private def treatment (ω : Fin 4) : Bool := decide (ω.val % 2 = 1)

example : confounded.cond (fun ω => cov ω = true) (fun ω => treatment ω = true) = 3 / 4 := by
  norm_num [FiniteDistribution.cond, FiniteDistribution.prob, confounded, cov,
    treatment, Fin.sum_univ_succ]

example : confounded.prob (fun ω => cov ω = true) =
    ∑ z : Bool,
      confounded.cond (fun ω => cov ω = true)
        (fun ω => treatment ω = true ∧ cov ω = z) *
      confounded.prob (fun ω => cov ω = z) := by
  apply confounded.adjustment cov cov treatment cov true true
  · intro ω _; rfl
  · intro y t z
    cases y <;> cases t <;> cases z <;>
      norm_num [FiniteDistribution.prob, confounded, cov, treatment, Fin.sum_univ_succ]
  · intro z _
    cases z <;>
      norm_num [FiniteDistribution.prob, confounded, cov, treatment, Fin.sum_univ_succ]

example : (∑ z : Bool,
      confounded.cond (fun ω => cov ω = true)
        (fun ω => treatment ω = true ∧ cov ω = z) *
      confounded.prob (fun ω => cov ω = z)) = 1 / 2 := by
  norm_num [FiniteDistribution.cond, FiniteDistribution.prob, confounded, cov,
    treatment, Fin.sum_univ_succ, Fintype.sum_bool]

-- A null stratum is allowed: under `point`, Z=true has probability zero.
example : point.prob (fun _ => True) =
    ∑ z : Bool, point.cond (fun _ => True) (fun ω => True ∧ ω = z) *
      point.prob (fun ω => ω = z) := by
  have h := point.adjustment (fun _ => ()) (fun _ => ()) (fun _ => true) id true ()
    (fun _ _ => rfl) (point.condIndep_const_left () (fun _ => true) id)
    (fun z hz => by simpa using hz)
  simpa using h

-- Audit every transitive project dependency of the adjustment theorem.
open Lean in
run_cmd do
  let env ← getEnv
  let mut todo := [``InterventionSemantics.backdoor_adjustment, ``DAG.backdoor_adjustment,
    ``FiniteDistribution.adjustment]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail
    unless seen.contains name do
      seen := seen.insert name
      if let some info := env.find? name then
        if let .axiomInfo _ := info then
          throwError "Project axiom in adjustment proof: {name}"
        for expr in info.type :: (info.value? (allowOpaque := true)).toList do
          for dep in expr.getUsedConstants do
            if dep == ``sorryAx then
              throwError "Unfinished adjustment proof: {name}"
            if (dep.toString.splitOn ".").contains "CausalLib" then
              todo := dep :: todo
  for required in [``ADMG.dSep_cutOutgoing_of_backdoorSep, ``FiniteDistribution.adjustment,
      ``InterventionSemantics.exchangeability_of_backdoor] do
    unless seen.contains required do
      throwError "Adjustment theorem did not use required bridge: {required}"

end
end CausalLibTest.Adjustment
