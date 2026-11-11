import CausalLib.Identification
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace CausalLibTest.Identification

open CausalLib

noncomputable section

private def edge : DAG Bool where
  adj a b := decide (a = false ∧ b = true)
  no_self_loop := by decide
  acyclic := by decide

private def fullGraph : DAG (Bool ⊕ Empty) where
  adj a b := decide (a = .inl false ∧ b = .inl true)
  no_self_loop := by decide
  acyclic := by decide

private def equations {Ω : Type} (noise : Ω → Bool) :
    StructuralEquations (Bool ⊕ Empty) (Sum.elim (fun _ => Bool) (fun _ => Bool)) Ω where
  graph := fullGraph
  rank := Sum.elim (fun b => if b then 1 else 0) Empty.elim
  parent_rank := by
    intro u v he
    have hv : u = .inl false ∧ v = .inl true := of_decide_eq_true he
    rcases hv with ⟨rfl, rfl⟩
    decide
  equation v p ω := match v with
    | .inl false => noise ω
    | .inl true => p ⟨.inl false, rfl⟩
    | .inr e => nomatch e

private def model {Ω : Type} [Fintype Ω] (p : FiniteDistribution Ω) (noise : Ω → Bool) :
    CausalModel Bool (fun _ => Bool) Ω where
  Latent := Empty
  latentFinite := inferInstance
  latentDecidableEq := inferInstance
  latentState := fun _ => Bool
  equations := equations noise
  law := p

private lemma observed_eq {Ω : Type} [Fintype Ω] (p : FiniteDistribution Ω)
    (noise : Ω → Bool) (ω : Ω) (v : Bool) : (model p noise).observed ω v = noise ω := by
  cases v <;>
    simp [CausalModel.observed, model, StructuralEquations.solve, Intervention.empty, equations]

private lemma intervened_eq {Ω : Type} [Fintype Ω] (p : FiniteDistribution Ω)
    (noise : Ω → Bool) (x a : Bool) (ω : Ω) (v : Bool) :
    (model p noise).intervened x a ω v =
      if v = x then a else if x = false then a else noise ω := by
  cases x <;> cases v <;>
    simp [CausalModel.intervened, CausalModel.intervene, CausalModel.liftIntervention,
      model, StructuralEquations.solve, Intervention.single, Intervention.empty, equations]

private lemma randomWorld_eq {Ω : Type} [Fintype Ω] (p : FiniteDistribution Ω)
    (noise : Ω → Bool) (x a : Bool) (ω : Ω) (v : Bool) :
    (model p noise).randomWorld x a ω v =
      if x = false ∧ v = true then a else noise ω := by
  cases x <;> cases v <;>
    simp [CausalModel.randomWorld, intervened_eq, observed_eq]

private lemma compatible {Ω : Type} [Fintype Ω] (p : FiniteDistribution Ω)
    (noise : Ω → Bool) : (model p noise).Compatible edge.toADMG := by
  constructor
  · constructor
    · intro x y
      change edge.toADMG.hasEdge x y = true ↔ fullGraph.HiddenDirectedPath (.inl x) (.inl y)
      rw [DAG.hiddenDirectedPath_iff_edge]
      cases x <;> cases y <;> decide
    · intro x y
      simp [model, edge, DAG.toADMG]
  · intro x a u v Z hne _ _ hs
    change p.CondIndep _ _ _
    cases u <;> cases v
    · exact False.elim (hne rfl)
    · cases x
      · simpa [randomWorld_eq] using p.condIndep_const_right a noise
          (fun ω => covariates ((model p noise).randomWorld false a ω) Z)
      · have hf := hs [false, true] [.dirFwd] (by decide) rfl rfl
        change false = true at hf
        contradiction
    · cases x
      · simpa [randomWorld_eq] using p.condIndep_const_left a noise
          (fun ω => covariates ((model p noise).randomWorld false a ω) Z)
      · have hf := hs [true, false] [.dirBack] (by decide) rfl rfl
        change false = true at hf
        contradiction
    · exact False.elim (hne rfl)

private def half : FiniteDistribution Bool where
  weight _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

private lemma backdoor : edge.toADMG.backdoorCriterion false true ∅ := by
  apply (edge.toADMG_backdoorCriterion_iff _ _ _).mpr
  refine ⟨by decide, by simp, by simp, by simp, ?_⟩
  apply edge.backdoorSep_of_no_parents
  decide

private lemma overlap (a : Bool) : (model half id).Overlap false a ∅ := by
  intro z _
  have hz : ∀ f : Bool → Bool, covariates f ∅ = z := by
    intro f
    funext v
    exact False.elim (Finset.notMem_empty _ v.property)
  simp only [CausalModel.observationalDist, FiniteDistribution.prob_map, hz, and_true]
  simp only [observed_eq]
  change half.prob (fun ω => ω = a) ≠ 0
  cases a <;>
    norm_num [half, FiniteDistribution.prob, Fintype.sum_bool]

-- The observational and interventional distributions come from structural evaluation.
example : (model half id).doProb false true true true = 1 := by
  rw [CausalModel.doProb_eq]
  simp only [intervened_eq]
  simp

example : (model half id).observationalDist.prob (fun f => f true = true) = 1 / 2 := by
  rw [CausalModel.observationalDist, FiniteDistribution.prob_map]
  simp only [observed_eq]
  norm_num [model, FiniteDistribution.prob, half, Fintype.sum_bool]

-- Back-door identification is a statement about the whole compatible class.
example (a : Bool) :
    IdentifiableAt edge.toADMG (model half id).observationalDist false a true :=
  backdoor_identifiable (State := fun _ : Bool => Bool) backdoor a (overlap a)

example : ObservationalModelClass.{0, 0, 0} edge.toADMG (model half id).observationalDist :=
  ⟨Bool, inferInstance, model half id, compatible half id, rfl⟩

example : (model half id).interventionDist Intervention.empty =
    (model half id).observationalDist := CausalModel.interventionDist_empty _

private def expandedLaw : FiniteDistribution (Bool × Unit) := half.map (fun b => (b, ()))

-- Two distinct sample-space types, with the same observed distribution.
private lemma sameObserved :
    (model half id).observationalDist = (model expandedLaw Prod.fst).observationalDist := by
  unfold CausalModel.observationalDist
  change half.map _ = (half.map (fun b => (b, ()))).map _
  rw [FiniteDistribution.map_map]
  congr 1
  funext ω v
  simp [observed_eq]

example (a b : Bool) :
    (model half id).doProb false a true b =
      (model expandedLaw Prod.fst).doProb false a true b :=
  CausalModel.doProb_eq_of_observationalDist_eq
    (model half id) (model expandedLaw Prod.fst) (compatible _ _) (compatible _ _)
    sameObserved backdoor a b (overlap a)

example (a : Bool) :
    (model half id).outcomeDist false a true =
      (model expandedLaw Prod.fst).outcomeDist false a true :=
  CausalModel.outcomeDist_eq_of_observationalDist_eq
    (model half id) (model expandedLaw Prod.fst) (compatible _ _) (compatible _ _)
    sameObserved backdoor a (overlap a)

-- An explicit hidden fork gives two directed latent paths to observed endpoints.
private def hiddenFork : DAG (Bool ⊕ Unit) where
  adj a b := decide (a = .inr () ∧ (b = .inl false ∨ b = .inl true))
  no_self_loop := by decide
  acyclic := by decide

example : hiddenFork.HiddenCause () false ∧ hiddenFork.HiddenCause () true := by
  constructor <;> apply DAG.hiddenDirectedPath_of_edge <;> decide

example : hiddenFork.LatentProjection hiddenFork.latentProjection := hiddenFork.latentProjection_spec

example : hiddenFork.latentProjection.bidirected false true = true := by
  apply (hiddenFork.latentProjection_spec.bidirected false true).mpr
  refine ⟨by decide, (), ?_, ?_⟩ <;> apply DAG.hiddenDirectedPath_of_edge <;> decide

private def hiddenChain : DAG (Bool ⊕ Unit) where
  adj a b := decide ((a = .inl false ∧ b = .inr ()) ∨ (a = .inr () ∧ b = .inl true))
  no_self_loop := by decide
  acyclic := by decide

-- A hidden mediator is compressed into an observed edge and preserves descendants.
example : hiddenChain.latentProjection.hasEdge false true = true := by
  apply (hiddenChain.latentProjection_spec.directed false true).mpr
  exact ⟨[.inl false, .inr (), .inl true], by decide, by decide, rfl, rfl, by decide, by simp⟩

example : true ∈ hiddenChain.latentProjection.descendants false :=
  hiddenChain.latentProjection_spec.descendants false true (by decide)

-- Simultaneous interventions force each assigned structural equation.
example (ω : Bool) :
    (model half id).intervene (fun v => some (!v)) ω = (fun v => !v) := by
  funext v
  apply StructuralEquations.solve_forced
  rfl

-- A structural model can have unsupported treatment values. Compatibility
-- alone must not be used to infer identification without overlap.
private def point : FiniteDistribution Bool := half.map (fun _ => false)

example : (model point id).doProb false true true true = 1 := by
  rw [CausalModel.doProb_eq]
  simp only [intervened_eq]
  simp

example : ¬ (model point id).Overlap false true ∅ := by
  intro h
  let z : CovariateValues (fun _ : Bool => Bool) ∅ :=
    fun v => False.elim (Finset.notMem_empty _ v.property)
  have hz : ∀ f : Bool → Bool, covariates f ∅ = z := by
    intro f
    funext v
    exact False.elim (Finset.notMem_empty _ v.property)
  have hmass : (model point id).observationalDist.prob (fun f => covariates f ∅ = z) ≠ 0 := by
    simp only [hz]
    simp
  have ht := h z hmass
  simp only [CausalModel.observationalDist, FiniteDistribution.prob_map, hz, and_true,
    observed_eq] at ht
  change point.prob (fun ω => ω = true) ≠ 0 at ht
  simp [point] at ht

-- Dependency audit: the public result must use both structural semantics and
-- the graphical back-door bridge, and have no unfinished project proofs.
open Lean in
run_cmd do
  let env ← getEnv
  let mut todo := [``backdoor_identifiable, ``CausalModel.outcomeDist_eq_of_observationalDist_eq,
    ``CausalModel.consistency,
    ``StructuralEquations.solution_unique, ``StructuralEquations.nonDescendants,
    ``DAG.latentProjection_spec]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail
    unless seen.contains name do
      seen := seen.insert name
      if let some info := env.find? name then
        if let .axiomInfo _ := info then
          throwError "Project axiom in identification proof: {name}"
        for expr in info.type :: (info.value? (allowOpaque := true)).toList do
          for dep in expr.getUsedConstants do
            if dep == ``sorryAx then
              throwError "Unfinished identification proof: {name}"
            if (dep.toString.splitOn ".").contains "CausalLib" then
              todo := dep :: todo
  for required in [``CausalModel.semantics, ``StructuralEquations.consistency,
      ``DAG.LatentProjection.descendants,
      ``ADMG.dSep_cutOutgoing_of_backdoorSep, ``FiniteDistribution.adjustment] do
    unless seen.contains required do
      throwError "Identification did not use required bridge: {required}"

end
end CausalLibTest.Identification
