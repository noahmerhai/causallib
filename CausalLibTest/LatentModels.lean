import CausalLib.Identification
import Mathlib.Tactic.NormNum

/-! Two structural models with the same confounded ADMG and observed law,
but different causal effects. This checks that the model class is nonempty
with hidden variables and that identification does not follow from observation alone. -/

namespace CausalLibTest.LatentModels

open CausalLib

noncomputable section

private def edge : DAG Bool where
  adj a b := decide (a = false ∧ b = true)
  no_self_loop := by decide
  acyclic := by decide

private def bow : ADMG Bool where
  toDAG := edge
  bidirected a b := decide (a ≠ b)
  bid_no_loop := by decide
  bid_symm := by decide

private def fullGraph : DAG (Bool ⊕ Unit) where
  adj a b := decide ((a = .inr () ∧ (b = .inl false ∨ b = .inl true)) ∨
    (a = .inl false ∧ b = .inl true))
  no_self_loop := by decide
  acyclic := by decide

private def equations (causal : Bool) :
    StructuralEquations (Bool ⊕ Unit) (Sum.elim (fun _ => Bool) (fun _ => Bool)) Bool where
  graph := fullGraph
  rank := Sum.elim (fun b => if b then 2 else 1) (fun _ => 0)
  parent_rank := by
    intro u v he
    cases u with
    | inl u => cases u <;> cases v with
      | inl v => cases v <;> first | decide | (cases he)
      | inr v => cases v; cases he
    | inr u => cases u; cases v with
      | inl v => cases v <;> decide
      | inr v => cases v; cases he
  equation v p ω := match v with
    | .inr _ => ω
    | .inl false => p ⟨.inr (), rfl⟩
    | .inl true => if causal then p ⟨.inl false, rfl⟩ else p ⟨.inr (), rfl⟩

private def half : FiniteDistribution Bool where
  weight _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

private def model (causal : Bool) : CausalModel Bool (fun _ => Bool) Bool where
  Latent := Unit
  latentFinite := inferInstance
  latentDecidableEq := inferInstance
  latentState := fun _ => Bool
  equations := equations causal
  law := half

private lemma observed_eq (causal ω v : Bool) : (model causal).observed ω v = ω := by
  cases causal <;> cases v <;>
    simp [CausalModel.observed, model, equations, StructuralEquations.solve, Intervention.empty]

private lemma projection (causal : Bool) : (model causal).equations.graph.LatentProjection bow := by
  constructor
  · intro x y
    constructor
    · intro he
      apply DAG.hiddenDirectedPath_of_edge
      exact (by decide : ∀ x y, bow.hasEdge x y = true →
        fullGraph.hasEdge (.inl x) (.inl y) = true) x y he
    · intro hp
      exact (by decide : ∀ x y, Sum.inl y ∈ fullGraph.descendants (.inl x) →
        bow.hasEdge x y = true) x y hp.mem_descendants
  · intro x y
    change decide (x ≠ y) = true ↔ _
    simp only [decide_eq_true_eq]
    constructor
    · intro hne
      refine ⟨hne, (), ?_, ?_⟩ <;> apply DAG.hiddenDirectedPath_of_edge
      · exact (by decide : ∀ v, fullGraph.hasEdge (.inr ()) (.inl v) = true) x
      · exact (by decide : ∀ v, fullGraph.hasEdge (.inr ()) (.inl v) = true) y
    · exact fun h => h.1

private lemma compatible (causal : Bool) : (model causal).Compatible bow := by
  refine ⟨projection causal, ?_⟩
  intro x a u v Z hne _ _ hs
  have hp : (bow.cutOutgoing {x}).IsPath [u, v] [.bidir] := by
    cases x <;> cases u <;> cases v <;> first | exact False.elim (hne rfl) | decide
  have hf := hs [u, v] [.bidir] hp rfl rfl
  change false = true at hf
  contradiction

private lemma sameObserved : (model true).observationalDist = (model false).observationalDist := by
  unfold CausalModel.observationalDist
  change half.map _ = half.map _
  congr 1
  funext ω v
  simp only [observed_eq]

private lemma doProb_true : (model true).doProb false true true true = 1 := by
  rw [CausalModel.doProb_eq]
  simp [CausalModel.intervened, CausalModel.intervene, CausalModel.liftIntervention,
    model, equations, StructuralEquations.solve, Intervention.single, Intervention.empty]

private lemma doProb_false : (model false).doProb false true true true = 1 / 2 := by
  rw [CausalModel.doProb_eq]
  simp [CausalModel.intervened, CausalModel.intervene, CausalModel.liftIntervention,
    model, equations, StructuralEquations.solve, Intervention.single, Intervention.empty,
    FiniteDistribution.prob, half]

example : ¬ IdentifiableAt.{0, 0, 0, 0} bow (model true).observationalDist false true true := by
  intro h
  have he := h (model true) (model false) (compatible true) (compatible false) rfl sameObserved.symm true
  rw [doProb_true, doProb_false] at he
  norm_num at he

example (Z : Finset Bool) : ¬ bow.backdoorCriterion false true Z :=
  bow.not_backdoorCriterion_of_bidirected (x := false) (y := true) (by decide) Z

end
end CausalLibTest.LatentModels
