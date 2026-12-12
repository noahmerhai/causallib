import CausalLib.ID
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-! Two structural models with the same confounded DAG and observed law,
but different causal effects. This checks that the model class is nonempty
with hidden variables and that identification does not follow from observation alone. -/

namespace CausalLibTest.LatentModels

open CausalLib

noncomputable section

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

private def model (causal : Bool) : CausalModel Bool Unit (fun _ => Bool) Bool where
  latentState := fun _ => Bool
  equations := equations causal
  law := half

private lemma observed_eq (causal ω v : Bool) : (model causal).observed ω v = ω := by
  cases causal <;> cases v <;>
    simp [CausalModel.observed, model, equations, StructuralEquations.solve, Intervention.empty]

private lemma condIndep_noise_of_covariate {C : Type} {Z : Bool → C}
    (getNoise : C → Bool) (h : ∀ ω, getNoise (Z ω) = ω) :
    half.CondIndep id id Z := by
  intro b t z
  have event (ω : Bool) (value : Bool) :
      (ω = value ∧ Z ω = z) ↔ (getNoise z = value ∧ Z ω = z) := by
    constructor <;> rintro ⟨he, hz⟩ <;> exact ⟨by simpa [← hz, h] using he, hz⟩
  have joint : (fun ω => id ω = b ∧ id ω = t ∧ Z ω = z) =
      (fun ω => getNoise z = b ∧ getNoise z = t ∧ Z ω = z) := by
    funext ω
    apply propext
    constructor
    · rintro ⟨hb, ht, hz⟩
      exact ⟨((event ω b).mp ⟨hb, hz⟩).1, (event ω t).mp ⟨ht, hz⟩⟩
    · rintro ⟨hb, ht, hz⟩
      exact ⟨((event ω b).mpr ⟨hb, hz⟩).1, (event ω t).mpr ⟨ht, hz⟩⟩
  have marginal (value : Bool) : (fun ω => id ω = value ∧ Z ω = z) =
      (fun ω => getNoise z = value ∧ Z ω = z) :=
    funext fun ω => propext (event ω value)
  rw [joint, marginal b, marginal t]
  by_cases hb : getNoise z = b <;> by_cases ht : getNoise z = t <;>
    simp [hb, ht, mul_comm]

private lemma compatible (causal : Bool) : (model causal).Compatible fullGraph := by
  refine ⟨rfl, ?_⟩
  intro x a u v Z hne _ _ hs
  let c := fun ω => covariates ((model causal).fullRandomWorld x a ω) Z
  change half.CondIndep _ _ c
  have direct (h : (fullGraph.cutOutgoing {x}).Adj u v) : False :=
    Bool.noConfusion (hs [u, v] ⟨List.isChain_pair.mpr h, by simp [hne]⟩ rfl rfl)
  fin_cases x <;> fin_cases u <;> fin_cases v
  all_goals
    first
    | exact False.elim (hne rfl)
    | exact False.elim (direct (Or.inl rfl))
    | exact False.elim (direct (Or.inr rfl))
    | skip
  all_goals
    simp [CausalModel.fullRandomWorld, model, equations, StructuralEquations.solve,
      Intervention.single, Intervention.empty, Function.update]
    first
    | exact half.condIndep_const_left a _ c
    | exact half.condIndep_const_right a _ c
    | skip
  all_goals
    cases causal
    all_goals
      first
      | exact half.condIndep_const_left a _ c
      | exact half.condIndep_const_right a _ c
      | skip
  all_goals
    have hLatent : Sum.inr () ∈ Z := by
      have hf := hs [_, .inr (), _] (by
        refine ⟨?_, by decide⟩
        rw [List.isChain_cons_cons, List.isChain_pair]
        exact ⟨Or.inr rfl, Or.inl rfl⟩) rfl rfl
      simpa [DAG.pathBlocked, DAG.segmentBlocked, DAG.isCollider, DAG.cutOutgoing,
        DAG.filterEdges, DAG.hasEdge, DirectedGraph.hasEdge, fullGraph] using hf
    apply condIndep_noise_of_covariate (fun z => z ⟨.inr (), hLatent⟩)
    intro ω
    simp [c, covariates, CausalModel.fullRandomWorld, model, equations,
      StructuralEquations.solve, Intervention.single, Intervention.empty]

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

example : ¬ IdentifiableAt.{0, 0, 0, 0} fullGraph (model true).observationalDist false true true := by
  intro h
  have he := h (model true) (model false) (compatible true) (compatible false) rfl sameObserved.symm true
  rw [doProb_true, doProb_false] at he
  norm_num at he

example (Z : Finset Bool) :
    ¬ fullGraph.backdoorCriterion (.inl false) (.inl true) (Z.map Function.Embedding.inl) := by
  intro h
  apply fullGraph.not_backdoorSep_of_active_path
    (path := [.inl false, .inr (), .inl true]) _ rfl rfl _ h.2.2.2.2
  · refine ⟨⟨?_, by decide⟩, rfl⟩
    rw [List.isChain_cons_cons, List.isChain_pair]
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  · have hl : (Sum.inr () : Bool ⊕ Unit) ∉ Z.map Function.Embedding.inl := by
      simp [Finset.mem_map, Function.Embedding.inl]
    simp [DAG.pathBlocked, DAG.segmentBlocked, show fullGraph.isCollider
      (.inl false) (.inr ()) (.inl true) = false by decide, hl]

/-! A positive-law witness for the graph-level definition. The models agree
whenever the observed treatment equals its hidden parent, as happens under
observation. They respond differently when intervention breaks that equality. -/

private abbrev BowNoise := (Bool ⊕ Unit) → Bool

private def positiveModel (extra : Bool) : CausalModel Bool Unit (fun _ => Bool) BowNoise where
  latentState := fun _ => Bool
  equations := {
    graph := fullGraph
    rank := (equations true).rank
    parent_rank := (equations true).parent_rank
    equation := fun v p ω => match v with
      | .inr _ => ω v
      | .inl false => p ⟨.inr (), rfl⟩
      | .inl true => ω v || (extra && Bool.xor (p ⟨.inl false, rfl⟩) (p ⟨.inr (), rfl⟩)) }
  law := .independentProduct (fun _ => half)

private theorem local_positiveModel (b : Bool) : (positiveModel b).HasLocalNoise := by
  intro v p ω η h
  cases v with
  | inl v => cases v <;> simp_all [positiveModel]
  | inr l => exact h

private theorem observed_positiveModel (b : Bool) (ω : BowNoise) (v : Bool) :
    (positiveModel b).observed ω v = if v then ω (.inl true) else ω (.inr ()) := by
  cases v <;> simp [CausalModel.observed, positiveModel, StructuralEquations.solve, Intervention.empty]

private theorem bowNoise_pos (ω : BowNoise) : 0 < (positiveModel false).law.weight ω := by
  change 0 < ∏ _ : Bool ⊕ Unit, (1 / 2 : ℝ)
  positivity

private theorem bow_observed_pos (f : Bool → Bool) : 0 < (positiveModel false).observationalDist.weight f := by
  classical
  let η : BowNoise := Sum.elim f (fun _ => f false)
  have he : (positiveModel false).observed η = f := by
    funext v; cases v <;> simp [observed_positiveModel, η]
  change 0 < (positiveModel false).law.prob (fun ω => (positiveModel false).observed ω = f)
  unfold FiniteDistribution.prob
  apply lt_of_lt_of_le _ (Finset.single_le_sum (a := η) ?_ (Finset.mem_univ η))
  · simpa [he] using bowNoise_pos η
  · intro i _; split <;> first | exact (positiveModel false).law.nonneg _ | rfl

private theorem bow_do_event (b : Bool) (ω : BowNoise) :
    covariates ((positiveModel b).intervene
      (CausalModel.fixOutside (Finset.univ \ {false}) (fun _ => true)) ω) {true} =
      covariates (fun _ : Bool => true) {true} ↔
      (ω (.inl true) || (b && !ω (.inr ()))) = true := by
  have eqn : ((positiveModel b).intervene
      (CausalModel.fixOutside (Finset.univ \ {false}) (fun _ => true)) ω) true =
      (ω (.inl true) || (b && !ω (.inr ()))) := by
    simp [CausalModel.intervene, CausalModel.liftIntervention, CausalModel.fixOutside,
      positiveModel, StructuralEquations.solve]
  constructor
  · intro he
    exact eqn ▸ congrFun he ⟨true, by simp⟩
  · intro h
    funext ⟨v, hv⟩
    have hv' := Finset.mem_singleton.mp hv
    subst v
    exact eqn.trans h

theorem bow_not_jointEffectIdentifiable : ¬ fullGraph.JointEffectIdentifiable {false} {true} := by
  classical
  intro iden
  have observed : (positiveModel false).observationalDist = (positiveModel true).observationalDist := by
    have hs : (positiveModel false).observed = (positiveModel true).observed := by
      funext ω v; simp [observed_positiveModel]
    unfold CausalModel.observationalDist
    rw [hs]
    rfl
  have eq := iden _ _ _ (positiveModel false) (positiveModel true) _ _ rfl rfl
    (local_positiveModel _) (local_positiveModel _) rfl rfl bow_observed_pos observed (fun _ => true)
  rw [(positiveModel false).law.prob_congr (bow_do_event false),
    (positiveModel true).law.prob_congr (bow_do_event true)] at eq
  let η : BowNoise := fun _ => false
  let w := (positiveModel false).law.weight
  have strict : (∑ ω : BowNoise, if ω (.inl true) then w ω else 0) <
      ∑ ω : BowNoise, if ω (.inl true) || !ω (.inr ()) then w ω else 0 := by
    apply Finset.sum_lt_sum
    · intro ω _
      cases hy : ω (.inl true) <;> cases hu : ω (.inr ()) <;> simp [w, (positiveModel false).law.nonneg]
    · exact ⟨η, Finset.mem_univ _, by simpa [η, w] using bowNoise_pos η⟩
  exact strict.ne (by simpa [FiniteDistribution.prob, w, positiveModel] using eq)

open Lean in
run_cmd do
  for dependency in ← collectAxioms ``bow_not_jointEffectIdentifiable do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains dependency do
      throwError "Unexpected axiom in the positive-law bow witness: {dependency}"

end
end CausalLibTest.LatentModels
