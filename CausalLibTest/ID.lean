import CausalLib
import Lean.Util.CollectAxioms

namespace CausalLibTest.ID

open CausalLib

private def hiddenMediator : DAG (Bool ⊕ Unit) where
  adj a b := decide ((a = .inl false ∧ b = .inr ()) ∨ (a = .inr () ∧ b = .inl true))
  no_self_loop := by decide
  acyclic := by decide

private def chainWeight (f : Bool → Bool) : ℚ :=
  if f false = f true then 3 / 8 else 1 / 8

-- The only directed path passes through a hidden mediator.
#guard match hiddenMediator.identify [false, true] {false} {true} with
  | .ok expression => expression.evalWeights chainWeight (fun _ => true) == some (3 / 4)
  | .error _ => false

#guard match hiddenMediator.identify [true, false] {false} {true} with
  | .error .invalidOrder => true
  | _ => false

private def bow : DAG (Bool ⊕ Unit) where
  adj a b := decide ((a = .inr () ∧ (b = .inl false ∨ b = .inl true)) ∨
    (a = .inl false ∧ b = .inl true))
  no_self_loop := by decide
  acyclic := by decide

#guard match bow.identify [false, true] {false} {true} with
  | .error (.nonIdentifiable target component) =>
    decide (target = {true} ∧ component = {false, true})
  | _ => false

-- A graph-level failure can coexist with identification in a fixed state
-- space. Here the outcome has one possible value, so every model agrees.
example (p : FiniteDistribution (Bool → Unit)) :
    IdentifiableAt.{0, 0, 0, 0} bow p false () true := by
  intro Ω₁ Ω₂ _ _ M₁ M₂ _ _ _ _ b
  cases b
  have unit (a : Unit) : a = () := Subsingleton.elim _ _
  simp only [CausalModel.doProb_eq, unit, FiniteDistribution.prob_true]

private def frontdoor : DAG (Fin 3 ⊕ Unit) where
  adj a b := decide ((a = .inl 0 ∧ b = .inl 1) ∨ (a = .inl 1 ∧ b = .inl 2) ∨
    (a = .inr () ∧ (b = .inl 0 ∨ b = .inl 2)))
  no_self_loop := by decide
  acyclic := by decide

private def frontdoorWeight (f : Fin 3 → Bool) : ℚ :=
  let factor (u : Bool) :=
    let px : ℚ := if f 0 = u then 3 / 4 else 1 / 4
    let pm : ℚ := if f 1 = f 0 then 3 / 4 else 1 / 4
    let py : ℚ := 1 / 4 + (if f 1 then 1 / 4 else 0) + (if u then 1 / 4 else 0)
    px * pm * (if f 2 then py else 1 - py)
  (factor false + factor true) / 2

-- P(Y = 1 | do(X = 1)) and a joint outcome from the same model.
#guard match frontdoor.identify [0, 1, 2] {0} {2} with
  | .ok expression => expression.evalWeights frontdoorWeight (fun _ => true) == some (9 / 16)
  | .error _ => false

#guard match frontdoor.identify [0, 1, 2] {0} {1, 2} with
  | .ok expression => expression.evalWeights frontdoorWeight (fun _ => true) == some (15 / 32)
  | .error _ => false

-- An unobserved treatment level is an evaluation failure, not a graph failure.
#guard match hiddenMediator.identify [false, true] {false} {true} with
  | .ok expression => (expression.evalWeights
      (fun f : Bool → Bool => if f false then (0 : ℚ) else 1 / 2) (fun _ => true)).isNone
  | .error _ => false

open Lean in
run_cmd do
  for theoremName in [``StructuralEquations.do_rule1, ``StructuralEquations.do_rule2,
      ``StructuralEquations.do_rule3, ``StructuralEquations.rule3_graph_iff,
      ``StructuralEquations.do_rule3_actionDeletion, ``CausalModel.backdoor_adjustment,
      ``CausalModel.frontdoor_adjustment, ``frontdoor_identifiable,
      ``CausalModel.kernelMass_observedAncestors, ``CausalModel.identify_sound,
      ``DAG.jointEffectIdentifiable_of_identify, ``DAG.identify_succeeds_of_no_hidden_parents,
      ``DAG.identify_failure_obstruction, ``DAG.identify_succeeds_iff_no_obstruction,
      ``DAG.IDObstruction.intersects_treatments,
      ``DAG.JointEffectIdentifiable.of_supergraph] do
    for dependency in ← collectAxioms theoremName do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dependency do
        throwError "{theoremName} depends on unexpected axiom {dependency}"

end CausalLibTest.ID
