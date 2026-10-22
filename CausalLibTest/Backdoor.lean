import CausalLib
import Mathlib.Tactic.FinCases

namespace CausalLibTest.Backdoor

open CausalLib

private def chain : DAG (Fin 3) where
  adj a b := decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2))
  no_self_loop := by decide
  acyclic := by decide

-- A causal path is allowed: ordinary d-separation is not required.
example : chain.backdoorCriterion 0 2 ∅ := by
  refine ⟨by decide, by simp, by simp, by simp, ?_⟩
  apply chain.backdoorSep_of_no_parents
  intro p
  fin_cases p <;> decide

example : chain.toADMG.backdoorCriterion 0 2 ∅ := by
  rw [chain.toADMG_backdoorCriterion_iff]
  refine ⟨by decide, by simp, by simp, by simp, ?_⟩
  apply chain.backdoorSep_of_no_parents
  intro p
  fin_cases p <;> decide

-- A mediator is forbidden, even though there are no backdoor paths.
example : ¬ chain.backdoorCriterion 0 2 {1} :=
  chain.not_backdoorCriterion_of_descendant (z := 1) (by decide) (by decide)

example : ¬ chain.toADMG.backdoorCriterion 0 2 {1} :=
  chain.toADMG.not_backdoorCriterion_of_descendant (z := 1) (by decide) (by decide)

private def fork : DAG (Fin 3) where
  adj a b := decide (a = 1 ∧ (b = 0 ∨ b = 2))
  no_self_loop := by decide
  acyclic := by decide

example : ¬ fork.backdoorSep 0 2 ∅ := by
  apply fork.not_backdoorSep_of_active_path (path := [0, 1, 2])
  · constructor
    · unfold DAG.IsPath DAG.Adj
      decide
    · decide
  · rfl
  · rfl
  · decide

-- All backdoor paths in the fork start through the adjusted parent.
private lemma fork_adjusted : fork.backdoorCriterion 0 2 {1} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro path hp hx hy
  rcases path with _ | ⟨a, path⟩
  · simp at hx
  have ha : a = 0 := Option.some.inj hx
  subst a
  rcases path with _ | ⟨b, rest⟩
  · exact False.elim hp.2
  have hb : b = 1 := by
    have he : fork.hasEdge b 0 = true := hp.2
    fin_cases b <;> simp_all [fork, DAG.hasEdge, DirectedGraph.hasEdge]
  subst b
  rcases rest with _ | ⟨c, rest⟩
  · simp at hy
  simp [DAG.pathBlocked, DAG.segmentBlocked, DAG.isCollider, fork,
    DAG.hasEdge, DirectedGraph.hasEdge]

example : fork.backdoorCriterionSet {0} {2} {1} :=
  (fork.backdoorCriterionSet_singleton 0 2 {1}).mpr fork_adjusted

example : fork.toADMG.backdoorCriterion 0 2 {1} :=
  (fork.toADMG_backdoorCriterion_iff 0 2 {1}).mpr fork_adjusted

-- A mixed fork can be adjusted for: 0 ↔ 1 → 2 is blocked by {1}.
private def mixedFork : ADMG (Fin 3) where
  adj a b := decide (a = 1 ∧ b = 2)
  no_self_loop := by decide
  acyclic := by decide
  bidirected a b := decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
  bid_no_loop := by decide
  bid_symm := by decide

example : mixedFork.backdoorCriterion 0 2 {1} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro path marks hp hx hy
  rcases path with _ | ⟨a, path⟩
  · simp at hx
  have ha : a = 0 := Option.some.inj hx
  subst a
  rcases path with _ | ⟨b, rest⟩
  · simp at hy
  rcases marks with _ | ⟨m, ms⟩
  · exact False.elim hp.2
  have hv : ADMG.Mark.valid mixedFork 0 b m = true := hp.1.1.1
  have hm : m = .bidir ∧ b = 1 := by
    cases m <;> fin_cases b <;>
      simp_all [ADMG.Mark.valid, mixedFork, ADMG.directed, DAG.hasEdge,
        DirectedGraph.hasEdge]
  rcases hm with ⟨rfl, rfl⟩
  rcases rest with _ | ⟨c, rest⟩
  · simp at hy
  rcases ms with _ | ⟨m2, ms⟩
  · exact False.elim hp.1.1.2
  have hv2 : ADMG.Mark.valid mixedFork 1 c m2 = true := hp.1.1.2.1
  cases m2 with
  | dirFwd =>
    simp [ADMG.pathBlocked, ADMG.segmentBlocked, ADMG.isCollider,
      ADMG.Mark.intoRight, ADMG.Mark.intoLeft]
  | dirBack =>
    fin_cases c <;> simp [ADMG.Mark.valid, mixedFork, ADMG.directed,
      DAG.hasEdge, DirectedGraph.hasEdge] at hv2
  | bidir =>
    have hc : c = 0 := by
      fin_cases c <;> simp_all [ADMG.Mark.valid, mixedFork]
    subst c
    have hn := hp.1.2
    simp at hn

-- A bow keeps its bidirected backdoor even alongside a causal edge.
private def bow : ADMG (Fin 2) where
  adj a b := decide (a = 0 ∧ b = 1)
  no_self_loop := by decide
  acyclic := by decide
  bidirected a b := decide (a ≠ b)
  bid_no_loop := by decide
  bid_symm := by decide

example : bow.IsBackdoorPath [0, 1] [.bidir] := by decide
example : ¬ bow.IsBackdoorPath [0, 1] [.dirFwd] := by decide
example (Z : Finset (Fin 2)) : ¬ bow.backdoorSep 0 1 Z :=
  bow.not_backdoorSep_of_bidirected (by decide) Z

example (Z : Finset (Fin 2)) : ¬ bow.backdoorCriterion 0 1 Z :=
  bow.not_backdoorCriterion_of_bidirected (by decide) Z

example : chain.toADMG.backdoorSep 0 2 ∅ := by
  apply chain.toADMG.backdoorSep_of_no_arrowheads
  · intro p
    fin_cases p <;> decide
  · intro p
    fin_cases p <;> decide

-- Collider blocking uses marks and directed descendant activation.
private def collider : ADMG (Fin 4) where
  adj a b := decide ((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 3))
  no_self_loop := by decide
  acyclic := by decide
  bidirected a b := decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
  bid_no_loop := by decide
  bid_symm := by decide

example : collider.IsBackdoorPath [0, 1, 2] [.bidir, .dirBack] := by decide
example : collider.pathBlocked ∅ [0, 1, 2] [.bidir, .dirBack] = true := by decide
example : collider.pathBlocked {3} [0, 1, 2] [.bidir, .dirBack] = false := by decide
example : ¬ collider.backdoorSep 0 2 {3} := by
  apply collider.not_backdoorSep_of_active_path
    (path := [0, 1, 2]) (marks := [.bidir, .dirBack])
  · decide
  · rfl
  · rfl
  · decide

-- The set criterion excludes descendants even for an empty outcome set.
example : ¬ chain.backdoorCriterionSet {0} ∅ {1} := by
  intro h
  have hd : (1 : Fin 3) ∈ chain.descendants 0 := by decide
  exact Finset.disjoint_left.mp (h.2.2.2.1 0 (by simp)) hd (by decide)

-- Kernel-check the public embedding theorem without unfinished proofs.
open Lean in
run_cmd do
  let env ← getEnv
  let mut todo := [``DAG.toADMG_backdoorCriterion_iff, ``DAG.toADMG_backdoorCriterionSet_iff,
    ``ADMG.not_backdoorSep_of_bidirected, ``ADMG.not_backdoorCriterion_of_bidirected,
    ``ADMG.backdoorSep_of_no_arrowheads]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail
    unless seen.contains name do
      seen := seen.insert name
      if let some info := env.find? name then
        for expr in info.type :: (info.value? (allowOpaque := true)).toList do
          for dep in expr.getUsedConstants do
            if dep == ``sorryAx then
              throwError "Unfinished proof in {name}"
            if (dep.toString.splitOn ".").contains "CausalLib" then
              todo := dep :: todo

end CausalLibTest.Backdoor
