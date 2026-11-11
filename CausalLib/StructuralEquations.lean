import CausalLib.GraphSurgery

/-! Recursive structural equations with dependent state spaces. A rank certifies
the evaluation order. Solutions are computed, rather than supplied as fields.
The noise argument may encode latent common causes; no independence assumption
is implicit in this deterministic layer. -/

namespace CausalLib

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A simultaneous intervention; `none` retains the original equation. -/
abbrev Intervention (State : V → Type*) := (v : V) → Option (State v)

namespace Intervention

def empty {State : V → Type*} : Intervention State := fun _ => none

def single {State : V → Type*} (x : V) (a : State x) : Intervention State :=
  Function.update empty x (some a)

omit [Fintype V] in
@[simp] theorem single_at {State : V → Type*} (x : V) (a : State x) :
    single x a x = some a := by simp [single]

omit [Fintype V] in
@[simp] theorem single_other {State : V → Type*} {x v : V} (h : v ≠ x) (a : State x) :
    single x a v = none := by simp [single, h, empty]

end Intervention

/-- A recursive structural system. Each equation reads exactly its declared
parents and the exogenous input. Extra unused parent edges are permitted. -/
structure StructuralEquations (V : Type*) [Fintype V] [DecidableEq V]
    (State : V → Type*) (Noise : Type*) where
  graph : DAG V
  rank : V → ℕ
  parent_rank : ∀ u v, graph.hasEdge u v = true → rank u < rank v
  equation : (v : V) → (∀ u : {u // graph.hasEdge u v = true}, State u) → Noise → State v

namespace StructuralEquations

variable {State : V → Type*} {Noise : Type*}
variable (S : StructuralEquations V State Noise)

/-- Replace intervened equations and evaluate the others recursively. -/
def solve (I : Intervention State) (ω : Noise) (v : V) : State v :=
  match I v with
  | some a => a
  | none => S.equation v (fun u => solve I ω u) ω
termination_by S.rank v
decreasing_by exact S.parent_rank _ _ u.property

theorem solve_eq (I : Intervention State) (ω : Noise) (v : V) :
    S.solve I ω v = match I v with
      | some a => a
      | none => S.equation v (fun u => S.solve I ω u) ω := by
  rw [solve]

@[simp] theorem solve_forced (I : Intervention State) (ω : Noise) (v : V)
    (a : State v) (h : I v = some a) : S.solve I ω v = a := by
  rw [solve_eq, h]

/-- A solution satisfies the replaced equations at every vertex. -/
def IsSolution (I : Intervention State) (ω : Noise) (f : ∀ v, State v) : Prop :=
  ∀ v, f v = match I v with
    | some a => a
    | none => S.equation v (fun u => f u) ω

theorem solve_isSolution (I : Intervention State) (ω : Noise) :
    S.IsSolution I ω (S.solve I ω) := S.solve_eq I ω

/-- Recursive equations determine a unique assignment. -/
theorem solution_unique (I : Intervention State) (ω : Noise) (f : ∀ v, State v)
    (hf : S.IsSolution I ω f) : f = S.solve I ω := by
  funext v
  have h : ∀ n v, S.rank v = n → f v = S.solve I ω v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      rw [hf v, S.solve_eq]
      cases I v with
      | some a => rfl
      | none =>
        change S.equation v _ ω = S.equation v _ ω
        apply congrArg (fun f => S.equation v f ω)
        funext u
        exact ih (S.rank u) (hv ▸ S.parent_rank _ _ u.property) u rfl
  exact h _ v rfl

/-- If an intervention sets only values already realized, the whole assignment
is unchanged. This covers simultaneous as well as singleton consistency. -/
theorem consistency (I : Intervention State) (ω : Noise)
    (h : ∀ v a, I v = some a → S.solve Intervention.empty ω v = a) :
    S.solve I ω = S.solve Intervention.empty ω := by
  symm
  apply S.solution_unique
  intro v
  cases hi : I v with
  | some a => exact h v a hi
  | none => exact S.solve_eq Intervention.empty ω v

/-- Agreement of interventions on a parent-closed set implies agreement of
their solutions on that set. -/
theorem solve_eq_on (I J : Intervention State) (ω : Noise) (P : V → Prop)
    (closed : ∀ u v, S.graph.hasEdge u v = true → P v → P u)
    (agree : ∀ v, P v → I v = J v) :
    ∀ v, P v → S.solve I ω v = S.solve J ω v := by
  have h : ∀ n v, S.rank v = n → P v → S.solve I ω v = S.solve J ω v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv hp
      rw [S.solve_eq I, S.solve_eq J, agree v hp]
      cases J v with
      | some a => rfl
      | none =>
        change S.equation v _ ω = S.equation v _ ω
        apply congrArg (fun f => S.equation v f ω)
        funext u
        exact ih (S.rank u) (hv ▸ S.parent_rank _ _ u.property) u rfl
          (closed _ _ u.property hp)
  exact fun v hp => h _ v rfl hp

theorem nonDescendants (x : V) (a : State x) (v : V) (hv : v ≠ x)
    (hd : v ∉ S.graph.descendants x) (ω : Noise) :
    S.solve (Intervention.single x a) ω v = S.solve Intervention.empty ω v := by
  apply S.solve_eq_on _ _ ω (fun u => u ≠ x ∧ u ∉ S.graph.descendants x) _ _ v ⟨hv, hd⟩
  · intro u w he hw
    constructor
    · intro hu
      subst u
      exact hw.2 (S.graph.hasEdge_mem_descendants he)
    · intro hu
      exact hw.2 (S.graph.descendants_trans hu (S.graph.hasEdge_mem_descendants he))
  · intro u hu
    exact Intervention.single_other hu.1 a

end StructuralEquations
end CausalLib
