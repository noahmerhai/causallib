import CausalLib.StructuralEquations
import CausalLib.InterventionSemantics
import Mathlib.Data.Fintype.Sum

/-! Structural causal models with explicit hidden vertices. Observational and
intervention assignments are solutions of recursive equations. Graphical
compatibility is a separate proposition defining a class of models. -/

namespace CausalLib

universe u s n

variable {V L : Type u} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
variable {State : V → Type s} {Ω : Type n} [Fintype Ω]

/-- A finite recursive causal model. Its exogenous law is unrestricted; any
independence or graphical Markov assumptions must be established separately. -/
structure CausalModel (V : Type u) [Fintype V] [DecidableEq V]
    (L : Type u) [Fintype L] [DecidableEq L]
    (State : V → Type s) (Ω : Type n) [Fintype Ω] where
  latentState : L → Type s
  equations : StructuralEquations (V ⊕ L) (Sum.elim State latentState) Ω
  law : FiniteDistribution Ω

namespace CausalModel

variable (M : CausalModel V L State Ω)

/-- Lift an observed intervention, leaving all latent equations intact. -/
def liftIntervention (I : Intervention State) : Intervention (Sum.elim State M.latentState)
  | .inl v => I v
  | .inr _ => none

@[simp] theorem liftIntervention_single (x : V) (a : State x) :
    M.liftIntervention (Intervention.single x a) = Intervention.single (Sum.inl x) a := by
  funext w
  cases w with
  | inl v =>
    by_cases hv : v = x
    · subst v; simp [liftIntervention]
    · simp [liftIntervention, Intervention.single_other hv,
        Intervention.single_other (show Sum.inl v ≠ Sum.inl x from fun h => hv (Sum.inl.inj h))]
  | inr l => simp [liftIntervention, Intervention.single_other]

def observed (ω : Ω) (v : V) : State v :=
  M.equations.solve Intervention.empty ω (.inl v)

def intervene (I : Intervention State) (ω : Ω) (v : V) : State v :=
  M.equations.solve (M.liftIntervention I) ω (.inl v)

def intervened (x : V) (a : State x) : Ω → ∀ v, State v :=
  M.intervene (Intervention.single x a)

@[simp] theorem intervene_empty (ω : Ω) : M.intervene Intervention.empty ω = M.observed ω := by
  have hi : M.liftIntervention Intervention.empty = Intervention.empty := by
    funext w
    cases w <;> rfl
  funext v
  simp [intervene, hi, observed]

@[simp] theorem intervened_treatment (x : V) (a : State x) (ω : Ω) :
    M.intervened x a ω x = a := by
  apply M.equations.solve_forced
  exact Intervention.single_at x a

private theorem full_consistency (x : V ⊕ L) (a : Sum.elim State M.latentState x) (ω : Ω)
    (h : M.equations.solve Intervention.empty ω x = a) :
    M.equations.solve (Intervention.single x a) ω =
      M.equations.solve Intervention.empty ω := by
  apply M.equations.consistency
  intro v b hv
  by_cases he : v = x
  · subst v
    exact h.trans (Option.some.inj ((Intervention.single_at x a).symm.trans hv))
  · simp [Intervention.single_other he] at hv

theorem consistency (x : V) (a : State x) (ω : Ω) (h : M.observed ω x = a) :
    M.intervened x a ω = M.observed ω := by
  funext v
  simpa [intervened, intervene, observed] using
    congrFun (M.full_consistency (.inl x) a ω h) (.inl v)

/-- The auxiliary assignment retains the natural treatment value. -/
def randomWorld (x : V) (a : State x) (ω : Ω) : ∀ v, State v :=
  Function.update (M.intervened x a ω) x (M.observed ω x)

/-- The random vertices of the singleton intervention world on the full DAG. -/
def fullRandomWorld (x : V ⊕ L) (a : Sum.elim State M.latentState x) (ω : Ω) :
    ∀ v, Sum.elim State M.latentState v :=
  Function.update (M.equations.solve (Intervention.single x a) ω) x
    (M.equations.solve Intervention.empty ω x)

@[simp] theorem fullRandomWorld_observed (x : V) (a : State x) (ω : Ω) (v : V) :
    M.fullRandomWorld (.inl x) a ω (.inl v) = M.randomWorld x a ω v := by
  by_cases hv : v = x
  · subst v; simp [fullRandomWorld, randomWorld, observed]
  · simp [fullRandomWorld, randomWorld, intervened, intervene, hv,
      show Sum.inl v ≠ Sum.inl x from fun h => hv (Sum.inl.inj h)]

/-- Global Markov condition for the full random-vertex DAG in intervention worlds. -/
def InterventionMarkov : Prop :=
  ∀ x a u v Z, u ≠ v → u ∉ Z → v ∉ Z →
    (M.equations.graph.cutOutgoing {x}).dSep u v Z →
    M.law.CondIndep (fun ω => M.fullRandomWorld x a ω u) (fun ω => M.fullRandomWorld x a ω v)
      (fun ω => covariates (M.fullRandomWorld x a ω) Z)

/-- The model has the specified full DAG and satisfies its intervention Markov condition. -/
structure Compatible (D : DAG (V ⊕ L)) : Prop where
  graph_eq : M.equations.graph = D
  markov : M.InterventionMarkov

/-- The full structural model supplies the single-world semantics used for adjustment. -/
def semantics (h : M.InterventionMarkov) :
    InterventionSemantics M.equations.graph.toADMG (Sum.elim State M.latentState) Ω where
  law := M.law
  observed := M.equations.solve Intervention.empty
  randomWorld := M.fullRandomWorld
  natural_treatment := by intros; simp [fullRandomWorld]
  consistency := by
    intro x a ω ha v
    simp [fullRandomWorld, M.full_consistency x a ω ha, Function.update_eq_self]
  nonDescendants := by
    intro x a v hv hd ω
    simpa [fullRandomWorld, hv] using M.equations.nonDescendants x a v hv hd ω
  markov := by
    intro x a u v Z huv hu hv hs
    apply h x a u v Z huv hu hv
    apply ((M.equations.graph.cutOutgoing {x}).toADMG_dSep_iff u v Z).mp
    exact hs

noncomputable section

variable [∀ v, Fintype (State v)]

def observationalDist : FiniteDistribution (∀ v, State v) := M.law.map M.observed

def interventionDist (I : Intervention State) : FiniteDistribution (∀ v, State v) :=
  M.law.map (M.intervene I)

@[simp] theorem interventionDist_empty :
    M.interventionDist Intervention.empty = M.observationalDist := by
  unfold interventionDist observationalDist
  congr 1
  funext ω
  exact M.intervene_empty ω

/-- The entire queried outcome distribution after a singleton intervention. -/
def outcomeDist (x : V) (a : State x) (y : V) : FiniteDistribution (State y) :=
  (M.interventionDist (Intervention.single x a)).map (fun f => f y)

def doProb (x : V) (a : State x) (y : V) (b : State y) : ℝ :=
  (M.interventionDist (Intervention.single x a)).prob (fun f => f y = b)

@[simp] theorem outcomeDist_weight (x : V) (a : State x) (y : V) (b : State y) :
    (M.outcomeDist x a y).weight b = M.doProb x a y b := rfl

@[simp] theorem doProb_eq (x : V) (a : State x) (y : V) (b : State y) :
    M.doProb x a y b = M.law.prob (fun ω => M.intervened x a ω y = b) := by
  exact M.law.prob_map _ _

end
end CausalModel
end CausalLib
