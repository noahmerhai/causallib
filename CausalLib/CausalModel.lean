import CausalLib.StructuralEquations
import CausalLib.LatentProjection
import CausalLib.InterventionSemantics
import Mathlib.Data.Fintype.Sum

/-! Structural causal models with explicit hidden vertices. Observational and
intervention assignments are solutions of recursive equations. Graphical
compatibility is a separate proposition defining a class of models. -/

namespace CausalLib

universe u s n

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {State : V → Type s} {Ω : Type n} [Fintype Ω]

/-- A finite recursive causal model. Its exogenous law is unrestricted; any
independence or graphical Markov assumptions must be established separately. -/
structure CausalModel (V : Type u) [Fintype V] [DecidableEq V]
    (State : V → Type s) (Ω : Type n) [Fintype Ω] where
  Latent : Type u
  latentFinite : Fintype Latent
  latentDecidableEq : DecidableEq Latent
  latentState : Latent → Type s
  equations : letI := latentFinite; letI := latentDecidableEq
    StructuralEquations (V ⊕ Latent) (Sum.elim State latentState) Ω
  law : FiniteDistribution Ω

attribute [instance] CausalModel.latentFinite CausalModel.latentDecidableEq

namespace CausalModel

variable (M : CausalModel V State Ω)

/-- Lift an observed intervention, leaving all latent equations intact. -/
def liftIntervention (I : Intervention State) : Intervention (Sum.elim State M.latentState)
  | .inl v => I v
  | .inr _ => none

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

theorem consistency (x : V) (a : State x) (ω : Ω) (h : M.observed ω x = a) :
    M.intervened x a ω = M.observed ω := by
  have hs := M.equations.consistency (M.liftIntervention (Intervention.single x a)) ω
  have he : M.equations.solve (M.liftIntervention (Intervention.single x a)) ω =
      M.equations.solve Intervention.empty ω := by
    apply hs
    intro w b hw
    cases w with
    | inr l => cases hw
    | inl v =>
      by_cases hv : v = x
      · subst v
        have hab : a = b := Option.some.inj ((Intervention.single_at x a).symm.trans hw)
        exact h.trans hab
      · simp [liftIntervention, Intervention.single_other hv] at hw
  funext v
  exact congrFun he (.inl v)

/-- The auxiliary assignment retains the natural treatment value. -/
def randomWorld (x : V) (a : State x) (ω : Ω) : ∀ v, State v :=
  Function.update (M.intervened x a ω) x (M.observed ω x)

/-- Explicit causal compatibility, including the intervention Markov contract.
It is not claimed for an arbitrary exogenous law. -/
structure Compatible (G : ADMG V) : Prop where
  projection : M.equations.graph.LatentProjection G
  markov : ∀ x a u v Z, u ≠ v → u ∉ Z → v ∉ Z →
    (G.cutOutgoing {x}).dSep u v Z →
    M.law.CondIndep (fun ω => M.randomWorld x a ω u) (fun ω => M.randomWorld x a ω v)
      (fun ω => covariates (M.randomWorld x a ω) Z)

/-- Bridge from computed structural assignments to adjustment semantics. -/
def semantics {G : ADMG V} (h : M.Compatible G) : InterventionSemantics G State Ω where
  law := M.law
  observed := M.observed
  randomWorld := M.randomWorld
  natural_treatment := by intros; simp [randomWorld]
  consistency := by
    intro x a ω ha v
    simp only [randomWorld, M.consistency x a ω ha]
    simp
  nonDescendants := by
    intro x a v hv hd ω
    have hn : Sum.inl v ∉ M.equations.graph.descendants (Sum.inl x) :=
      fun hm => hd (h.projection.descendants x v hm)
    have he := M.equations.nonDescendants (.inl x) a (.inl v)
      (fun he => hv (Sum.inl.inj he)) hn ω
    have hi : M.liftIntervention (Intervention.single x a) =
        Intervention.single (Sum.inl x) a := by
      funext w
      cases w with
      | inl u =>
        by_cases hu : u = x
        · subst u; simp [liftIntervention]
        · simp [liftIntervention, Intervention.single_other hu,
            Intervention.single_other (show Sum.inl u ≠ Sum.inl x from fun he => hu (Sum.inl.inj he))]
      | inr l => simp [liftIntervention, Intervention.single_other]
    simpa [randomWorld, hv, intervened, intervene, hi, observed] using he
  markov := h.markov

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
