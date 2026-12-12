import CausalLib.Adjustment

/-! Identification compares models on a fixed full DAG through their observed
distributions, allowing different structural functions and exogenous sample spaces. -/

namespace CausalLib

universe u

variable {V L : Type u} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
variable {State : V → Type*} [∀ v, Fintype (State v)]

noncomputable section

/-- A distribution belongs to the observational model class of the full DAG `D`. -/
def ObservationalModelClass (D : DAG (V ⊕ L)) (p : FiniteDistribution (∀ v, State v)) : Prop :=
  ∃ (Ω : Type*) (_ : Fintype Ω) (M : CausalModel V L State Ω),
    M.Compatible D ∧ M.observationalDist = p

/-- Identification at an observed distribution. Every compatible structural
model producing that distribution agrees on the queried outcome marginal.
Universe parameters permit the two noise spaces to differ. -/
def IdentifiableAt (D : DAG (V ⊕ L)) (p : FiniteDistribution (∀ v, State v))
    (x : V) (a : State x) (y : V) : Prop :=
  ∀ {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (M₁ : CausalModel V L State Ω₁) (M₂ : CausalModel V L State Ω₂),
    M₁.Compatible D → M₂.Compatible D →
    M₁.observationalDist = p → M₂.observationalDist = p →
    ∀ b, M₁.doProb x a y b = M₂.doProb x a y b

/-- Back-door blocking identifies the effect throughout the compatible model
class at any observational distribution satisfying overlap. -/
theorem backdoor_identifiable {D : DAG (V ⊕ L)} {p : FiniteDistribution (∀ v, State v)}
    {x y : V} {Z : Finset V}
    (h : D.backdoorCriterion (.inl x) (.inl y) (Z.map Function.Embedding.inl)) (a : State x)
    (overlap : p.Overlap x a Z) : IdentifiableAt D p x a y := by
  intro Ω₁ Ω₂ _ _ M₁ M₂ hc₁ hc₂ hp₁ hp₂ b
  have ho₁ : M₁.Overlap x a Z := by simpa [CausalModel.Overlap, hp₁] using overlap
  have ho₂ : M₂.Overlap x a Z := by simpa [CausalModel.Overlap, hp₂] using overlap
  rw [M₁.backdoor_adjustment hc₁ h a b ho₁,
    M₂.backdoor_adjustment hc₂ h a b ho₂, hp₁, hp₂]

/-- Pairwise formulation, with arbitrary finite exogenous sample spaces. -/
theorem CausalModel.doProb_eq_of_observationalDist_eq
    {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (M₁ : CausalModel V L State Ω₁) (M₂ : CausalModel V L State Ω₂)
    {D : DAG (V ⊕ L)} (hc₁ : M₁.Compatible D) (hc₂ : M₂.Compatible D)
    (hp : M₁.observationalDist = M₂.observationalDist)
    {x y : V} {Z : Finset V}
    (h : D.backdoorCriterion (.inl x) (.inl y) (Z.map Function.Embedding.inl))
    (a : State x) (b : State y) (overlap : M₁.Overlap x a Z) :
    M₁.doProb x a y b = M₂.doProb x a y b := by
  have ho : M₂.Overlap x a Z := by
    simpa [CausalModel.Overlap, hp] using overlap
  rw [M₁.backdoor_adjustment hc₁ h a b overlap,
    M₂.backdoor_adjustment hc₂ h a b ho, hp]

/-- Identification of the entire queried outcome distribution. -/
theorem CausalModel.outcomeDist_eq_of_observationalDist_eq
    {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (M₁ : CausalModel V L State Ω₁) (M₂ : CausalModel V L State Ω₂)
    {D : DAG (V ⊕ L)} (hc₁ : M₁.Compatible D) (hc₂ : M₂.Compatible D)
    (hp : M₁.observationalDist = M₂.observationalDist)
    {x y : V} {Z : Finset V}
    (h : D.backdoorCriterion (.inl x) (.inl y) (Z.map Function.Embedding.inl))
    (a : State x) (overlap : M₁.Overlap x a Z) :
    M₁.outcomeDist x a y = M₂.outcomeDist x a y := by
  ext b
  exact M₁.doProb_eq_of_observationalDist_eq M₂ hc₁ hc₂ hp h a b overlap

end
end CausalLib
