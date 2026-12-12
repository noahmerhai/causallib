import CausalLib.ID

/-! Transfer of identification counterexamples from a subgraph to its full DAG. -/

namespace CausalLib

namespace DAG

theorem ancestors_card_lt_of_edge {W : Type*} [Fintype W] [DecidableEq W] (D : DAG W)
    {a b : W} (edge : D.hasEdge a b = true) : (D.ancestors a).card < (D.ancestors b).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  have hab := D.hasEdge_mem_descendants edge
  refine ⟨?_, ?_⟩
  · intro w hw
    have reach : D.canReach w a = true := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      decide_eq_true (D.descendants_trans (of_decide_eq_true reach) hab)⟩
  · intro same
    have ha : a ∈ D.ancestors b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hab⟩
    rw [← same] at ha
    simp [ancestors, D.canReach_self] at ha

end DAG

namespace CausalModel

universe u
variable {V L : Type u} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
variable {State : V → Type*} {Ω : Type*} [Fintype Ω]

/-- Extend the graph of a structural model by ignoring the newly available parents. -/
def extendGraph (M : CausalModel V L State Ω) (D : DAG (V ⊕ L))
    (edges : ∀ a b, M.equations.graph.hasEdge a b = true → D.hasEdge a b = true) :
    CausalModel V L State Ω where
  latentState := M.latentState
  law := M.law
  equations := {
    graph := D
    rank := fun a => (D.ancestors a).card
    parent_rank := fun _ _ e => D.ancestors_card_lt_of_edge e
    equation := fun b parents ω =>
      M.equations.equation b (fun a => parents ⟨a.val, edges _ _ a.property⟩) ω }

theorem extendGraph_intervene (M : CausalModel V L State Ω) (D : DAG (V ⊕ L)) (edges)
    (I : Intervention State) (ω : Ω) :
    (M.extendGraph D edges).intervene I ω = M.intervene I ω := by
  let J := M.liftIntervention I
  have same : M.equations.solve J ω = (M.extendGraph D edges).equations.solve J ω := by
    apply StructuralEquations.solution_unique
    intro b
    exact M.equations.solve_eq J ω b
  exact funext fun v => congrFun same.symm (.inl v)

theorem extendGraph_observationalDist [∀ v, Fintype (State v)]
    (M : CausalModel V L State Ω) (D : DAG (V ⊕ L)) (edges) :
    (M.extendGraph D edges).observationalDist = M.observationalDist := by
  have he : (M.extendGraph D edges).observed = M.observed :=
    funext fun ω => by simpa using M.extendGraph_intervene D edges Intervention.empty ω
  unfold observationalDist
  rw [he]
  rfl

end CausalModel

namespace DAG

universe u
variable {V L : Type u} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- Removing edges preserves identification. Equivalently, every witness of
nonidentification on a subgraph extends to the larger DAG. -/
theorem JointEffectIdentifiable.of_supergraph {G D : DAG (V ⊕ L)} {X Y : Finset V}
    (id : D.JointEffectIdentifiable X Y)
    (edges : ∀ a b, G.hasEdge a b = true → D.hasEdge a b = true) :
    G.JointEffectIdentifiable X Y := by
  intro State _ N₁ N₂ _ _ M₁ M₂ p₁ p₂ g₁ g₂ loc₁ loc₂ ind₁ ind₂ pos obs f
  let e₁ := fun a b => g₁ ▸ edges a b
  let e₂ := fun a b => g₂ ▸ edges a b
  let T₁ := M₁.extendGraph D e₁
  let T₂ := M₂.extendGraph D e₂
  have l₁ : T₁.HasLocalNoise := fun v p ω η h => loc₁ v _ ω η h
  have l₂ : T₂.HasLocalNoise := fun v p ω η h => loc₂ v _ ω η h
  have obs₁ := M₁.extendGraph_observationalDist D e₁
  have obs₂ := M₂.extendGraph_observationalDist D e₂
  have eq := id State N₁ N₂ T₁ T₂ p₁ p₂ rfl rfl l₁ l₂ ind₁ ind₂
    (fun f => obs₁ ▸ pos f) (obs₁.trans (obs.trans obs₂.symm)) f
  simpa only [T₁, T₂, CausalModel.extendGraph_intervene,
    show (M₁.extendGraph D e₁).law = M₁.law from rfl,
    show (M₂.extendGraph D e₂).law = M₂.law from rfl] using eq

end DAG
end CausalLib
