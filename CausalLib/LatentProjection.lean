import CausalLib.GraphSurgery
import Mathlib.Data.Fintype.Sum

/-! A relational definition of latent projection. Observed vertices are the left
summand and hidden vertices the right summand. The relation specifies both edge
types, including bows, without assuming a probability model. -/

namespace CausalLib

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

namespace DAG

private theorem chain_descendant (D : DAG (V ⊕ L)) (a c : V ⊕ L)
    (tail : List (V ⊕ L)) (b : V ⊕ L)
    (hc : (a :: c :: tail).IsChain (fun u v => D.hasEdge u v = true))
    (ht : (a :: c :: tail).getLast? = some b) : b ∈ D.descendants a := by
  induction tail generalizing a c with
  | nil =>
    have hcb : c = b := Option.some.inj ht
    subst b
    exact D.hasEdge_mem_descendants (List.isChain_cons_cons.mp hc).1
  | cons d ds ih =>
    have hs := List.isChain_cons_cons.mp hc
    exact D.descendants_trans (D.hasEdge_mem_descendants hs.1)
      (ih c d hs.2 (by simpa using ht))

/-- A directed path whose interior vertices are hidden. -/
def HiddenDirectedPath (D : DAG (V ⊕ L)) (a b : V ⊕ L) : Prop :=
  ∃ p : List (V ⊕ L), p.IsChain (fun u v => D.hasEdge u v = true) ∧
    p.Nodup ∧ p.head? = some a ∧ p.getLast? = some b ∧
    2 ≤ p.length ∧ ∀ w ∈ p.dropLast.tail, ∃ l, w = Sum.inr l

/-- A hidden cause reaches an observed vertex with no observed interior. -/
def HiddenCause (D : DAG (V ⊕ L)) (l : L) (v : V) : Prop :=
  D.HiddenDirectedPath (.inr l) (.inl v)

theorem HiddenDirectedPath.mem_descendants {D : DAG (V ⊕ L)} {a b : V ⊕ L}
    (h : D.HiddenDirectedPath a b) : b ∈ D.descendants a := by
  rcases h with ⟨p, hc, _, hh, ht, hl, _⟩
  cases p with
  | nil => simp at hl
  | cons u p =>
    have hua : u = a := Option.some.inj hh
    subst u
    cases p with
    | nil => simp at hl
    | cons c tail => exact chain_descendant D a c tail b hc ht

private theorem not_self_descendant (D : DAG (V ⊕ L)) (a : V ⊕ L) :
    a ∉ D.descendants a := by
  intro ha
  have he : D.canReach a a = true := decide_eq_true ha
  rw [D.canReach_self] at he
  contradiction

private theorem chain_mem_descendant (D : DAG (V ⊕ L)) (a b : V ⊕ L)
    (tail : List (V ⊕ L)) (hc : (a :: tail).IsChain (fun u v => D.hasEdge u v = true))
    (hb : b ∈ tail) : b ∈ D.descendants a := by
  induction tail generalizing a with
  | nil => simp at hb
  | cons c rest ih =>
    have hs := List.isChain_cons_cons.mp hc
    rcases List.mem_cons.mp hb with he | hm
    · subst b
      exact D.hasEdge_mem_descendants hs.1
    · exact D.descendants_trans (D.hasEdge_mem_descendants hs.1) (ih c hs.2 hm)

private theorem chain_nodup (D : DAG (V ⊕ L)) (p : List (V ⊕ L))
    (hc : p.IsChain (fun u v => D.hasEdge u v = true)) : p.Nodup := by
  induction p with
  | nil => simp
  | cons a tail ih =>
    apply List.nodup_cons.mpr
    exact ⟨fun ha => not_self_descendant D a (chain_mem_descendant D a a tail hc ha),
      ih hc.tail⟩

private theorem exists_chain_of_reachable (D : DAG (V ⊕ L)) (n : ℕ) (a b : V ⊕ L)
    (h : b ∈ D.reachableN n a) :
    ∃ tail, tail ≠ [] ∧ (a :: tail).IsChain (fun u v => D.hasEdge u v = true) ∧
      (a :: tail).getLast? = some b := by
  induction n generalizing a with
  | zero => simp [DAG.reachableN, DirectedGraph.reachableN] at h
  | succ n ih =>
    rw [D.mem_reachableN_succ_iff] at h
    rcases h with he | ⟨c, he, hb⟩
    · exact ⟨[b], by simp, List.isChain_cons_cons.mpr
        ⟨(D.mem_outNeighbors_iff a b).mp he, .singleton _⟩, rfl⟩
    · obtain ⟨tail, _, hc, ht⟩ := ih c hb
      refine ⟨c :: tail, by simp, ?_, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨(D.mem_outNeighbors_iff a c).mp he, hc⟩
      · simpa using ht

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
private theorem split_first_observed (p : List (V ⊕ L))
    (h : ∃ v, Sum.inl v ∈ p) :
    ∃ pre v post, p = pre ++ Sum.inl v :: post ∧
      ∀ w ∈ pre, ∃ l, w = Sum.inr l := by
  induction p with
  | nil => simp at h
  | cons w tail ih =>
    cases w with
    | inl v => exact ⟨[], v, tail, rfl, by simp⟩
    | inr l =>
      have hm : ∃ v, Sum.inl v ∈ tail := by simpa using h
      obtain ⟨pre, v, post, he, hh⟩ := ih hm
      refine ⟨Sum.inr l :: pre, v, post, by simp [he], ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with he | hw
      · exact ⟨l, he⟩
      · exact hh w hw

private noncomputable def projectedDirected (D : DAG (V ⊕ L)) : DirectedGraph V := by
  classical
  exact {
    adj := fun x y => decide (D.HiddenDirectedPath (.inl x) (.inl y))
    no_self_loop := fun x => by
      apply Bool.eq_false_iff.mpr
      intro he
      exact not_self_descendant D (.inl x) (of_decide_eq_true he).mem_descendants
  }

private theorem projected_reachable (D : DAG (V ⊕ L)) (n : ℕ) (x y : V)
    (h : y ∈ (projectedDirected D).reachableN n x) :
    Sum.inl y ∈ D.descendants (Sum.inl x) := by
  classical
  induction n generalizing x with
  | zero => simp [DirectedGraph.reachableN] at h
  | succ n ih =>
    rw [DirectedGraph.mem_reachableN_succ_iff] at h
    rcases h with he | ⟨z, he, hz⟩
    · have hp : D.HiddenDirectedPath (.inl x) (.inl y) :=
        of_decide_eq_true ((DirectedGraph.mem_outNeighbors_iff _ _ _).mp he)
      exact hp.mem_descendants
    · have hp : D.HiddenDirectedPath (.inl x) (.inl z) :=
        of_decide_eq_true ((DirectedGraph.mem_outNeighbors_iff _ _ _).mp he)
      exact D.descendants_trans hp.mem_descendants (ih z hz)

/-- The ADMG induced by marginalizing hidden vertices. This construction uses
classical decisions of path existence; it is not an executable search algorithm. -/
noncomputable def latentProjection (D : DAG (V ⊕ L)) : ADMG V := by
  classical
  exact {
    toDAG := {
      toDirectedGraph := projectedDirected D
      acyclic := fun x => by
        apply Bool.eq_false_iff.mpr
        intro he
        exact not_self_descendant D (.inl x)
          (projected_reachable D _ x x (of_decide_eq_true he))
    }
    bidirected := fun x y => decide (x ≠ y ∧ ∃ l, D.HiddenCause l x ∧ D.HiddenCause l y)
    bid_no_loop := fun x => by simp
    bid_symm := fun x y => by
      congr 1
      apply propext
      constructor <;> rintro ⟨hne, l, hx, hy⟩
      · exact ⟨hne.symm, l, hy, hx⟩
      · exact ⟨hne.symm, l, hy, hx⟩
  }

/-- Exact latent projection onto observed vertices. -/
structure LatentProjection (D : DAG (V ⊕ L)) (G : ADMG V) : Prop where
  directed : ∀ x y, G.hasEdge x y = true ↔ D.HiddenDirectedPath (.inl x) (.inl y)
  bidirected : ∀ x y, G.bidirected x y = true ↔
    x ≠ y ∧ ∃ l, D.HiddenCause l x ∧ D.HiddenCause l y

theorem latentProjection_spec (D : DAG (V ⊕ L)) : D.LatentProjection D.latentProjection := by
  classical
  constructor <;> intro x y <;> simp [latentProjection, ADMG.hasEdge, ADMG.directed,
    hasEdge, projectedDirected, DirectedGraph.hasEdge]

private theorem projected_chain (D : DAG (V ⊕ L)) {G : ADMG V}
    (hp : D.LatentProjection G) (tail : List (V ⊕ L)) (x y : V)
    (hc : (Sum.inl x :: tail).IsChain (fun u v => D.hasEdge u v = true))
    (ht : (Sum.inl x :: tail).getLast? = some (Sum.inl y)) :
    x = y ∨ y ∈ G.descendants x := by
  have step : ∀ n tail, tail.length = n → ∀ x y,
      (Sum.inl x :: tail).IsChain (fun u v => D.hasEdge u v = true) →
      (Sum.inl x :: tail).getLast? = some (Sum.inl y) →
      x = y ∨ y ∈ G.descendants x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro tail hn x y hc ht
      by_cases he : tail = []
      · subst tail
        exact Or.inl (Sum.inl.inj (Option.some.inj ht))
      have hlast : tail.getLast? = some (Sum.inl y) := by
        cases tail with
        | nil => contradiction
        | cons w rest => simpa using ht
      obtain ⟨pre, z, post, hsplit, hhidden⟩ :=
        split_first_observed tail ⟨y, List.mem_of_getLast? hlast⟩
      subst tail
      have hc' : ((Sum.inl x :: pre) ++ Sum.inl z :: post).IsChain
          (fun u v => D.hasEdge u v = true) := hc
      have hs := List.isChain_split.mp hc'
      have hpath : D.HiddenDirectedPath (.inl x) (.inl z) := by
        refine ⟨(Sum.inl x :: pre) ++ [Sum.inl z], hs.1,
          chain_nodup D _ hs.1, ?_, ?_, ?_, ?_⟩
        · rfl
        · exact List.getLast?_concat
        · simp
        · change ∀ w ∈ (((Sum.inl x :: pre) ++ [Sum.inl z]).dropLast).tail,
            ∃ l, w = Sum.inr l
          rw [List.dropLast_concat]
          exact hhidden
      have hedge := G.toDAG.hasEdge_mem_descendants ((hp.directed x z).mpr hpath)
      have ht' : (Sum.inl z :: post).getLast? = some (Sum.inl y) := by
        simpa only [← List.cons_append, List.getLast?_append_cons] using ht
      have hn' : post.length < n := by simp only [List.length_append, List.length_cons] at hn; omega
      rcases ih post.length hn' post rfl z y hs.2 ht' with hz | hy
      · subst z
        exact Or.inr hedge
      · exact Or.inr (G.toDAG.descendants_trans hedge hy)
  exact step tail.length tail rfl x y hc ht

/-- Marginalizing hidden vertices preserves directed descendants between
observed endpoints. This follows from the edge-level projection relation. -/
theorem LatentProjection.descendants {D : DAG (V ⊕ L)} {G : ADMG V}
    (hp : D.LatentProjection G) (x y : V)
    (hd : Sum.inl y ∈ D.descendants (Sum.inl x)) : y ∈ G.descendants x := by
  obtain ⟨tail, _, hc, ht⟩ := exists_chain_of_reachable D _ (.inl x) (.inl y) hd
  rcases projected_chain D hp tail x y hc ht with he | hy
  · subst y
    exact False.elim (not_self_descendant D (.inl x) hd)
  · exact hy

theorem hiddenDirectedPath_of_edge (D : DAG (V ⊕ L)) {a b : V ⊕ L}
    (h : D.hasEdge a b = true) : D.HiddenDirectedPath a b := by
  have hn : a ≠ b := by
    intro he
    subst b
    change D.adj a a = true at h
    rw [D.no_self_loop] at h
    contradiction
  exact ⟨[a, b], by simp [h], by simp [hn], rfl, rfl, by simp, by simp⟩

/-- Without hidden vertices, latent projection leaves directed edges unchanged. -/
theorem hiddenDirectedPath_iff_edge [IsEmpty L] (D : DAG (V ⊕ L)) (a b : V ⊕ L) :
    D.HiddenDirectedPath a b ↔ D.hasEdge a b = true := by
  constructor
  · rintro ⟨p, hc, _, hh, ht, hl, hi⟩
    cases p with
    | nil => simp at hl
    | cons u p =>
      cases p with
      | nil => simp at hl
      | cons v p =>
        cases p with
        | nil =>
          have hu : u = a := Option.some.inj hh
          have hv : v = b := Option.some.inj ht
          subst u; subst v
          simpa using hc
        | cons w p =>
          have hv : v ∈ (u :: v :: w :: p).dropLast.tail := by simp
          obtain ⟨l, _⟩ := hi v hv
          exact isEmptyElim l
  · exact D.hiddenDirectedPath_of_edge

theorem not_hiddenDirectedPath_of_no_edges (D : DAG (V ⊕ L))
    (he : ∀ a b, D.hasEdge a b = false) (a b : V ⊕ L) :
    ¬ D.HiddenDirectedPath a b := by
  rintro ⟨p, hc, _, _, _, hl, _⟩
  cases p with
  | nil => simp at hl
  | cons u p =>
    cases p with
    | nil => simp at hl
    | cons v p =>
      have hv : D.hasEdge u v = true := (List.isChain_cons_cons.mp hc).1
      rw [he] at hv
      contradiction

end DAG
end CausalLib
