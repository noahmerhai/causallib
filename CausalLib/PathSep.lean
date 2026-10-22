-- ─────────────────────────────────────────────────────────────────────────────
-- SepDAG.lean
-- A self-contained DAG with TWO separation relations, built from scratch.
--
--   §5  wSep : separation along WALKS  (repeats allowed)   — kept for contrast
--   §6  pSep : separation along PATHS  (the relation we use)
--
-- A PATH is an undirected walk in which:
--   (1) consecutive vertices are adjacent            (`IsWalk`)
--   (2) no vertex appears twice                      (`verts.Nodup`)
--   (3) no undirected EDGE appears twice             (`NoDupEdges`)
-- All three are carried explicitly in `IsPath`.  Because edges are stored as
-- unordered pairs (`Sym2`), the two permutations `a→b` and `b→a` are the SAME
-- edge, so traversing one then the other is caught by (3) as redundant.
--
-- The degenerate collider `W → z ← W` (both parents the same vertex) is
-- redundant and is ruled out twice over: by (2) via
-- `path_triple_distinct`, and by (3) via `collider_same_parent_dupEdge`.
--
-- Nothing in this file is proved by routing through the walk relation.
-- `wSep` exists only for comparison (`pSep_of_wSep`); every statement about
-- `pSep` is established on paths directly.
--
-- STATUS: no `sorry`.  §8 lists the three axioms that are NOT claimed here,
-- as comments rather than stubs, so the file makes no unproved assertions.
-- ─────────────────────────────────────────────────────────────────────────────

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic
import CausalLib.DirectedGraph

namespace CausalLib

variable {V : Type*} [Fintype V] [DecidableEq V]

-- ─────────────────────────────────────────────────────────────────────────────
-- §1. The graph
-- ─────────────────────────────────────────────────────────────────────────────

/-- A directed acyclic graph: a `DirectedGraph` whose reachability relation is
    irreflexive.  Self-contained; no mixed/bidirected edges, so a pair of
    vertices carries at most one edge and no "bow" can arise. -/
structure SepDAG (V : Type*) [Fintype V] [DecidableEq V] where
  graph   : DirectedGraph V
  acyclic : ∀ v : V, graph.canReach v v = false

namespace SepDAG

/-- Directed edge `u → v`. -/
def hasEdge (G : SepDAG V) (u v : V) : Bool := G.graph.hasEdge u v

/-- Parents of `v`. -/
def parents (G : SepDAG V) (v : V) : Finset V := G.graph.inNeighbors v

/-- Children of `v`. -/
def children (G : SepDAG V) (v : V) : Finset V := G.graph.outNeighbors v

/-- Descendants of `v` (directed reachability). -/
def descendants (G : SepDAG V) (v : V) : Finset V := G.graph.reachable v

-- ─────────────────────────────────────────────────────────────────────────────
-- §2. Undirected adjacency and walks (the structural substrate)
-- ─────────────────────────────────────────────────────────────────────────────

/-- Undirected adjacency: an edge in either direction. -/
def Adj (G : SepDAG V) (a b : V) : Prop :=
  G.hasEdge a b = true ∨ G.hasEdge b a = true

lemma Adj_symm (G : SepDAG V) {a b : V} (h : G.Adj a b) : G.Adj b a := h.symm

/-- A walk: consecutive vertices adjacent.  This is the structural chain that a
    path is literally built on — it is not a separation relation. -/
def IsWalk (G : SepDAG V) (l : List V) : Prop := l.IsChain G.Adj

@[simp] lemma isWalk_nil (G : SepDAG V) : G.IsWalk ([] : List V) := List.isChain_nil
@[simp] lemma isWalk_singleton (G : SepDAG V) (a : V) : G.IsWalk [a] :=
  List.isChain_singleton a

lemma isWalk_cons₂ (G : SepDAG V) (a b : V) (l : List V) :
    G.IsWalk (a :: b :: l) ↔ G.Adj a b ∧ G.IsWalk (b :: l) :=
  List.isChain_cons_cons

lemma isWalk_reverse (G : SepDAG V) (l : List V) : G.IsWalk l.reverse ↔ G.IsWalk l := by
  unfold IsWalk
  rw [List.isChain_reverse]
  exact ⟨fun h => h.imp (fun _ _ => Or.symm), fun h => h.imp (fun _ _ => Or.symm)⟩

-- ─────────────────────────────────────────────────────────────────────────────
-- §3. Undirected edges of a sequence, and the no-repeated-edge condition
-- ─────────────────────────────────────────────────────────────────────────────

/-- The undirected edges a vertex sequence traverses, each an unordered pair
    `s(a,b) : Sym2 V`.  `Sym2` is what makes `a→b` and `b→a` the SAME edge, so
    traversing both permutations registers as one edge twice. -/
def edgePairs : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: t => s(a, b) :: edgePairs (b :: t)

/-- Condition (3): no undirected edge is traversed twice. -/
def NoDupEdges (verts : List V) : Prop := (edgePairs verts).Nodup

omit [Fintype V] [DecidableEq V] in
/-- Both endpoints of a traversed edge are vertices of the sequence. -/
lemma mem_of_mem_edgePairs :
    ∀ (l : List V) (e : Sym2 V), e ∈ edgePairs l → ∀ x, x ∈ e → x ∈ l := by
  intro l
  induction l with
  | nil => intro e he; simp [edgePairs] at he
  | cons a t ih =>
    cases t with
    | nil => intro e he; simp [edgePairs] at he
    | cons b t' =>
      intro e he x hx
      rw [edgePairs] at he
      rcases List.mem_cons.mp he with h | h
      · subst h
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem _ (ih e h x hx)

omit [Fintype V] [DecidableEq V] in
/-- **(2) ⇒ (3).**  A vertex-simple sequence never repeats an edge. -/
lemma noDupEdges_of_nodup : ∀ l : List V, l.Nodup → NoDupEdges l := by
  intro l
  induction l with
  | nil => intro _; simp [NoDupEdges, edgePairs]
  | cons a t ih =>
    cases t with
    | nil => intro _; simp [NoDupEdges, edgePairs]
    | cons b t' =>
      intro hnd
      rw [NoDupEdges, edgePairs, List.nodup_cons]
      have hnd' : (b :: t').Nodup := (List.nodup_cons.mp hnd).2
      refine ⟨?_, ih hnd'⟩
      intro hmem
      have ha : a ∈ (b :: t') :=
        mem_of_mem_edgePairs (b :: t') _ hmem a (by rw [Sym2.mem_iff]; exact Or.inl rfl)
      exact (List.nodup_cons.mp hnd).1 ha

-- ─────────────────────────────────────────────────────────────────────────────
-- §4. Paths, and the W → z ← W redundancy
-- ─────────────────────────────────────────────────────────────────────────────

/-- A **simple path**: adjacency chain, vertices distinct, edges distinct.
    All three conditions carried explicitly. -/
def IsPath (G : SepDAG V) (verts : List V) : Prop :=
  G.IsWalk verts ∧ verts.Nodup ∧ NoDupEdges verts

lemma IsPath.isWalk {G : SepDAG V} {l : List V} (h : G.IsPath l) : G.IsWalk l := h.1
lemma IsPath.nodup {G : SepDAG V} {l : List V} (h : G.IsPath l) : l.Nodup := h.2.1
lemma IsPath.noDupEdges {G : SepDAG V} {l : List V} (h : G.IsPath l) :
    NoDupEdges l := h.2.2

/-- Reversing a path gives a path.  Condition (3) is re-derived from (2) via
    `noDupEdges_of_nodup`, so no separate edge-reversal lemma is needed. -/
lemma IsPath.reverse {G : SepDAG V} {l : List V} (h : G.IsPath l) :
    G.IsPath l.reverse := by
  refine ⟨(isWalk_reverse G l).mpr h.1, List.nodup_reverse.mpr h.2.1, ?_⟩
  exact noDupEdges_of_nodup _ (List.nodup_reverse.mpr h.2.1)

/-- **Three consecutive vertices of a path are pairwise distinct.** -/
lemma path_triple_distinct (G : SepDAG V) {a b c : V} {rest : List V}
    (h : G.IsPath (a :: b :: c :: rest)) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hnd : (a :: b :: c :: rest).Nodup := h.2.1
  rw [List.nodup_cons] at hnd
  obtain ⟨ha, hnd2⟩ := hnd
  rw [List.nodup_cons] at hnd2
  obtain ⟨hb, _⟩ := hnd2
  refine ⟨?_, ?_, ?_⟩
  · intro h'; exact ha (by rw [h']; exact List.mem_cons_self ..)
  · intro h'; exact hb (by rw [h']; exact List.mem_cons_self ..)
  · intro h'; exact ha (by rw [h']; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- **`W → z ← W` is edge-redundant.**  If the two neighbours of an interior
    vertex coincide, the sequence traverses the SAME unordered edge twice, so
    condition (3) fails.  (Both permutations `W→z` and `z→W` are `s(W,z)`.) -/
lemma collider_same_parent_dupEdge (W z : V) (rest : List V) :
    ¬ NoDupEdges (W :: z :: W :: rest) := by
  intro h
  rw [NoDupEdges, edgePairs, edgePairs, List.nodup_cons] at h
  exact h.1 (List.mem_cons.mpr (Or.inl Sym2.eq_swap))

/-- **`W → z ← W` cannot occur in a path** — ruled out by (2) as well:
    the first and third vertices would be equal, contradicting distinctness. -/
lemma path_no_same_parent_collider (G : SepDAG V) (W z : V) (rest : List V) :
    ¬ G.IsPath (W :: z :: W :: rest) := by
  intro h
  exact (path_triple_distinct G h).2.2 rfl

-- ─────────────────────────────────────────────────────────────────────────────
-- §5. Blocking
-- ─────────────────────────────────────────────────────────────────────────────

/-- `curr` is a COLLIDER on `(prev, curr, next)`: both neighbours point in. -/
def isCollider (G : SepDAG V) (prev curr next : V) : Bool :=
  G.hasEdge prev curr && G.hasEdge next curr

/-- Is the segment `(prev, curr, next)` blocked by `Z`?
    Non-collider: blocked when `curr ∈ Z`.
    Collider:     blocked when neither `curr` nor a descendant is in `Z`. -/
def segmentBlocked (G : SepDAG V) (Z : Finset V) (prev curr next : V) : Bool :=
  if G.isCollider prev curr next then
    !(curr ∈ Z || (G.descendants curr ∩ Z).Nonempty)
  else
    curr ∈ Z

/-- A sequence is blocked by `Z` when some interior segment is blocked. -/
def seqBlocked (G : SepDAG V) (Z : Finset V) : List V → Bool
  | []                           => false
  | [_]                          => false
  | [_, _]                       => false
  | prev :: curr :: next :: rest =>
      G.segmentBlocked Z prev curr next || G.seqBlocked Z (curr :: next :: rest)

-- ── reversal invariance of blocking ─────────────────────────────────────────

private lemma isCollider_symm (G : SepDAG V) (p c n : V) :
    G.isCollider p c n = G.isCollider n c p := by
  simp [isCollider, Bool.and_comm]

private lemma segmentBlocked_symm (G : SepDAG V) (Z : Finset V) (p c n : V) :
    G.segmentBlocked Z p c n = G.segmentBlocked Z n c p := by
  simp [segmentBlocked, isCollider_symm]

private lemma seqBlocked_cons_cons (G : SepDAG V) (Z : Finset V) (a b : V) (l : List V) :
    G.seqBlocked Z (a :: b :: l)
      = ((l.head?.elim false (fun n => G.segmentBlocked Z a b n))
          || G.seqBlocked Z (b :: l)) := by
  cases l <;> rfl

private lemma seqBlocked_cons (G : SepDAG V) (Z : Finset V) (a : V) (L : List V) :
    G.seqBlocked Z (a :: L)
      = ((L.head?.elim false
            (fun b => L.tail.head?.elim false (fun n => G.segmentBlocked Z a b n)))
          || G.seqBlocked Z L) := by
  cases L with
  | nil => rfl
  | cons b L' => cases L' <;> rfl

private lemma seqBlocked_snoc (G : SepDAG V) (Z : Finset V) :
    ∀ (pre : List V) (c b x : V),
      G.seqBlocked Z (pre ++ [c, b, x])
        = (G.seqBlocked Z (pre ++ [c, b]) || G.segmentBlocked Z c b x) := by
  intro pre
  induction pre with
  | nil => intro c b x; simp [seqBlocked]
  | cons p pre ih =>
      intro c b x
      simp only [List.cons_append]
      rw [seqBlocked_cons (a := p) (L := pre ++ [c, b, x]),
          seqBlocked_cons (a := p) (L := pre ++ [c, b]), ih]
      have h1 : (pre ++ [c, b, x]).head? = (pre ++ [c, b]).head? := by cases pre <;> rfl
      have h2 : (pre ++ [c, b, x]).tail.head? = (pre ++ [c, b]).tail.head? := by
        cases pre with
        | nil => rfl
        | cons q pre' => cases pre' <;> rfl
      rw [h1, h2, Bool.or_assoc]

/-- Blocking is invariant under reversal. -/
lemma seqBlocked_reverse (G : SepDAG V) (Z : Finset V) (l : List V) :
    G.seqBlocked Z l.reverse = G.seqBlocked Z l := by
  induction l with
  | nil => rfl
  | cons a t iht =>
    match t, iht with
    | [], _ => rfl
    | [b], _ => rfl
    | b :: h :: t'', iht =>
        have hrev : (a :: b :: h :: t'').reverse = t''.reverse ++ [h, b, a] := by
          simp [List.reverse_cons]
        have hrev2 : t''.reverse ++ [h, b] = (b :: h :: t'').reverse := by
          simp [List.reverse_cons]
        rw [hrev, seqBlocked_snoc, hrev2, iht,
            seqBlocked_cons_cons (a := a) (b := b) (l := h :: t'')]
        simp only [List.head?_cons, Option.elim_some]
        rw [segmentBlocked_symm G Z a b h, Bool.or_comm]

-- ─────────────────────────────────────────────────────────────────────────────
-- §6. wSep — separation along WALKS (kept only for contrast)
-- ─────────────────────────────────────────────────────────────────────────────

/-- **w-separation**: every WALK from `X` to `Y` is blocked by `Z`.
    Included so the two notions can be compared; it is NOT used to prove
    anything about `pSep` below. -/
def wSep (G : SepDAG V) (X Y : V) (Z : Finset V) : Prop :=
  ∀ l : List V, G.IsWalk l → l.head? = some X → l.getLast? = some Y →
    G.seqBlocked Z l = true

/-- Set-level w-separation. -/
def wSepSet (G : SepDAG V) (X Y Z : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, G.wSep x y Z

theorem wSep_symm (G : SepDAG V) (X Y : V) (Z : Finset V) (h : G.wSep X Y Z) :
    G.wSep Y X Z := by
  intro l hw hh hl
  rw [← seqBlocked_reverse G Z l]
  refine h l.reverse ((isWalk_reverse G l).mpr hw) ?_ ?_
  · rwa [List.head?_reverse]
  · rwa [List.getLast?_reverse]

-- ─────────────────────────────────────────────────────────────────────────────
-- §7. pSep — separation along PATHS (the relation we use)
-- ─────────────────────────────────────────────────────────────────────────────

/-- **path-separation** (X ⊥ Y | Z): every simple PATH from `X` to `Y` is
    blocked by `Z`.  Quantifies over paths only. -/
def pSep (G : SepDAG V) (X Y : V) (Z : Finset V) : Prop :=
  ∀ l : List V, G.IsPath l → l.head? = some X → l.getLast? = some Y →
    G.seqBlocked Z l = true

/-- Set-level path-separation. -/
def pSepSet (G : SepDAG V) (X Y Z : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, G.pSep x y Z

/-- Every path is a walk, so blocking all walks blocks all paths.  This is the
    ONLY link between the two relations, and it is used nowhere below. -/
theorem pSep_of_wSep (G : SepDAG V) (X Y : V) (Z : Finset V)
    (h : G.wSep X Y Z) : G.pSep X Y Z :=
  fun l hp hh hl => h l hp.isWalk hh hl

/-- **Symmetry**, proved directly on paths: reverse the path (still a path by
    `IsPath.reverse`) and use reversal-invariance of blocking. -/
theorem pSep_symm (G : SepDAG V) (X Y : V) (Z : Finset V) (h : G.pSep X Y Z) :
    G.pSep Y X Z := by
  intro l hp hh hl
  rw [← seqBlocked_reverse G Z l]
  refine h l.reverse hp.reverse ?_ ?_
  · rwa [List.head?_reverse]
  · rwa [List.getLast?_reverse]

theorem pSepSet_symm (G : SepDAG V) (X Y Z : Finset V) :
    G.pSepSet X Y Z ↔ G.pSepSet Y X Z := by
  constructor
  · intro h y hy x hx; exact pSep_symm G x y Z (h x hx y hy)
  · intro h x hx y hy; exact pSep_symm G y x Z (h y hy x hx)

/-- **Decomposition**, proved directly on paths: pure union-membership
    projection, no path surgery required. -/
theorem pSepSet_decomp (G : SepDAG V) (X Y W Z : Finset V) :
    G.pSepSet X (Y ∪ W) Z → G.pSepSet X Y Z ∧ G.pSepSet X W Z := by
  intro h
  exact ⟨fun x hx y hy => h x hx y (Finset.mem_union.mpr (.inl hy)),
         fun x hx w hw => h x hx w (Finset.mem_union.mpr (.inr hw))⟩

/-- Enlarging the target set can only strengthen the hypothesis. -/
theorem pSepSet_subset (G : SepDAG V) (X Y Y' Z : Finset V) (hsub : Y' ⊆ Y) :
    G.pSepSet X Y Z → G.pSepSet X Y' Z :=
  fun h x hx y hy => h x hx y (hsub hy)

-- ─────────────────────────────────────────────────────────────────────────────
-- §8. Not claimed here
-- ─────────────────────────────────────────────────────────────────────────────

-- The remaining three graphoid axioms — Weak Union, Contraction and
-- Intersection — are deliberately NOT stated as theorems in this file, so that
-- nothing here is asserted without proof.
--
--   Weak Union    pSepSet X (Y ∪ W) Z → pSepSet X Y (Z ∪ W) ∧ pSepSet X W (Z ∪ Y)
--   Contraction   pSepSet X Y Z → pSepSet X W (Z ∪ Y) → pSepSet X (Y ∪ W) Z
--   Intersection  pSepSet X Y (Z ∪ W) → pSepSet X W (Z ∪ Y) → pSepSet X (Y ∪ W) Z
--
-- Each is proved by contradiction from an ACTIVE path, and the standard
-- argument (Verma's Active Path Lemma) constructs its witness by gluing a
-- directed chain onto a prefix.  That construction does not respect
-- simplicity: the appended chain may revisit a vertex already on the prefix.
-- Closing them on `pSep` therefore requires, in addition, a shortcutting
-- result of the form
--
--   active sequence from X to Y given Z  →  active PATH from X to Y given Z
--
-- proved by taking a minimum-length active witness and showing it is `Nodup`.
-- That is the next piece of work; it is not assumed anywhere above.

end SepDAG
end CausalLib
