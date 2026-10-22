import CausalLib.Backdoor

namespace CausalLib

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace DirectedGraph

/-- Deleting directed edges cannot create directed reachability. -/
lemma reachableN_subset_of_edges {H G : DirectedGraph V}
    (h : ∀ a b, H.hasEdge a b = true → G.hasEdge a b = true) :
    ∀ n a, H.reachableN n a ⊆ G.reachableN n a := by
  intro n
  induction n with
  | zero => intro a; simp
  | succ n ih =>
    intro a b hb
    rw [mem_reachableN_succ_iff] at hb ⊢
    have hedge : ∀ a b, b ∈ H.outNeighbors a → b ∈ G.outNeighbors a := by
      intro a b hb
      exact (mem_outNeighbors_iff G a b).mpr (h a b ((mem_outNeighbors_iff H a b).mp hb))
    rcases hb with hb | ⟨c, hc, hb⟩
    · exact Or.inl (hedge a b hb)
    · exact Or.inr ⟨c, hedge a c hc, ih c hb⟩

end DirectedGraph

namespace DAG

/-- Retain only directed edges accepted by `keep`. -/
def filterEdges (G : DAG V) (keep : V → V → Bool) : DAG V where
  adj a b := G.adj a b && keep a b
  no_self_loop a := by simp [G.no_self_loop a]
  acyclic a := by
    apply Bool.eq_false_iff.mpr
    intro ha
    have hmem : a ∈ (show DirectedGraph V from
        { adj := fun a b => G.adj a b && keep a b
          no_self_loop := fun a => by simp [G.no_self_loop a] }).reachable a :=
      of_decide_eq_true ha
    have horig := DirectedGraph.reachableN_subset_of_edges
      (H := { adj := fun a b => G.adj a b && keep a b
              no_self_loop := fun a => by simp [G.no_self_loop a] })
      (G := G.toDirectedGraph)
      (fun a b h => (Bool.and_eq_true_iff.mp h).1) (Fintype.card V) a hmem
    have hf : G.canReach a a = true := decide_eq_true horig
    rw [G.canReach_self] at hf
    contradiction

/-- Remove outgoing directed edges from `X`. -/
def cutOutgoing (G : DAG V) (X : Finset V) : DAG V :=
  G.filterEdges (fun a _ => decide (a ∉ X))

/-- Remove incoming directed edges into `X`. -/
def cutIncoming (G : DAG V) (X : Finset V) : DAG V :=
  G.filterEdges (fun _ b => decide (b ∉ X))

end DAG

namespace ADMG

/-- Remove outgoing directed edges, retaining all bidirected edges. This is
also the random-vertex graph of a single-world intervention on `X`. -/
def cutOutgoing (G : ADMG V) (X : Finset V) : ADMG V where
  toDAG := G.toDAG.cutOutgoing X
  bidirected := G.bidirected
  bid_no_loop := G.bid_no_loop
  bid_symm := G.bid_symm

/-- Remove incoming arrowheads: incoming directed edges and all bidirected
edges incident to `X`. -/
def cutIncoming (G : ADMG V) (X : Finset V) : ADMG V where
  toDAG := G.toDAG.cutIncoming X
  bidirected a b := G.bidirected a b && decide (a ∉ X ∧ b ∉ X)
  bid_no_loop a := by simp [G.bid_no_loop a]
  bid_symm a b := by simp [G.bid_symm a b, and_comm]

@[simp] lemma cutOutgoing_directed (G : ADMG V) (X : Finset V) (a b : V) :
    (G.cutOutgoing X).directed a b = (G.directed a b && decide (a ∉ X)) := rfl

@[simp] lemma cutOutgoing_bidirected (G : ADMG V) (X : Finset V) (a b : V) :
    (G.cutOutgoing X).bidirected a b = G.bidirected a b := rfl

lemma cutOutgoing_descendants_subset (G : ADMG V) (X : Finset V) (a : V) :
    (G.cutOutgoing X).descendants a ⊆ G.descendants a :=
  DirectedGraph.reachableN_subset_of_edges
    (H := (G.cutOutgoing X).toDAG.toDirectedGraph) (G := G.toDAG.toDirectedGraph)
    (fun _ _ h => (Bool.and_eq_true_iff.mp h).1) (Fintype.card V) a

lemma cutOutgoing_valid (G : ADMG V) (X : Finset V) (a b : V) (m : Mark)
    (h : Mark.valid (G.cutOutgoing X) a b m = true) : Mark.valid G a b m = true := by
  cases m with
  | dirFwd => exact (Bool.and_eq_true_iff.mp h).1
  | dirBack => exact (Bool.and_eq_true_iff.mp h).1
  | bidir => exact h

lemma cutOutgoing_validSteps (G : ADMG V) (X : Finset V) :
    ∀ P M, (G.cutOutgoing X).ValidSteps P M → G.ValidSteps P M
  | [], [], _ => trivial
  | [_], [], _ => trivial
  | a :: b :: P, m :: M, h =>
      ⟨G.cutOutgoing_valid X a b m h.1, G.cutOutgoing_validSteps X (b :: P) M h.2⟩
  | [], _ :: _, h => False.elim h
  | [_], _ :: _, h => False.elim h
  | _ :: _ :: _, [], h => False.elim h

lemma cutOutgoing_segmentBlocked (G : ADMG V) (X Z : Finset V) (c : V) (m n : Mark)
    (h : G.segmentBlocked Z c m n = true) :
    (G.cutOutgoing X).segmentBlocked Z c m n = true := by
  unfold segmentBlocked at h ⊢
  by_cases hc : isCollider m n = true
  · rw [if_pos hc] at h ⊢
    have hnz : c ∉ Z := by intro hz; simp [hz] at h
    have hd : ¬ (G.descendants c ∩ Z).Nonempty := by intro hd; simp [hd] at h
    have hd' : ¬ ((G.cutOutgoing X).descendants c ∩ Z).Nonempty := by
      intro ⟨v, hv⟩
      exact hd ⟨v, Finset.mem_inter.mpr
      ⟨G.cutOutgoing_descendants_subset X c (Finset.mem_inter.mp hv).1,
        (Finset.mem_inter.mp hv).2⟩⟩
    simp [hnz, hd']
  · rw [if_neg hc] at h ⊢
    exact h

lemma cutOutgoing_pathBlocked (G : ADMG V) (X Z : Finset V) :
    ∀ P M, G.pathBlocked Z P M = true → (G.cutOutgoing X).pathBlocked Z P M = true
  | [], _, h => h
  | [_], _, h => h
  | [_, _], _, h => h
  | _ :: _ :: _ :: _, [], h => h
  | _ :: _ :: _ :: _, [_], h => h
  | a :: b :: c :: P, m :: n :: M, h => by
      change (_ || _) = true at h ⊢
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact Bool.or_eq_true_iff.mpr (Or.inl (G.cutOutgoing_segmentBlocked X Z b m n h))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (G.cutOutgoing_pathBlocked X Z (b :: c :: P) (n :: M) h))

/-- Every path from `x` in the outgoing-deleted graph is an original backdoor
path. Original blocking persists because deletion cannot activate a collider. -/
theorem dSep_cutOutgoing_of_backdoorSep (G : ADMG V) {x y : V} {Z : Finset V}
    (hne : x ≠ y) (h : G.backdoorSep x y Z) : (G.cutOutgoing {x}).dSep x y Z := by
  intro P M hp hx hy
  have hback : G.IsBackdoorPath P M := by
    refine ⟨⟨G.cutOutgoing_validSteps {x} P M hp.1, hp.2⟩, ?_⟩
    rcases P with _ | ⟨a, P⟩
    · simp at hx
    have ha : a = x := Option.some.inj hx
    subst a
    rcases P with _ | ⟨b, P⟩
    · exact False.elim (hne (Option.some.inj hy))
    rcases M with _ | ⟨m, M⟩
    · exact False.elim hp.1
    cases m with
    | dirFwd => simpa [Mark.valid] using hp.1.1
    | dirBack => rfl
    | bidir => rfl
  exact G.cutOutgoing_pathBlocked {x} Z P M (h P M hback hx hy)

end ADMG
end CausalLib
