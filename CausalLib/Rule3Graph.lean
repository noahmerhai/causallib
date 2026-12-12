import CausalLib.DoCalculus

/-! The action-deletion and randomized-indicator separation tests for Rule 3. -/

namespace CausalLib.DAG

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem parent_hasReflDescIn (G : DAG V) {a b : V} {W : Finset V}
    (e : G.hasEdge a b = true) (h : G.hasReflDescIn b W) : G.hasReflDescIn a W := by
  rcases h with hb | ⟨c, hc⟩
  · exact Or.inr ⟨b, Finset.mem_inter.mpr ⟨G.hasEdge_mem_descendants e, hb⟩⟩
  · obtain ⟨hd, hw⟩ := Finset.mem_inter.mp hc
    exact Or.inr ⟨c, Finset.mem_inter.mpr ⟨G.descendants_trans (G.hasEdge_mem_descendants e) hd, hw⟩⟩

private theorem reflDesc_of_reachableN (G : DAG V) (W : Finset V) {n a b}
    (h : b ∈ G.reachableN n a) (hw : b ∈ W) : G.hasReflDescIn a W :=
  Or.inr ⟨b, Finset.mem_inter.mpr ⟨G.reachableN_subset_card a n h, hw⟩⟩

private theorem cutIncoming_reachable_conditioned (G : DAG V) (R W : Finset V)
    (hR : ∀ v ∈ R, ¬ G.hasReflDescIn v W) :
    ∀ n a b, b ∈ G.reachableN n a → b ∈ W → b ∈ (G.cutIncoming R).reachableN n a := by
  have keep {a b : V} (h : b ∈ G.outNeighbors a) (hb : G.hasReflDescIn b W) :
      b ∈ (G.cutIncoming R).outNeighbors a := by
    apply ((G.cutIncoming R).mem_outNeighbors a b).mpr
    change (G.hasEdge a b && decide (b ∉ R)) = true
    simp [(G.mem_outNeighbors a b).mp h, show b ∉ R from fun hr => hR b hr hb]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro a b h hb
    apply ((G.cutIncoming R).mem_reachableN_succ n a b).mpr
    rcases (G.mem_reachableN_succ n a b).mp h with h | ⟨c, hc, hcb⟩
    · exact Or.inl (keep h (Or.inl hb))
    · exact Or.inr ⟨c, keep hc (G.reflDesc_of_reachableN W hcb hb), ih c b hcb hb⟩

private theorem cutIncoming_edge_subset (G : DAG V) (R : Finset V) (a b : V)
    (h : (G.cutIncoming R).hasEdge a b = true) : G.hasEdge a b = true :=
  (Bool.and_eq_true_iff.mp h).1

/-- Cutting arrows into vertices with no conditioned descendants preserves
the set of colliders that conditioning can open. -/
theorem cutIncoming_hasReflDescIn_iff (G : DAG V) (R W : Finset V)
    (hR : ∀ v ∈ R, ¬ G.hasReflDescIn v W) (v : V) :
    (G.cutIncoming R).hasReflDescIn v W ↔ G.hasReflDescIn v W := by
  constructor
  · rintro (hv | ⟨w, hw⟩)
    · exact Or.inl hv
    · obtain ⟨hd, hmem⟩ := Finset.mem_inter.mp hw
      exact Or.inr ⟨w, Finset.mem_inter.mpr
        ⟨DirectedGraph.reachableN_subset_of_edges (G.cutIncoming_edge_subset R)
          (Fintype.card V) v hd, hmem⟩⟩
  · rintro (hv | ⟨w, hw⟩)
    · exact Or.inl hv
    · obtain ⟨hd, hmem⟩ := Finset.mem_inter.mp hw
      exact Or.inr ⟨w, Finset.mem_inter.mpr
        ⟨G.cutIncoming_reachable_conditioned R W hR _ _ _ hd hmem, hmem⟩⟩

private theorem direction_eq {G H : DAG V}
    (edges : ∀ a b, H.hasEdge a b = true → G.hasEdge a b = true)
    {a b : V} (h : H.Adj a b) : H.hasEdge a b = G.hasEdge a b := by
  rcases h with h | h
  · rw [h, edges _ _ h]
  · rw [H.no_2cycle h, G.no_2cycle (edges _ _ h)]

private theorem cutIncoming_segment_eq (G : DAG V) (R W : Finset V)
    (hR : ∀ v ∈ R, ¬ G.hasReflDescIn v W) {a b c : V}
    (hab : (G.cutIncoming R).Adj a b) (hbc : (G.cutIncoming R).Adj b c) :
    (G.cutIncoming R).segmentBlocked W a b c = G.segmentBlocked W a b c := by
  let H := G.cutIncoming R
  have hc : H.isCollider a b c = G.isCollider a b c := by
    simp only [H, isCollider, direction_eq (G.cutIncoming_edge_subset R) hab,
      direction_eq (G.cutIncoming_edge_subset R) hbc.symm]
  apply Bool.eq_iff_iff.mpr
  change H.segmentBlocked W a b c = true ↔ G.segmentBlocked W a b c = true
  unfold segmentBlocked
  rw [hc]
  by_cases hb : G.isCollider a b c = true
  · simp only [if_pos hb, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
    have he := G.cutIncoming_hasReflDescIn_iff R W hR b
    change (b ∉ W ∧ ¬ (H.descendants b ∩ W).Nonempty) ↔
      (b ∉ W ∧ ¬ (G.descendants b ∩ W).Nonempty)
    simpa only [hasReflDescIn, not_or] using not_congr he
  · simp [hb]

private theorem cutIncoming_pathBlocked_eq (G : DAG V) (R W : Finset V)
    (hR : ∀ v ∈ R, ¬ G.hasReflDescIn v W) :
    ∀ path, path.IsChain (G.cutIncoming R).Adj →
      (G.cutIncoming R).pathBlocked W path = G.pathBlocked W path
  | [], _ | [_], _ | [_, _], _ => rfl
  | a :: b :: c :: tail, h => by
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp h
    change (_ || _) = (_ || _)
    rw [G.cutIncoming_segment_eq R W hR hab (List.isChain_cons_cons.mp htail).1,
      G.cutIncoming_pathBlocked_eq R W hR (b :: c :: tail) htail]

private theorem active_backward_open (G : DAG V) (W : Finset V) {a b c : V}
    (hab : G.Adj a b) (hbc : G.hasEdge c b = true)
    (previous : G.hasEdge b a = true → G.hasReflDescIn a W)
    (openSeg : G.segmentBlocked W a b c = false) :
    G.hasReflDescIn b W := by
  rcases hab with he | he
  · exact (G.collider_seg_false_iff W a b c (by simp [isCollider, he, hbc])).mp openSeg
  · exact G.parent_hasReflDescIn he (previous he)

private theorem keep_edge (G : DAG V) (R : Finset V) {a b : V}
    (h : G.hasEdge a b = true) (hb : b ∉ R) : (G.cutIncoming R).hasEdge a b = true := by
  change (G.hasEdge a b && decide (b ∉ R)) = true
  simp [h, hb]

/-- An active path either survives the cut or has an active suffix starting
at the target of a deleted forward arrow. -/
private theorem active_suffix (G : DAG V) (R W : Finset V)
    (hR : ∀ v ∈ R, ¬ G.hasReflDescIn v W) :
    ∀ tail a b, (a :: b :: tail).IsChain G.Adj →
      G.pathBlocked W (a :: b :: tail) = false →
      (G.hasEdge b a = true → G.hasReflDescIn a W) →
      (a :: b :: tail).Nodup →
      (G.cutIncoming R).IsPath (a :: b :: tail) ∨
      ∃ path start, (G.cutIncoming R).IsPath path ∧ path.head? = some start ∧ start ∈ R ∧
        path.getLast? = (b :: tail).getLast? ∧ (G.cutIncoming R).pathBlocked W path = false := by
  let H := G.cutIncoming R
  have retains {a b : V} (he : G.Adj a b)
      (prev : G.hasEdge b a = true → G.hasReflDescIn a W) (hb : b ∉ R) : H.Adj a b :=
    he.imp (fun h => G.keep_edge R h hb)
      (fun h => G.keep_edge R h (fun hr => hR a hr (prev h)))
  intro tail
  induction tail with
  | nil =>
    intro a b hc _ prev hn
    by_cases hb : b ∈ R
    · exact Or.inr ⟨[b], b, H.isPath_singleton b, rfl, hb, rfl, rfl⟩
    · exact Or.inl ⟨List.isChain_pair.mpr (retains (List.isChain_pair.mp hc) prev hb), hn⟩
  | cons c tail ih =>
    intro a b hc hactive prev hn
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hc
    have ⟨hseg, hrest⟩ := Bool.or_eq_false_iff.mp hactive
    have after : G.hasEdge c b = true → G.hasReflDescIn b W :=
      fun he => G.active_backward_open W hab he prev hseg
    rcases ih b c htail hrest after hn.of_cons with hpath | ⟨path, start, hp, hh, hs, hl, ha⟩
    · by_cases hb : b ∈ R
      · exact Or.inr ⟨b :: c :: tail, b, hpath, rfl, hb, rfl,
          (G.cutIncoming_pathBlocked_eq R W hR _ hpath.1).trans hrest⟩
      · exact Or.inl ⟨List.isChain_cons_cons.mpr ⟨retains hab prev hb, hpath.1⟩, hn⟩
    · exact Or.inr ⟨path, start, hp, hh, hs, hl, ha⟩

section Indicator

variable (G : DAG V) (A : DAG (Option V))
variable (edges : ∀ a b, A.hasEdge (some a) (some b) = G.hasEdge a b)
variable (root : ∀ v, A.hasEdge v none = false)

include edges root in
private theorem reachableN_some_iff : ∀ n a b,
    some b ∈ A.reachableN n (some a) ↔ b ∈ G.reachableN n a := by
  have neighbor (a b : V) : some b ∈ A.outNeighbors (some a) ↔ b ∈ G.outNeighbors a := by
    rw [A.mem_outNeighbors, G.mem_outNeighbors, edges]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro a b
    rw [A.mem_reachableN_succ, G.mem_reachableN_succ, neighbor]
    apply or_congr_right
    constructor
    · rintro ⟨c, hc, hb⟩
      cases c with
      | none => simp [A.mem_outNeighbors, root] at hc
      | some c => exact ⟨c, (neighbor a c).mp hc, (ih c b).mp hb⟩
    · rintro ⟨c, hc, hb⟩
      exact ⟨some c, (neighbor a c).mpr hc, (ih c b).mpr hb⟩

include edges root in
private theorem indicator_open_iff (v : V) (W : Finset V) :
    A.hasReflDescIn (some v) (W.map Function.Embedding.some) ↔ G.hasReflDescIn v W := by
  constructor
  · rintro (h | ⟨w, hwInter⟩)
    · exact Or.inl ((Finset.mem_map' Function.Embedding.some).mp h)
    · obtain ⟨hd, hmem⟩ := Finset.mem_inter.mp hwInter
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hmem
      have hd' := (reachableN_some_iff G A edges root _ v w).mp hd
      exact Or.inr ⟨w, Finset.mem_inter.mpr ⟨G.reachableN_subset_card _ _ hd', hw⟩⟩
  · rintro (h | ⟨w, hw⟩)
    · exact Or.inl (Finset.mem_map_of_mem Function.Embedding.some h)
    · obtain ⟨hd, hw⟩ := Finset.mem_inter.mp hw
      have hd' := (reachableN_some_iff G A edges root _ v w).mpr hd
      exact Or.inr ⟨some w, Finset.mem_inter.mpr
        ⟨A.reachableN_subset_card _ _ hd', Finset.mem_map_of_mem Function.Embedding.some hw⟩⟩

include edges root in
private theorem map_pathBlocked (W : Finset V) :
    ∀ path : List V, A.pathBlocked (W.map Function.Embedding.some) (path.map some) =
      G.pathBlocked W path
  | [] | [_] | [_, _] => rfl
  | a :: b :: c :: tail => by
    change (_ || A.pathBlocked (W.map Function.Embedding.some) ((b :: c :: tail).map some)) =
      (_ || G.pathBlocked W (b :: c :: tail))
    rw [map_pathBlocked W (b :: c :: tail)]
    congr 1
    have hc : A.isCollider (some a) (some b) (some c) = G.isCollider a b c := by
      simp only [isCollider, edges]
    by_cases he : G.isCollider a b c = true
    ·
      have he' : A.isCollider (some a) (some b) (some c) = true := hc.trans he
      have h := (A.collider_seg_false_iff (W.map Function.Embedding.some) _ _ _ he').trans
        ((indicator_open_iff G A edges root b W).trans (G.collider_seg_false_iff W _ _ _ he).symm)
      cases h₁ : A.segmentBlocked
        (W.map Function.Embedding.some) (some a) (some b) (some c) <;>
        cases h₂ : G.segmentBlocked W a b c <;> simp_all
    · simp only [segmentBlocked, hc, if_neg he]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      change Function.Embedding.some b ∈ W.map Function.Embedding.some ↔ b ∈ W
      exact Finset.mem_map' Function.Embedding.some

include edges in
private theorem map_isPath (path : List V) : A.IsPath (path.map some) ↔ G.IsPath path := by
  simp only [IsPath, List.isChain_map, Adj, edges]
  exact and_congr_right (fun _ => List.nodup_map_iff (fun _ _ => Option.some.inj))

omit [Fintype V] [DecidableEq V] in
private theorem list_map_some {path : List (Option V)} (h : none ∉ path) :
    ∃ p : List V, path = p.map some := by
  induction path with
  | nil => exact ⟨[], rfl⟩
  | cons a path ih =>
    obtain ⟨p, rfl⟩ := ih (fun hp => h (List.mem_cons_of_mem _ hp))
    cases a with
    | none => exact False.elim (h List.mem_cons_self)
    | some a => exact ⟨a :: p, rfl⟩

private theorem not_ancestor_of_delete (Z W : Finset V)
    (v) (hv : v ∈ Z.filter fun v => ¬ ∃ w ∈ W, v = w ∨ G.canReach v w = true) :
    ¬ G.hasReflDescIn v W := by
  intro h
  apply (Finset.mem_filter.mp hv).2
  rcases h with h | ⟨w, hw⟩
  · exact ⟨v, h, Or.inl rfl⟩
  · obtain ⟨hd, hw⟩ := Finset.mem_inter.mp hw
    exact ⟨w, hw, Or.inr (decide_eq_true hd)⟩

include edges root in
/-- The two Rule 3 graph tests agree. The indicator is a root whose children
are precisely the candidate actions, disjoint from the conditioning set. -/
theorem actionDeletion_dSep_iff_indicator (Z W : Finset V) (y : V)
    (trigger : ∀ v, A.hasEdge none (some v) = decide (v ∈ Z))
    (disjoint : Disjoint Z W) :
    (∀ z ∈ Z, (G.actionDeletionGraph ∅ Z W).dSep z y W) ↔
      A.dSep none (some y) (W.map Function.Embedding.some) := by
  have hempty : G.cutIncoming ∅ = G := by
    cases G with
    | mk g hg =>
      cases g
      simp [cutIncoming, filterEdges]
  unfold actionDeletionGraph
  rw [hempty]
  let R := Z.filter fun v => ¬ ∃ w ∈ W, v = w ∨ G.canReach v w = true
  let H := G.cutIncoming R
  have hR := not_ancestor_of_delete G Z W
  have hRZ : R ⊆ Z := Finset.filter_subset _ _
  have toG : ∀ a b, H.hasEdge a b = true → G.hasEdge a b = true := G.cutIncoming_edge_subset R
  constructor
  · intro h
    by_contra hn
    obtain ⟨path, hp, hh, hl, ha⟩ := (A.dConnected_iff_not_dSep _ _ _).mpr hn
    rcases path with _ | ⟨r, tail⟩
    · simp at hh
    have hr : r = none := Option.some.inj hh
    subst r
    obtain ⟨p, rfl⟩ := list_map_some (List.nodup_cons.mp hp.2).1
    rcases p with _ | ⟨z, p⟩
    · simp at hl
    have hz : z ∈ Z := by
      have hz := (List.isChain_cons_cons.mp hp.1).1
      simpa [Adj, trigger, root] using hz
    have hpath : G.IsPath (z :: p) :=
      (map_isPath G A edges _).mp
        ⟨(List.isChain_cons_cons.mp hp.1).2, hp.2.of_cons⟩
    have hlast : (z :: p).getLast? = some y := by
      change (none :: ((z :: p).map some)).getLast? = some (some y) at hl
      rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_map] at hl
      cases he : (z :: p).getLast? <;> simp_all
    rcases p with _ | ⟨b, tail⟩
    · have he : z = y := Option.some.inj hlast
      subst y
      exact Bool.noConfusion (h z hz [z] (H.isPath_singleton z) rfl rfl)
    have ⟨first, rest⟩ := Bool.or_eq_false_iff.mp ha
    have hactive : G.pathBlocked W (z :: b :: tail) = false :=
      (map_pathBlocked G A edges root W (z :: b :: tail)).symm.trans rest
    have prev : G.hasEdge b z = true → G.hasReflDescIn z W := by
      intro hb
      apply (indicator_open_iff G A edges root z W).mp
      exact (A.collider_seg_false_iff _ _ _ _ (by simp [isCollider, trigger, hz, edges, hb])).mp first
    rcases G.active_suffix R W hR tail z b hpath.1 hactive prev hpath.2 with
      hkept | ⟨path, start, hp, hh, hs, hl, ha'⟩
    · rw [← G.cutIncoming_pathBlocked_eq R W hR _ hkept.1] at hactive
      exact Bool.noConfusion (h z hz _ hkept rfl hlast |>.symm.trans hactive)
    · exact Bool.noConfusion (h start (hRZ hs) _ hp hh (hl.trans hlast) |>.symm.trans ha')
  · intro h z hz
    by_contra hn
    obtain ⟨path, hp, hh, hl, ha⟩ := (H.dConnected_iff_not_dSep z y W).mpr hn
    refine (A.dConnected_iff_not_dSep _ _ _).mp ?_ h
    rcases path with _ | ⟨a, p⟩
    · simp at hh
    have he : a = z := Option.some.inj hh
    subst a
    have hpath : G.IsPath (z :: p) := ⟨hp.1.imp (fun a b he => he.imp (toG a b) (toG b a)), hp.2⟩
    have mapped := (map_isPath G A edges _).mpr hpath
    refine ⟨none :: (z :: p).map some, ⟨?_, ?_⟩, rfl, ?_, ?_⟩
    · exact List.isChain_cons_cons.mpr ⟨Or.inl (by simp [trigger, hz]), mapped.1⟩
    · exact List.nodup_cons.mpr ⟨by simp, mapped.2⟩
    · rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_map, hl]
      rfl
    · rcases p with _ | ⟨b, tail⟩
      · rfl
      have hlater : A.pathBlocked (W.map Function.Embedding.some) ((z :: b :: tail).map some) = false :=
        (map_pathBlocked G A edges root W _).trans
          ((G.cutIncoming_pathBlocked_eq R W hR _ hp.1).symm.trans ha)
      apply Bool.or_eq_false_iff.mpr
      refine ⟨?_, hlater⟩
      by_cases incoming : G.hasEdge b z = true
      · have hzR : z ∉ R := by
          rcases List.isChain_cons_cons.mp hp.1 with ⟨hzb, _⟩
          rcases hzb with hzb | hbz
          · exact False.elim (Bool.noConfusion ((G.no_2cycle (toG _ _ hzb)).symm.trans incoming))
          · exact of_decide_eq_true (Bool.and_eq_true_iff.mp hbz).2
        have hanc : G.hasReflDescIn z W := by
          have hExists : ∃ w ∈ W, z = w ∨ G.canReach z w = true := by
            by_contra hn
            exact hzR (Finset.mem_filter.mpr ⟨hz, hn⟩)
          obtain ⟨w, hw, rfl | hd⟩ := hExists
          · exact Or.inl hw
          · exact Or.inr ⟨w, Finset.mem_inter.mpr ⟨of_decide_eq_true hd, hw⟩⟩
        exact (A.collider_seg_false_iff _ _ _ _ (by simp [isCollider, trigger, hz, edges, incoming])).mpr
          ((indicator_open_iff G A edges root z W).mpr hanc)
      · apply (A.noncollider_seg_false_iff _ _ _ _ (by simp [isCollider, trigger, hz, edges, incoming])).mpr
        exact fun hmem => (Finset.disjoint_left.mp disjoint hz) ((Finset.mem_map' Function.Embedding.some).mp hmem)

end Indicator
end CausalLib.DAG

namespace CausalLib.StructuralEquations

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
variable {State : V → Type*} (S : StructuralEquations V State Ω)

omit [Fintype Ω] in
/-- Equivalence of the two graphical criteria for the actual intervention worlds. -/
theorem rule3_graph_iff (I J : Intervention State) (Y W : Finset V)
    (hJW : Disjoint J.domain W) :
    (S.graph.actionDeletionGraph I.domain J.domain W).dSepSet Y J.domain W ↔
      ∀ y ∈ Y, (S.regimeGraph I J).dSep (some y) none (W.map Function.Embedding.some) := by
  let G := S.graph.cutIncoming I.domain
  let A := S.regimeGraph I J
  have hempty : G.cutIncoming ∅ = G := by
    cases G with
    | mk g hg =>
      cases g
      simp [DAG.cutIncoming, DAG.filterEdges]
  have hGraph : G.actionDeletionGraph ∅ J.domain W =
      S.graph.actionDeletionGraph I.domain J.domain W := by
    unfold DAG.actionDeletionGraph
    rw [hempty]
  have point (y : V) := DAG.actionDeletion_dSep_iff_indicator G A
    (fun _ _ => rfl) (fun v => by cases v <;> rfl)
    J.domain W y (fun _ => rfl) hJW
  simp only [hGraph] at point
  constructor
  · intro h y hy
    exact A.dSep_symm _ _ _ ((point y).mp (fun z hz =>
      (S.graph.actionDeletionGraph I.domain J.domain W).dSep_symm _ _ _ (h y hy z hz)))
  · intro h y hy z hz
    exact (S.graph.actionDeletionGraph I.domain J.domain W).dSep_symm _ _ _
      ((point y).mpr (A.dSep_symm _ _ _ (h y hy)) z hz)

noncomputable section

/-- Pearl's Rule 3 using the incoming-edge deletion criterion on the original DAG. -/
theorem do_rule3_actionDeletion (p : FiniteDistribution Ω) (hm : S.RegimeMarkov p)
    (I J : Intervention State) {Y W : Finset V}
    (y : CovariateValues State Y) (w : CovariateValues State W)
    (hJW : Disjoint J.domain W)
    (hs : (S.graph.actionDeletionGraph I.domain J.domain W).dSepSet Y J.domain W)
    (supportBefore : p.prob (fun ω => covariates (S.solve I ω) W = w) ≠ 0)
    (supportAfter : p.prob (fun ω => covariates (S.solve (I.override J) ω) W = w) ≠ 0) :
    S.query p (I.override J) y w = S.query p I y w :=
  S.do_rule3 p hm I J y w ((S.rule3_graph_iff I J Y W hJW).mp hs) supportBefore supportAfter

end
end CausalLib.StructuralEquations
