import CausalLib.Identification
import CausalLib.IndependentNoise

/-! Tian–Pearl identification on a full DAG, using the general-network
algorithm of Huang and Valtorta (UAI 2006, Section 4). -/

namespace CausalLib

/-- An estimand in the observed joint distribution. Summation binds the
listed coordinates; the other coordinates come from the evaluation assignment. -/
inductive IDExpr (V : Type*) where
  | joint
  | one
  | marginalize (vertices : Finset V) (body : IDExpr V)
  | multiply (left right : IDExpr V)
  | divide (numerator denominator : IDExpr V)

/-- Evaluate an estimand against a joint mass table. With rational weights
this computes exactly. A zero denominator reports lack of support. -/
def IDExpr.evalWeights {V K : Type*} [DecidableEq V] [AddCommMonoid K]
    [One K] [Mul K] [Div K] [DecidableEq K]
    {State : V → Type*} [∀ v, Fintype (State v)]
    (weight : (∀ v, State v) → K) :
    IDExpr V → (∀ v, State v) → Option K
  | .joint, assignment => some (weight assignment)
  | .one, _ => some 1
  | .marginalize vertices body, assignment =>
      let values := fun z : CovariateValues State vertices =>
        body.evalWeights weight (fun v => if h : v ∈ vertices then z ⟨v, h⟩ else assignment v)
      if ∀ z, (values z).isSome then
        some (∑ z, (values z).getD 0) else none
  | .multiply left right, assignment => do
      return (← left.evalWeights weight assignment) * (← right.evalWeights weight assignment)
  | .divide numerator denominator, assignment => do
      let d ← denominator.evalWeights weight assignment
      if d = 0 then none else return (← numerator.evalWeights weight assignment) / d

/-- Evaluate an estimand in CausalLib's real-valued finite distribution. -/
noncomputable def IDExpr.eval {V : Type*} [Fintype V] [DecidableEq V]
    {State : V → Type*} [∀ v, Fintype (State v)]
    (expression : IDExpr V) (p : FiniteDistribution (∀ v, State v))
    (assignment : ∀ v, State v) : Option ℝ := by
  classical
  exact expression.evalWeights p.weight assignment

inductive IDError (V : Type*) where
  | invalidQuery
  | invalidOrder
  | nonIdentifiable (target component : Finset V)
  | inconsistentComponents

namespace DAG

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- Keep the selected observed vertices and their hidden parents, including
parents connected through a chain of hidden vertices. Other vertices are isolated. -/
private def observedSubgraph (D : DAG (V ⊕ L)) (vertices : Finset V) : DAG (V ⊕ L) :=
  D.filterEdges (fun a b => decide (a ∈ D.responseNoiseSupport vertices) &&
    decide (b ∈ D.responseNoiseSupport vertices))

/-- Observed ancestors inside the specified full-DAG subgraph, including the outcomes. -/
def observedAncestors (D : DAG (V ⊕ L)) (vertices outcomes : Finset V) : Finset V :=
  let G := D.cutIncoming ((Finset.univ \ vertices).map Function.Embedding.inl)
  vertices.filter (fun v => ∃ y ∈ outcomes, v = y ∨ G.canReach (.inl v) (.inl y) = true)

/-- Every observed ancestor reachable from within the current kernel remains
in the ancestor set used by the ID recursion. -/
theorem observedAncestors_closed (D : DAG (V ⊕ L)) (vertices outcomes : Finset V) :
    ∀ j ∈ vertices \ D.observedAncestors vertices outcomes,
      ∀ v ∈ D.observedAncestors vertices outcomes, Sum.inl v ∉
        (D.cutIncoming ((Finset.univ \ vertices).map Function.Embedding.inl)).descendants
          (Sum.inl j) := by
  intro j hj v hv hd
  obtain ⟨hj, hn⟩ := Finset.mem_sdiff.mp hj
  obtain ⟨_, y, hy, he⟩ := Finset.mem_filter.mp hv
  apply hn
  apply Finset.mem_filter.mpr
  refine ⟨hj, y, hy, Or.inr ?_⟩
  rcases he with rfl | he
  · exact decide_eq_true hd
  · exact decide_eq_true (DAG.descendants_trans _ hd (of_decide_eq_true he))

/-- Walk along hidden–hidden and hidden–observed edges to obtain the
observed part of a c-component. Observed–observed edges play no role. -/
private def componentGraph (D : DAG (V ⊕ L)) (vertices : Finset V) : DirectedGraph (V ⊕ L) :=
  let G := D.observedSubgraph vertices
  { adj := fun a b => match a, b with
        | .inl _, .inl _ => false
        | .inl v, .inr l => G.hasEdge (.inr l) (.inl v)
        | .inr l, .inl v => G.hasEdge (.inr l) (.inl v)
        | .inr _, .inr _ => G.hasEdge a b || G.hasEdge b a
    no_self_loop := by
        intro a
        cases a with
        | inl v => rfl
        | inr l => change (G.adj (.inr l) (.inr l) || G.adj (.inr l) (.inr l)) = false
                   simp [G.no_self_loop] }

/-- Observed vertices in the c-component of an observed vertex. -/
def componentOf (D : DAG (V ⊕ L)) (vertices : Finset V) (v : V) : Finset V :=
  vertices.filter (fun w => v = w ∨ (D.componentGraph vertices).canReach (.inl v) (.inl w) = true)

/-- Distinct observed c-components in the order of their first member. -/
def components (D : DAG (V ⊕ L)) (order : List V) (vertices : Finset V) :
    List (Finset V) :=
  ((order.filter (· ∈ vertices)).map (D.componentOf vertices)).reverse.dedup.reverse

private theorem mem_components (D : DAG (V ⊕ L)) (order : List V) (S C : Finset V) :
    C ∈ D.components order S ↔ ∃ v ∈ order, v ∈ S ∧ D.componentOf S v = C := by
  simp [components, List.mem_filter, and_assoc]

private theorem component_subset (D : DAG (V ⊕ L)) {order : List V} {S C : Finset V}
    (hc : C ∈ D.components order S) : C ⊆ S := by
  obtain ⟨v, _, _, rfl⟩ := (D.mem_components order S C).mp hc
  exact Finset.filter_subset _ _

private def ComponentConnected (D : DAG (V ⊕ L)) (S : Finset V) (a b : V ⊕ L) : Prop :=
  a = b ∨ b ∈ (D.componentGraph S).reachable a

private theorem componentGraph_symm (D : DAG (V ⊕ L)) (S : Finset V) (a b : V ⊕ L) :
    (D.componentGraph S).hasEdge a b = (D.componentGraph S).hasEdge b a := by
  cases a <;> cases b <;> first | rfl | exact Bool.or_comm _ _

private theorem reachable_of_edge {W : Type*} [Fintype W] [DecidableEq W]
    (G : DirectedGraph W) {a b : W} (h : G.hasEdge a b = true) : b ∈ G.reachable a := by
  apply G.reachableN_subset_card a 1
  rw [G.reachableN_one]
  exact (G.mem_outNeighbors_iff a b).mpr h

private theorem reachable_trans' {W : Type*} [Fintype W] [DecidableEq W]
    (G : DirectedGraph W) {a b c : W} (h₁ : b ∈ G.reachable a) (h₂ : c ∈ G.reachable b) :
    c ∈ G.reachable a :=
  G.reachableN_subset_card a _ (G.reachableN_trans _ _ a b c h₁ h₂)

private theorem connected_symm (D : DAG (V ⊕ L)) (S : Finset V) {a b : V ⊕ L}
    (h : D.ComponentConnected S a b) : D.ComponentConnected S b a := by
  rcases h with he | hr
  · exact Or.inl he.symm
  right
  let G := D.componentGraph S
  have reverse : ∀ n a b, b ∈ G.reachableN n a → a ∈ G.reachable b := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro a b h
      have flip {x y} (h : y ∈ G.outNeighbors x) : x ∈ G.reachable y :=
        reachable_of_edge G ((D.componentGraph_symm S x y) ▸ ((G.mem_outNeighbors_iff x y).mp h))
      rcases (G.mem_reachableN_succ_iff n a b).mp h with h | ⟨c, hc, hb⟩
      · exact flip h
      · exact reachable_trans' G (ih c b hb) (flip hc)
  exact reverse _ _ _ hr

private theorem connected_trans (D : DAG (V ⊕ L)) (S : Finset V) {a b c : V ⊕ L}
    (h₁ : D.ComponentConnected S a b) (h₂ : D.ComponentConnected S b c) :
    D.ComponentConnected S a c := by
  rcases h₁ with rfl | h₁
  · exact h₂
  rcases h₂ with rfl | h₂
  · exact Or.inr h₁
  exact Or.inr (reachable_trans' _ h₁ h₂)

private theorem mem_componentOf (D : DAG (V ⊕ L)) {S : Finset V} {v w : V} :
    w ∈ D.componentOf S v ↔ w ∈ S ∧ D.ComponentConnected S (.inl v) (.inl w) := by
  simp [componentOf, ComponentConnected, DirectedGraph.canReach]

private theorem componentOf_eq (D : DAG (V ⊕ L)) {S : Finset V} {v w : V}
    (h : D.ComponentConnected S (.inl v) (.inl w)) :
    D.componentOf S v = D.componentOf S w := by
  ext y
  simp only [mem_componentOf]
  exact and_congr_right fun _ => ⟨D.connected_trans S (D.connected_symm S h),
    D.connected_trans S h⟩

private theorem responseGraph_reachableN_inl_empty (D : DAG (V ⊕ L)) (v : V) :
    ∀ n, D.responseGraph.reachableN n (.inl v) = ∅
  | 0 => rfl
  | _ + 1 => by
    ext b
    simp [DAG.mem_reachableN_succ, DAG.mem_outNeighbors]

private theorem hidden_response_connected (D : DAG (V ⊕ L)) (S : Finset V) {v : V} (hv : v ∈ S) :
    ∀ n l, Sum.inl v ∈ D.responseGraph.reachableN n (.inr l) →
      D.ComponentConnected S (.inr l) (.inl v) := by
  have lift {l : L} {b : V ⊕ L}
      (ha : Sum.inr l ∈ D.responseNoiseSupport S)
      (hb : b ∈ D.responseNoiseSupport S) (h : D.hasEdge (.inr l) b = true) :
      D.ComponentConnected S (.inr l) b := by
    right
    apply reachable_of_edge
    cases b with
    | inl w =>
      change (D.hasEdge (.inr l) (.inl w) && (decide (Sum.inr l ∈ D.responseNoiseSupport S) &&
        decide (Sum.inl w ∈ D.responseNoiseSupport S))) = true
      simp [h, ha, hb]
    | inr k =>
      change ((D.hasEdge (.inr l) (.inr k) && (decide (Sum.inr l ∈ D.responseNoiseSupport S) &&
        decide (Sum.inr k ∈ D.responseNoiseSupport S))) || _) = true
      exact Bool.or_eq_true_iff.mpr (Or.inl (by simp [h, ha, hb]))
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro l h
    have ha : Sum.inr l ∈ D.responseNoiseSupport S :=
      (D.inr_mem_responseNoiseSupport S l).mpr ⟨v, hv,
        D.responseGraph.reachableN_subset_card _ _ h⟩
    rcases (D.responseGraph.mem_reachableN_succ n (.inr l) (.inl v)).mp h with h | ⟨b, hb, hvb⟩
    · exact lift ha ((D.inl_mem_responseNoiseSupport S v).mpr hv)
        (by simpa using (D.responseGraph.mem_outNeighbors _ _).mp h)
    · cases b with
      | inl w => simp [responseGraph_reachableN_inl_empty] at hvb
      | inr k =>
        have hk : Sum.inr k ∈ D.responseNoiseSupport S :=
          (D.inr_mem_responseNoiseSupport S k).mpr ⟨v, hv,
            D.responseGraph.reachableN_subset_card _ _ hvb⟩
        exact D.connected_trans S
          (lift ha hk (by simpa using (D.responseGraph.mem_outNeighbors _ _).mp hb)) (ih k hvb)

private theorem component_noise_disjoint (D : DAG (V ⊕ L)) {order : List V} {S C K : Finset V}
    (hc : C ∈ D.components order S) (hk : K ∈ D.components order S) (hne : C ≠ K) :
    Disjoint (D.responseNoiseSupport C) (D.responseNoiseSupport K) := by
  obtain ⟨v, _, _, rfl⟩ := (D.mem_components order S C).mp hc
  obtain ⟨w, _, _, rfl⟩ := (D.mem_components order S K).mp hk
  have belongs (v : V) (b : V ⊕ L) (h : b ∈ D.responseNoiseSupport (D.componentOf S v)) :
      D.ComponentConnected S (.inl v) b := by
    cases b with
    | inl y => exact (D.mem_componentOf.mp ((D.inl_mem_responseNoiseSupport _ y).mp h)).2
    | inr l =>
      obtain ⟨y, hy, hp⟩ := (D.inr_mem_responseNoiseSupport _ l).mp h
      obtain ⟨hyS, hvy⟩ := D.mem_componentOf.mp hy
      exact D.connected_trans S hvy (D.connected_symm S (D.hidden_response_connected S hyS _ l hp))
  apply Finset.disjoint_left.mpr
  intro b hb hb'
  exact hne (D.componentOf_eq (D.connected_trans S (belongs v b hb)
    (D.connected_symm S (belongs w b hb'))))

private theorem component_covers (D : DAG (V ⊕ L)) {order : List V}
    (full : order.toFinset = Finset.univ) {S : Finset V} {v : V} (hv : v ∈ S) :
    ∃ C ∈ D.components order S, v ∈ C := by
  have ho : v ∈ order.toFinset := full ▸ Finset.mem_univ v
  exact ⟨_, (D.mem_components order S _).mpr ⟨v, List.mem_toFinset.mp ho, hv, rfl⟩,
    D.mem_componentOf.mpr ⟨hv, Or.inl rfl⟩⟩

private theorem component_complement_disjoint (D : DAG (V ⊕ L)) {order : List V}
    (full : order.toFinset = Finset.univ) {S C : Finset V} (hc : C ∈ D.components order S) :
    Disjoint (D.responseNoiseSupport C) (D.responseNoiseSupport (S \ C)) := by
  apply Finset.disjoint_left.mpr
  intro w hC hrest
  have other {v : V} (hv : v ∈ S \ C) (h : w ∈ D.responseNoiseSupport {v}) : False := by
    obtain ⟨K, hk, hvK⟩ := D.component_covers full (Finset.mem_sdiff.mp hv).1
    have hne : C ≠ K := fun eq => (Finset.mem_sdiff.mp hv).2 (eq ▸ hvK)
    exact Finset.disjoint_left.mp (D.component_noise_disjoint hc hk hne) hC
      (D.responseNoiseSupport_mono (Finset.singleton_subset_iff.mpr hvK) h)
  cases w with
  | inl v =>
    exact other ((D.inl_mem_responseNoiseSupport _ v).mp hrest) (by simp)
  | inr l =>
    obtain ⟨v, hv, hpath⟩ := (D.inr_mem_responseNoiseSupport _ l).mp hrest
    exact other hv ((D.inr_mem_responseNoiseSupport _ l).mpr ⟨v, by simp, hpath⟩)

private theorem component_edge_support (D : DAG (V ⊕ L)) (S : Finset V) {a b : V ⊕ L}
    (e : (D.componentGraph S).hasEdge a b = true) : b ∈ D.responseNoiseSupport S := by
  cases a <;> cases b <;>
    simp_all [componentGraph, observedSubgraph, filterEdges, hasEdge, DirectedGraph.hasEdge,
      Bool.or_eq_true, Bool.and_eq_true] <;> tauto

private theorem component_edge_transfer (D : DAG (V ⊕ L)) (S T : Finset V) {a b : V ⊕ L}
    (ha : a ∈ D.responseNoiseSupport T) (hb : b ∈ D.responseNoiseSupport T)
    (e : (D.componentGraph S).hasEdge a b = true) : (D.componentGraph T).hasEdge a b = true := by
  cases a <;> cases b <;>
    simp_all [componentGraph, observedSubgraph, filterEdges, hasEdge, DirectedGraph.hasEdge,
      Bool.or_eq_true, Bool.and_eq_true] <;> tauto

/-- An observed component remains connected in every kernel containing it. -/
private theorem component_contained (D : DAG (V ⊕ L)) {order : List V} {S T C : Finset V}
    (hc : C ∈ D.components order S) (incl : C ⊆ T) :
    ∃ K ∈ D.components order T, C ⊆ K := by
  obtain ⟨v, ho, hv, rfl⟩ := (D.mem_components ..).mp hc
  have hvT := incl (D.mem_componentOf.mpr ⟨hv, Or.inl rfl⟩)
  refine ⟨D.componentOf T v, (D.mem_components ..).mpr ⟨v, ho, hvT, rfl⟩, ?_⟩
  let G := D.componentGraph S
  let H := D.componentGraph T
  have supported (w : V ⊕ L) (hs : w ∈ D.responseNoiseSupport S)
      (hw : D.ComponentConnected S (.inl v) w) : w ∈ D.responseNoiseSupport T := by
    cases w with
    | inl y =>
      exact (D.inl_mem_responseNoiseSupport T y).mpr
        (incl (D.mem_componentOf.mpr ⟨(D.inl_mem_responseNoiseSupport S y).mp hs, hw⟩))
    | inr l =>
      obtain ⟨y, hy, desc⟩ := (D.inr_mem_responseNoiseSupport S l).mp hs
      have hcy := D.connected_trans S hw (D.hidden_response_connected S hy _ l desc)
      exact (D.inr_mem_responseNoiseSupport T l).mpr
        ⟨y, incl (D.mem_componentOf.mpr ⟨hy, hcy⟩), desc⟩
  have lift (n : Nat) (a b : V ⊕ L) (ha : D.ComponentConnected S (.inl v) a)
      (sa : a ∈ D.responseNoiseSupport T) (path : b ∈ G.reachableN n a) :
      b ∈ H.reachableN n a := by
    induction n generalizing a b with
    | zero => exact path
    | succ n ih =>
      have step {c : V ⊕ L} (hc : c ∈ G.outNeighbors a) :
          c ∈ H.outNeighbors a ∧ D.ComponentConnected S (.inl v) c ∧ c ∈ D.responseNoiseSupport T := by
        have e := (G.mem_outNeighbors_iff _ _).mp hc
        have conn := D.connected_trans S ha (Or.inr (reachable_of_edge G e))
        have sc := supported c (D.component_edge_support S e) conn
        exact ⟨(H.mem_outNeighbors_iff _ _).mpr (D.component_edge_transfer S T sa sc e), conn, sc⟩
      apply (H.mem_reachableN_succ_iff ..).mpr
      rcases (G.mem_reachableN_succ_iff ..).mp path with edge | ⟨c, ec, rem⟩
      · exact Or.inl (step edge).1
      · obtain ⟨hc, hvc, sc⟩ := step ec
        exact Or.inr ⟨c, hc, ih c b hvc sc rem⟩
  intro w hw
  refine D.mem_componentOf.mpr ⟨incl hw, ?_⟩
  rcases (D.mem_componentOf.mp hw).2 with he | path
  · exact Or.inl he
  · exact Or.inr (lift _ _ _ (Or.inl rfl) ((D.inl_mem_responseNoiseSupport T v).mpr hvT) path)

private def sumOut (vertices : Finset V) (body : IDExpr V) : IDExpr V :=
  if vertices = ∅ then body else .marginalize vertices body

private def extractFrom (vertices component : Finset V) (q : IDExpr V) :
    List V → Finset V → IDExpr V → IDExpr V
  | [], _, acc => acc
  | v :: rest, previous, acc =>
    let next := insert v previous
    let factor := .divide (sumOut (vertices \ next) q) (sumOut (vertices \ previous) q)
    extractFrom vertices component q rest next
      (if v ∈ component then IDExpr.multiply acc factor else acc)

/-- Extract a component kernel by multiplying successive topological prefix ratios. -/
private def extract (order : List V) (vertices component : Finset V) (q : IDExpr V) :
    IDExpr V :=
  extractFrom vertices component q (order.filter (· ∈ vertices)) ∅ .one

private def identifyComponent (D : DAG (V ⊕ L)) (order : List V) (target : Finset V) :
    Nat → Finset V → IDExpr V → Except (IDError V) (IDExpr V)
  | 0, _, _ => .error .inconsistentComponents
  | fuel + 1, vertices, q =>
    let ancestors := D.observedAncestors vertices target
    let marginal := sumOut (vertices \ ancestors) q
    if ancestors = target then .ok marginal
    else if ancestors = vertices then .error (.nonIdentifiable target vertices)
    else match (D.components order ancestors).find? (fun c => decide (target ⊆ c)) with
      | none => .error .inconsistentComponents
      | some component =>
        D.identifyComponent order target fuel component (extract order ancestors component marginal)

/-- Compute an observed estimand for the joint outcomes under a joint intervention.
Pass a topological ordering of the observed vertices, including precedence
through hidden vertices. A failed component reports the two sets at the
algorithm's nonidentification branch. -/
def identify (D : DAG (V ⊕ L)) (order : List V) (treatments outcomes : Finset V) :
    Except (IDError V) (IDExpr V) :=
  if ¬ Disjoint treatments outcomes then .error .invalidQuery
  else if ¬ (order.Nodup ∧ order.toFinset = Finset.univ ∧
      order.Pairwise (fun a b => D.canReach (.inl b) (.inl a) = false)) then .error .invalidOrder
  else if outcomes = ∅ then .ok .one
  else if treatments = ∅ then .ok (sumOut (Finset.univ \ outcomes) .joint)
  else
    let ancestors := D.observedAncestors (Finset.univ \ treatments) outcomes
    let fullComponents := D.components order Finset.univ
    let kernels := (D.components order ancestors).mapM fun target =>
      match fullComponents.find? (fun c => decide (target ⊆ c)) with
      | none => Except.error (IDError.inconsistentComponents : IDError V)
      | some component =>
        D.identifyComponent order target (component.card + 1) component
          (extract order Finset.univ component .joint)
    match kernels with
    | .error err => .error err
    | .ok es => .ok (sumOut (ancestors \ outcomes) (es.foldl IDExpr.multiply .one))

/-- A failed recursive identification reaches a strictly larger connected set
in which every vertex is an observed ancestor of the target. -/
def IDObstruction (D : DAG (V ⊕ L)) (order : List V) (target larger : Finset V) : Prop :=
  target ⊂ larger ∧ D.observedAncestors larger target = larger ∧
    (∃ S, target ∈ D.components order S) ∧ (∃ S, larger ∈ D.components order S)

private theorem identifyComponent_failure (D : DAG (V ⊕ L)) (order : List V) {S target : Finset V}
    (targetComponent : target ∈ D.components order S) (fuel : Nat) (B : Finset V)
    (room : B.card < fuel) (incl : target ⊆ B) (current : ∃ T, B ∈ D.components order T)
    (q : IDExpr V) (err : IDError V)
    (failed : D.identifyComponent order target fuel B q = .error err) :
    ∃ C, err = .nonIdentifiable target C ∧ D.IDObstruction order target C := by
  induction fuel generalizing B q with
  | zero => omega
  | succ fuel ih =>
    let A := D.observedAncestors B target
    have sub : A ⊆ B := Finset.filter_subset _ _
    have keep : target ⊆ A := fun _ hv => Finset.mem_filter.mpr ⟨incl hv, _, hv, Or.inl rfl⟩
    simp only [identifyComponent] at failed
    split at failed
    · contradiction
    next different =>
      split at failed
      next same =>
        cases failed
        exact ⟨B, rfl, Finset.ssubset_iff_subset_ne.mpr ⟨incl, fun eq => different (same.trans eq.symm)⟩,
          same, ⟨S, targetComponent⟩, current⟩
      next smaller =>
        obtain ⟨K, hK, subK⟩ := D.component_contained targetComponent keep
        split at failed
        next none =>
          have bad := List.find?_eq_none.mp none K hK
          simp [subK] at bad
        next C found =>
          have hC := List.mem_of_find?_eq_some found
          have le := Finset.card_le_card (D.component_subset hC)
          have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, smaller⟩)
          have contains := List.find?_some found
          exact ih C (by change C.card ≤ A.card at le; omega)
            (of_decide_eq_true contains)
            ⟨_, hC⟩ _ failed

/-- On a disjoint query and valid topological order the only possible error
is a nonidentification obstruction. In particular the fuel bound suffices and
every component lookup in the recursion succeeds. -/
theorem identify_failure_obstruction (D : DAG (V ⊕ L)) (order : List V) (X Y : Finset V)
    (hxy : Disjoint X Y) (nodup : order.Nodup) (full : order.toFinset = Finset.univ)
    (sorted : order.Pairwise (fun a b => D.canReach (.inl b) (.inl a) = false))
    {err : IDError V} (failed : D.identify order X Y = .error err) :
    ∃ target C, target ∈ D.components order (D.observedAncestors (Finset.univ \ X) Y) ∧
      err = .nonIdentifiable target C ∧ D.IDObstruction order target C := by
  have valid := And.intro nodup (And.intro full sorted)
  simp only [identify, if_neg (not_not.mpr hxy), if_neg (not_not.mpr valid)] at failed
  split at failed
  · contradiction
  split at failed
  · contradiction
  let A := D.observedAncestors (Finset.univ \ X) Y
  let run : Finset V → Except (IDError V) (IDExpr V) := fun T =>
    match (D.components order Finset.univ).find? (fun c => decide (T ⊆ c)) with
    | none => .error .inconsistentComponents
    | some c => D.identifyComponent order T (c.card + 1) c (extract order Finset.univ c .joint)
  have source (cs : List (Finset V)) (bad : cs.mapM run = .error err) : ∃ T ∈ cs, run T = .error err := by
    induction cs with
    | nil => contradiction
    | cons c cs ih =>
      rw [List.mapM_cons] at bad
      cases he : run c with
      | error e =>
        rw [he] at bad
        cases bad
        exact ⟨_, List.mem_cons_self .., he⟩
      | ok e =>
        rw [he] at bad
        cases hr : cs.mapM run with
        | ok es => rw [hr] at bad; contradiction
        | error er =>
          rw [hr] at bad
          cases bad
          obtain ⟨T, ht, he⟩ := ih hr
          exact ⟨T, List.mem_cons_of_mem _ ht, he⟩
  change (match (D.components order A).mapM run with
    | .error e => Except.error e
    | .ok es => Except.ok (sumOut (A \ Y) (es.foldl IDExpr.multiply .one))) = Except.error err at failed
  split at failed
  next e he =>
    cases failed
    obtain ⟨T, ht, bad⟩ := source _ he
    obtain ⟨K, hk, sub⟩ := D.component_contained ht (Finset.subset_univ T)
    dsimp only [run] at bad
    split at bad
    next none => have no := List.find?_eq_none.mp none K hk; simp [sub] at no
    next C found =>
      have contains := List.find?_some found
      obtain ⟨B, hb⟩ := D.identifyComponent_failure order ht _ C (by omega)
        (of_decide_eq_true contains)
        ⟨_, List.mem_of_find?_eq_some found⟩ _ _ bad
      exact ⟨T, B, ht, hb⟩
  · contradiction

private theorem observedAncestors_mono (D : DAG (V ⊕ L)) {C B : Finset V} (incl : C ⊆ B)
    (Y : Finset V) : D.observedAncestors C Y ⊆ D.observedAncestors B Y := by
  intro c hc
  obtain ⟨hc, y, hy, reach⟩ := Finset.mem_filter.mp hc
  apply Finset.mem_filter.mpr
  refine ⟨incl hc, y, hy, reach.imp_right ?_⟩
  intro path
  let cut (Z : Finset V) := D.cutIncoming ((Finset.univ \ Z).map Function.Embedding.inl)
  have edge (a b) (e : (cut C).hasEdge a b = true) : (cut B).hasEdge a b = true := by
    have ⟨orig, keep⟩ := Bool.and_eq_true_iff.mp e
    apply Bool.and_eq_true_iff.mpr
    refine ⟨orig, decide_eq_true fun h => (of_decide_eq_true keep) ?_⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hzC => (Finset.mem_sdiff.mp hz).2 (incl hzC)⟩)
  exact decide_eq_true (DirectedGraph.reachableN_subset_of_edges (H := (cut C).toDirectedGraph)
    (G := (cut B).toDirectedGraph) edge _ _ (of_decide_eq_true path))

private theorem components_eq_of_shared (D : DAG (V ⊕ L)) {order : List V} {S C K : Finset V}
    (hc : C ∈ D.components order S) (hk : K ∈ D.components order S) {v : V}
    (vc : v ∈ C) (vk : v ∈ K) : C = K := by
  by_contra h
  exact Finset.disjoint_left.mp (D.component_noise_disjoint hc hk h)
    ((D.inl_mem_responseNoiseSupport C v).mpr vc) ((D.inl_mem_responseNoiseSupport K v).mpr vk)

private theorem containing_component_includes_obstruction {D : DAG (V ⊕ L)} {order : List V}
    {T C B K : Finset V} (ob : D.IDObstruction order T C) (sub : C ⊆ B)
    (hk : K ∈ D.components order B) (tk : T ⊆ K) : C ⊆ K := by
  have tc := (Finset.ssubset_iff_subset_ne.mp ob.1).1
  obtain ⟨_, _, ⟨S, ht⟩, ⟨U, hc⟩⟩ := ob
  obtain ⟨J, hj, cj⟩ := D.component_contained hc sub
  obtain ⟨v, _, hv, eq⟩ := (D.mem_components ..).mp ht
  have vt : v ∈ T := eq ▸ D.mem_componentOf.mpr ⟨hv, Or.inl rfl⟩
  exact D.components_eq_of_shared hj hk (cj (tc vt)) (tk vt) ▸ cj

private theorem obstruction_prevents_component_success {D : DAG (V ⊕ L)} {order : List V}
    {T C : Finset V} (ob : D.IDObstruction order T C) (fuel : Nat) (B : Finset V)
    (sub : C ⊆ B) (q e : IDExpr V) : D.identifyComponent order T fuel B q ≠ .ok e := by
  induction fuel generalizing B q with
  | zero => simp [identifyComponent]
  | succ fuel ih =>
    let A := D.observedAncestors B T
    have ca : C ⊆ A := by
      have h := D.observedAncestors_mono sub T
      rwa [ob.2.1] at h
    have different : A ≠ T := fun eq => (Finset.ssubset_iff_subset_ne.mp ob.1).2
      (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp ob.1).1 (eq ▸ ca))
    intro result
    simp only [identifyComponent, show D.observedAncestors B T ≠ T from different, if_false] at result
    split at result
    · contradiction
    split at result
    · contradiction
    next K found =>
      have incl := List.find?_some found
      exact ih K (containing_component_includes_obstruction ob ca (List.mem_of_find?_eq_some found)
        (of_decide_eq_true incl)) _ result

/-- The larger set in a failed ID call contains a treatment from the original
query, even when the failure occurs several recursive calls below it. -/
theorem IDObstruction.intersects_treatments {D : DAG (V ⊕ L)} {order : List V}
    {X Y T C : Finset V} (obstruction : D.IDObstruction order T C)
    (target : T ∈ D.components order (D.observedAncestors (Finset.univ \ X) Y)) :
    ¬ Disjoint C X := by
  intro disj
  let B := Finset.univ \ X
  let A := D.observedAncestors B Y
  obtain ⟨proper, anc, _, S, hC⟩ := obstruction
  have inB : C ⊆ B := fun c hc => Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, fun hx => Finset.disjoint_left.mp disj hc hx⟩
  have inA : C ⊆ A := by
    intro c hc
    have hc' : c ∈ D.observedAncestors C T := by rw [anc]; exact hc
    obtain ⟨_, t, ht, reach⟩ := Finset.mem_filter.mp (D.observedAncestors_mono inB T hc')
    have htA := D.component_subset target ht
    rcases reach with rfl | reach
    · exact htA
    obtain ⟨_, y, hy, path⟩ := Finset.mem_filter.mp htA
    apply Finset.mem_filter.mpr
    refine ⟨inB hc, y, hy, Or.inr ?_⟩
    rcases path with rfl | p
    · exact reach
    · exact decide_eq_true ((D.cutIncoming _).descendants_trans (of_decide_eq_true reach) (of_decide_eq_true p))
  obtain ⟨K, hk, sub⟩ := D.component_contained hC inA
  have ne : T ≠ K := fun eq => (Finset.ssubset_iff_subset_ne.mp proper).2
    (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp proper).1 (eq ▸ sub))
  obtain ⟨v, _, hv, he⟩ := (D.mem_components ..).mp target
  have hvT : v ∈ T := he ▸ D.mem_componentOf.mpr ⟨hv, Or.inl rfl⟩
  have hvK := sub ((Finset.ssubset_iff_subset_ne.mp proper).1 hvT)
  exact Finset.disjoint_left.mp (D.component_noise_disjoint target hk ne)
    ((D.inl_mem_responseNoiseSupport T v).mpr hvT) ((D.inl_mem_responseNoiseSupport K v).mpr hvK)

/-- Exact graphical criterion for success on a valid query. It refers only to
the components and ancestor sets of the full DAG. -/
theorem identify_succeeds_iff_no_obstruction (D : DAG (V ⊕ L)) (order : List V) (X Y : Finset V)
    (hxy : Disjoint X Y) (nodup : order.Nodup) (full : order.toFinset = Finset.univ)
    (sorted : order.Pairwise (fun a b => D.canReach (.inl b) (.inl a) = false)) :
    (∃ e, D.identify order X Y = .ok e) ↔
      ¬ ∃ T ∈ D.components order (D.observedAncestors (Finset.univ \ X) Y),
        ∃ C, D.IDObstruction order T C := by
  constructor
  · rintro ⟨e, result⟩ ⟨T, ht, C, ob⟩
    have hx : X ≠ ∅ := by
      intro he
      exact ob.intersects_treatments ht (he ▸ Finset.disjoint_empty_right _)
    have hy : Y ≠ ∅ := by
      intro he
      obtain ⟨v, _, hv, _⟩ := (D.mem_components ..).mp ht
      simp [observedAncestors, he] at hv
    have valid := And.intro nodup (And.intro full sorted)
    simp only [identify, if_neg (not_not.mpr hxy), if_neg (not_not.mpr valid), if_neg hy,
      if_neg hx] at result
    let A := D.observedAncestors (Finset.univ \ X) Y
    let run : Finset V → Except (IDError V) (IDExpr V) := fun U =>
      match (D.components order Finset.univ).find? (fun k => decide (U ⊆ k)) with
      | none => .error .inconsistentComponents
      | some k => D.identifyComponent order U (k.card + 1) k (extract order Finset.univ k .joint)
    have get (cs : List (Finset V)) (es : List (IDExpr V)) (ok : cs.mapM run = .ok es)
        (mem : T ∈ cs) : ∃ expr, run T = .ok expr := by
      induction cs generalizing es with
      | nil => simp at mem
      | cons c cs ih =>
        rw [List.mapM_cons] at ok
        cases h : run c with
        | error er => rw [h] at ok; contradiction
        | ok expr =>
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨expr, h⟩
          · cases hrest : cs.mapM run with
            | error er => rw [h, hrest] at ok; contradiction
            | ok xs => exact ih xs hrest mem
    change (match (D.components order A).mapM run with
      | .error er => Except.error er
      | .ok es => Except.ok (sumOut (A \ Y) (es.foldl IDExpr.multiply .one))) = Except.ok e at result
    split at result
    · contradiction
    next es ok =>
      obtain ⟨expr, success⟩ := get _ es ok ht
      dsimp only [run] at success
      split at success
      · contradiction
      next K found =>
        have sub := List.find?_some found
        exact obstruction_prevents_component_success ob _ K
          (containing_component_includes_obstruction ob (Finset.subset_univ C)
            (List.mem_of_find?_eq_some found) (of_decide_eq_true sub)) _ expr success
  · intro no
    cases h : D.identify order X Y with
    | ok e => exact ⟨e, rfl⟩
    | error er =>
      obtain ⟨T, C, ht, _, ob⟩ := D.identify_failure_obstruction order X Y hxy nodup full sorted h
      exact False.elim (no ⟨T, ht, C, ob⟩)

end DAG

namespace CausalModel

universe u

variable {V L : Type u} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
variable {State : V → Type*} [∀ v, Fintype (State v)] {Ω : Type*} [Fintype Ω]

/-- The ancestor-pruning step in `DAG.identify` preserves the target kernel. -/
theorem kernelMass_observedAncestors (M : CausalModel V L State Ω)
    (vertices outcomes : Finset V) (f : ∀ v, State v) :
    let ancestors := M.equations.graph.observedAncestors vertices outcomes
    M.kernelMass ancestors f = ∑ z : CovariateValues State (vertices \ ancestors),
      M.kernelMass vertices (fun v => if h : v ∈ vertices \ ancestors then z ⟨v, h⟩ else f v) := by
  dsimp only
  exact M.kernelMass_marginalize (Finset.filter_subset _ _) f
    (M.equations.graph.observedAncestors_closed vertices outcomes)

/-- The two c-component identities needed by the ID recursion. Ancestral
marginalization is proved separately from the structural equations. -/
structure IDComponentLaws (M : CausalModel V L State Ω) (order : List V) : Prop where
  product : ∀ vertices f, M.kernelMass vertices f =
    ((M.equations.graph.components order vertices).map (fun c => M.kernelMass c f)).prod
  extract : ∀ vertices component,
    component ∈ M.equations.graph.components order vertices →
    ∀ q : IDExpr V, (∀ f, q.eval M.observationalDist f = some (M.kernelMass vertices f)) →
    ∀ f, (DAG.extract order vertices component q).eval M.observationalDist f =
      some (M.kernelMass component f)

section Independent

variable {Noise : (V ⊕ L) → Type*} [∀ i, Fintype (Noise i)]
variable (N : CausalModel V L State (∀ i, Noise i))

omit [∀ v, Fintype (State v)] in
/-- Split any subset of a kernel along one of the ambient c-components. -/
theorem kernelMass_split_component (locality : N.HasLocalNoise)
    (laws : ∀ i, FiniteDistribution (Noise i)) (independent : N.law = .independentProduct laws)
    {order : List V} (full : order.toFinset = Finset.univ) {S C T : Finset V}
    (hc : C ∈ N.equations.graph.components order S) (hT : T ⊆ S) (f : ∀ v, State v) :
    N.kernelMass T f = N.kernelMass (T ∩ C) f * N.kernelMass (T \ C) f := by
  have he : (T ∩ C) ∪ (T \ C) = T := by ext; simp; tauto
  rw [← N.kernelMass_union_of_independentNoise locality laws independent, he]
  exact (N.equations.graph.component_complement_disjoint full hc).mono
    (N.equations.graph.responseNoiseSupport_mono Finset.inter_subset_right)
    (N.equations.graph.responseNoiseSupport_mono (fun _ h => Finset.mem_sdiff.mpr
      ⟨hT (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩))

omit [∀ v, Fintype (State v)] in
/-- The full-DAG component product follows from independent local equation noises. -/
theorem kernelMass_component_product (locality : N.HasLocalNoise)
    (laws : ∀ i, FiniteDistribution (Noise i)) (independent : N.law = .independentProduct laws)
    {order : List V} (full : order.toFinset = Finset.univ) (S : Finset V) (f : ∀ v, State v) :
    N.kernelMass S f =
      ((N.equations.graph.components order S).map (fun c => N.kernelMass c f)).prod := by
  let D := N.equations.graph
  have go (cs : List (Finset V)) (unique : cs.Nodup) (sub : ∀ K ∈ cs, K ∈ D.components order S)
      (T : Finset V) (hT : T ⊆ S) (union : ∀ v, v ∈ T ↔ ∃ K ∈ cs, v ∈ K) :
      N.kernelMass T f = (cs.map (fun c => N.kernelMass c f)).prod := by
    induction cs generalizing T with
    | nil =>
      have he : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => by simpa using (union v).mp hv)
      simp [he]
    | cons C cs ih =>
      obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp unique
      have hc := sub C (List.mem_cons_self ..)
      have incl : C ⊆ T := fun v hv => (union v).mpr ⟨C, List.mem_cons_self .., hv⟩
      have rest (v : V) : v ∈ T \ C ↔ ∃ K ∈ cs, v ∈ K := by
        constructor
        · intro hv
          obtain ⟨K, hk, hvK⟩ := (union v).mp (Finset.mem_sdiff.mp hv).1
          rcases List.mem_cons.mp hk with rfl | hk
          · exact False.elim ((Finset.mem_sdiff.mp hv).2 hvK)
          · exact ⟨K, hk, hvK⟩
        · rintro ⟨K, hk, hv⟩
          refine Finset.mem_sdiff.mpr ⟨(union v).mpr ⟨K, List.mem_cons_of_mem _ hk, hv⟩, ?_⟩
          intro hvC
          have d := D.component_noise_disjoint hc (sub K (List.mem_cons_of_mem _ hk))
            (fun eq => fresh (eq ▸ hk))
          exact Finset.disjoint_left.mp d ((D.inl_mem_responseNoiseSupport C v).mpr hvC)
            ((D.inl_mem_responseNoiseSupport K v).mpr hv)
      rw [N.kernelMass_split_component locality laws independent full hc hT f,
        Finset.inter_eq_right.mpr incl, ih nodup (fun K hk => sub K (List.mem_cons_of_mem _ hk))
          _ (Finset.Subset.trans Finset.sdiff_subset hT) rest]
      rfl
  exact go _ (by simp [DAG.components, List.nodup_dedup]) (fun _ h => h) S (by rfl)
    (fun v => ⟨D.component_covers full, fun ⟨_, hk, hv⟩ => D.component_subset hk hv⟩)

end Independent

private theorem eval_sumOut_kernel (M : CausalModel V L State Ω) (B R : Finset V)
    (q : IDExpr V) (h : ∀ f, q.eval M.observationalDist f = some (M.kernelMass B f))
    (f : ∀ v, State v) :
    (DAG.sumOut R q).eval M.observationalDist f =
      some (∑ z : CovariateValues State R,
        M.kernelMass B (fun v => if hv : v ∈ R then z ⟨v, hv⟩ else f v)) := by
  classical
  by_cases he : R = ∅
  · subst R
    letI : Unique (CovariateValues State (∅ : Finset V)) :=
      ⟨⟨fun v => False.elim (Finset.notMem_empty _ v.property)⟩,
        fun _ => funext fun v => False.elim (Finset.notMem_empty _ v.property)⟩
    simp [DAG.sumOut, h]
  · unfold IDExpr.eval at h ⊢
    simp [DAG.sumOut, he, IDExpr.evalWeights, h]

/-- Independent local noises and full observational support imply both component
identities for every topological enumeration of the observed vertices. -/
theorem componentLaws_of_independentNoise {Noise : (V ⊕ L) → Type*} [∀ i, Fintype (Noise i)]
    (N : CausalModel V L State (∀ i, Noise i)) (locality : N.HasLocalNoise)
    (laws : ∀ i, FiniteDistribution (Noise i)) (independent : N.law = .independentProduct laws)
    (positive : ∀ f, 0 < N.observationalDist.weight f) {order : List V}
    (full : order.toFinset = Finset.univ)
    (sorted : order.Pairwise (fun a b => N.equations.graph.canReach (.inl b) (.inl a) = false)) :
    N.IDComponentLaws order := by
  classical
  refine ⟨N.kernelMass_component_product locality laws independent full, ?_⟩
  intro S C hc q hq f
  let D := N.equations.graph
  let before := fun a b : V => D.canReach (.inl b) (.inl a) = false
  have pos (T : Finset V) : 0 < N.kernelMass T f :=
    lt_of_lt_of_le (by simpa using positive f : 0 < N.kernelMass Finset.univ f)
      (N.kernelMass_mono_sets (Finset.subset_univ T) f)
  have evalPrefix (P : Finset V) (hP : P ⊆ S)
      (earlier : ∀ j ∈ S \ P, ∀ v ∈ P, before v j) :
      (DAG.sumOut (S \ P) q).eval N.observationalDist f = some (N.kernelMass P f) := by
    rw [N.eval_sumOut_kernel S _ _ hq, N.kernelMass_marginalize hP f]
    intro j hj v hv hd
    have h := DirectedGraph.reachableN_subset_of_edges
      (G := D.toDirectedGraph) (H := (D.cutIncoming
        ((Finset.univ \ S).map Function.Embedding.inl)).toDirectedGraph)
      (fun _ _ he => (Bool.and_eq_true_iff.mp he).1) _ _ hd
    have he : D.canReach (.inl j) (.inl v) = true := decide_eq_true h
    exact Bool.noConfusion ((earlier j hj v hv).symm.trans he)
  have loop (todo : List V) (pairwise : todo.Pairwise before) (P : Finset V)
      (cover : P ∪ todo.toFinset = S) (earlier : ∀ j ∈ todo, ∀ v ∈ P, before v j)
      (acc : IDExpr V) (ha : acc.eval N.observationalDist f = some (N.kernelMass (P ∩ C) f)) :
      (DAG.extractFrom S C q todo P acc).eval N.observationalDist f = some (N.kernelMass C f) := by
    induction todo generalizing P acc with
    | nil =>
      have hP : P = S := by simpa using cover
      simpa [DAG.extractFrom, hP, Finset.inter_eq_right.mpr (D.component_subset hc)] using ha
    | cons v rest ih =>
      obtain ⟨hvrest, sortedRest⟩ := List.pairwise_cons.mp pairwise
      have cover' : insert v P ∪ rest.toFinset = S := by simpa [Finset.union_insert] using cover
      have hP : P ⊆ S := cover ▸ Finset.subset_union_left
      have hP' : insert v P ⊆ S := cover' ▸ Finset.subset_union_left
      have early' : ∀ j ∈ rest, ∀ u ∈ insert v P, before u j := by
        intro j hj u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hvrest j hj
        · exact earlier j (List.mem_cons_of_mem _ hj) u hu
      have fromCover {T : Finset V} {xs : List V} (cov : T ∪ xs.toFinset = S)
          (ear : ∀ j ∈ xs, ∀ u ∈ T, before u j) :
          ∀ j ∈ S \ T, ∀ u ∈ T, before u j := by
        intro j hj
        obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hj
        rw [← cov, Finset.mem_union] at hs
        exact ear j (List.mem_toFinset.mp (hs.resolve_left hn))
      apply ih sortedRest _ cover' early'
      by_cases hv : v ∈ C
      · have hden := evalPrefix P hP (fromCover cover earlier)
        have hnum := evalPrefix (insert v P) hP' (fromCover cover' early')
        have same : insert v P \ C = P \ C := by ext; simp; grind
        have ratio : N.kernelMass (P ∩ C) f * (N.kernelMass (insert v P) f / N.kernelMass P f)
            = N.kernelMass (insert v P ∩ C) f := by
          rw [← mul_div_assoc, div_eq_iff (pos P).ne']
          rw [N.kernelMass_split_component locality laws independent full hc hP' f,
            N.kernelMass_split_component locality laws independent full hc hP f, same]
          ring
        unfold IDExpr.eval at ha hden hnum ⊢
        simp [hv, IDExpr.evalWeights, ha, hnum, hden, (pos P).ne', ratio]
      · have same : insert v P ∩ C = P ∩ C := by ext; simp; grind
        simpa [hv, same] using ha
  apply loop _ (sorted.filter _) ∅
  · ext v
    have ho : v ∈ order := List.mem_toFinset.mp (full ▸ Finset.mem_univ v)
    simp [ho]
  · simp
  · simp [IDExpr.eval, IDExpr.evalWeights]

private theorem eval_ancestor_kernel (M : CausalModel V L State Ω) (B Y : Finset V)
    (q : IDExpr V) (h : ∀ f, q.eval M.observationalDist f = some (M.kernelMass B f))
    (f : ∀ v, State v) :
    (DAG.sumOut (B \ M.equations.graph.observedAncestors B Y) q).eval M.observationalDist f =
      some (M.kernelMass (M.equations.graph.observedAncestors B Y) f) := by
  rw [M.eval_sumOut_kernel B _ q h f, ← M.kernelMass_observedAncestors B Y f]

/-- Each successful recursive component computation returns its intervention
kernel, provided the c-component extraction identity holds. -/
private theorem identifyComponent_sound_of_componentLaws (M : CausalModel V L State Ω)
    (order : List V) (laws : M.IDComponentLaws order) (target : Finset V) :
    ∀ fuel vertices (q e : IDExpr V),
      (∀ f, q.eval M.observationalDist f = some (M.kernelMass vertices f)) →
      M.equations.graph.identifyComponent order target fuel vertices q = .ok e →
      ∀ f, e.eval M.observationalDist f = some (M.kernelMass target f) := by
  intro fuel
  induction fuel with
  | zero => simp [DAG.identifyComponent]
  | succ fuel ih =>
    intro vertices q e hq result f
    let ancestors := M.equations.graph.observedAncestors vertices target
    let marginal := DAG.sumOut (vertices \ ancestors) q
    have ha : ∀ f, marginal.eval M.observationalDist f = some (M.kernelMass ancestors f) :=
      M.eval_ancestor_kernel vertices target q hq
    change (if ancestors = target then Except.ok marginal
      else if ancestors = vertices then Except.error (IDError.nonIdentifiable target vertices)
      else match (M.equations.graph.components order ancestors).find? (fun c => decide (target ⊆ c)) with
        | none => Except.error IDError.inconsistentComponents
        | some component =>
          M.equations.graph.identifyComponent order target fuel component
            (DAG.extract order ancestors component marginal)) = Except.ok e at result
    by_cases ht : ancestors = target
    · have he : marginal = e := by
        simpa only [if_pos ht, Except.ok.injEq] using result
      subst e
      simpa only [ht] using ha f
    by_cases hv : ancestors = vertices
    · rw [if_neg ht, if_pos hv] at result
      cases result
    cases hfound : (M.equations.graph.components order ancestors).find?
      (fun c => decide (target ⊆ c)) with
    | none =>
      simp [ht, hv, hfound] at result
    | some component =>
      have hmem := List.mem_of_find?_eq_some hfound
      have hr : M.equations.graph.identifyComponent order target fuel component
          (DAG.extract order ancestors component marginal) = .ok e := by
        simpa only [if_neg ht, if_neg hv, hfound] using result
      exact ih component _ e (laws.extract ancestors component hmem marginal ha) hr f

private theorem eval_kernel_product (M : CausalModel V L State Ω)
    (run : Finset V → Except (IDError V) (IDExpr V)) (f : ∀ v, State v)
    (component : ∀ c e, run c = .ok e → e.eval M.observationalDist f = some (M.kernelMass c f)) :
    ∀ (cs : List (Finset V)) (es : List (IDExpr V)), cs.mapM run = .ok es → ∀ (acc : IDExpr V) (a : ℝ),
      acc.eval M.observationalDist f = some a →
      (es.foldl IDExpr.multiply acc).eval M.observationalDist f =
        some (a * (cs.map (fun c => M.kernelMass c f)).prod) := by
  intro cs
  induction cs with
  | nil =>
    intro es h acc a ha
    have he : [] = es := Except.ok.inj h
    subst es
    simpa using ha
  | cons c cs ih =>
    intro es h acc a ha
    simp only [List.mapM_cons] at h
    cases hRun : run c with
    | error err =>
      rw [hRun] at h
      change Except.error err = Except.ok es at h
      cases h
    | ok e =>
      cases hRest : cs.mapM run with
      | error err =>
        rw [hRun, hRest] at h
        change Except.error err = Except.ok es at h
        cases h
      | ok rest =>
        rw [hRun, hRest] at h
        have he : e :: rest = es := Except.ok.inj h
        subst es
        have hmul : (IDExpr.multiply acc e).eval M.observationalDist f =
            some (a * M.kernelMass c f) := by
          have hce := component c e hRun
          unfold IDExpr.eval at ha hce ⊢
          simp [IDExpr.evalWeights, ha, hce]
        simpa [mul_assoc] using ih rest hRest _ _ hmul

/-- The observational expression returned by ID evaluates to the joint
interventional probability when the c-component identities hold. -/
theorem identify_sound_of_componentLaws (M : CausalModel V L State Ω)
    (order : List V) (laws : M.IDComponentLaws order) (X Y : Finset V)
    {e : IDExpr V} (result : M.equations.graph.identify order X Y = .ok e) (f : ∀ v, State v) :
    e.eval M.observationalDist f = some (M.law.prob (fun ω =>
      covariates (M.intervene (fixOutside (Finset.univ \ X) f) ω) Y = covariates f Y)) := by
  classical
  let D := M.equations.graph
  have hJoint (f : ∀ v, State v) :
      IDExpr.joint.eval M.observationalDist f = some (M.kernelMass Finset.univ f) := by
    simp [IDExpr.eval, IDExpr.evalWeights]
  have hXY : Disjoint X Y := by
    by_contra h
    simp [DAG.identify, h] at result
  have hOrder : order.Nodup ∧ order.toFinset = Finset.univ ∧
      order.Pairwise (fun a b => M.equations.graph.canReach (.inl b) (.inl a) = false) := by
    by_contra h
    simp [DAG.identify, hXY, h] at result
  simp only [DAG.identify, if_neg (not_not.mpr hXY), if_neg (not_not.mpr hOrder)] at result
  by_cases hy : Y = ∅
  · rw [if_pos hy] at result
    subst Y
    have he := Except.ok.inj result
    subst e
    have hall (ω : Ω) :
        covariates (M.intervene (fixOutside (Finset.univ \ X) f) ω) ∅ = covariates f ∅ := by
      funext v
      exact False.elim (Finset.notMem_empty _ v.property)
    simp [IDExpr.eval, IDExpr.evalWeights, hall]
  rw [if_neg hy] at result
  by_cases hx : X = ∅
  · rw [if_pos hx] at result
    subst X
    have he := Except.ok.inj result
    subst e
    rw [M.eval_sumOut_kernel Finset.univ _ _ hJoint f,
      ← M.prob_covariates_eq_sum_kernelMass (Finset.subset_univ Y) f]
    simp
  rw [if_neg hx] at result
  let B := Finset.univ \ X
  let A := D.observedAncestors B Y
  let run : Finset V → Except (IDError V) (IDExpr V) := fun target =>
    match (D.components order Finset.univ).find? (fun c => decide (target ⊆ c)) with
    | none => .error (.inconsistentComponents : IDError V)
    | some component =>
      D.identifyComponent order target (component.card + 1) component
        (DAG.extract order Finset.univ component .joint)
  change (match (D.components order A).mapM run with
    | .error err => Except.error err
    | .ok es => Except.ok (DAG.sumOut (A \ Y) (es.foldl IDExpr.multiply .one))) = Except.ok e at result
  cases hRun : (D.components order A).mapM run with
  | error err => simp [hRun] at result
  | ok es =>
    have he : DAG.sumOut (A \ Y) (es.foldl IDExpr.multiply .one) = e := by
      simpa [hRun] using result
    subst e
    have evalComponents (c e) (h : run c = .ok e) (f : ∀ v, State v) :
        e.eval M.observationalDist f = some (M.kernelMass c f) := by
      dsimp only [run] at h
      split at h
      · cases h
      · rename_i component hfound
        exact M.identifyComponent_sound_of_componentLaws order laws c _ _ _ _
          (laws.extract _ _ (List.mem_of_find?_eq_some hfound) _ hJoint) h f
    have hprod (f : ∀ v, State v) :
        (es.foldl IDExpr.multiply .one).eval M.observationalDist f = some (M.kernelMass A f) := by
      rw [laws.product A f]
      simpa using M.eval_kernel_product run f (fun c e h => evalComponents c e h f)
        _ es hRun IDExpr.one 1 (by simp [IDExpr.eval, IDExpr.evalWeights])
    have hYB : Y ⊆ B := fun y hy => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ y, fun hx => Finset.disjoint_left.mp hXY hx hy⟩
    have hYA : Y ⊆ A := fun y hy => Finset.mem_filter.mpr
      ⟨hYB hy, y, hy, Or.inl rfl⟩
    rw [M.eval_sumOut_kernel A _ _ hprod f, ← M.prob_covariates_eq_sum_kernelMass hYA f]
    congr 1
    apply M.law.prob_congr
    intro ω
    have agree := M.covariates_fixOutside_eq_of_ancestral (A := A) (B := B)
      (Finset.filter_subset _ _) f
      (D.observedAncestors_closed B Y) ω
    have same : covariates (M.intervene (fixOutside A f) ω) Y =
        covariates (M.intervene (fixOutside B f) ω) Y := by
      funext v
      exact congrFun agree ⟨v, hYA v.property⟩
    rw [same]

/-- Soundness of successful full-DAG ID for independent-noise structural
models with a strictly positive observed law. -/
theorem identify_sound {Noise : (V ⊕ L) → Type*} [∀ i, Fintype (Noise i)]
    (N : CausalModel V L State (∀ i, Noise i)) (locality : N.HasLocalNoise)
    (laws : ∀ i, FiniteDistribution (Noise i)) (independent : N.law = .independentProduct laws)
    (positive : ∀ f, 0 < N.observationalDist.weight f) (order : List V) (X Y : Finset V)
    {e : IDExpr V} (result : N.equations.graph.identify order X Y = .ok e) (f : ∀ v, State v) :
    e.eval N.observationalDist f = some (N.law.prob (fun ω =>
      covariates (N.intervene (fixOutside (Finset.univ \ X) f) ω) Y = covariates f Y)) := by
  have ok : order.Nodup ∧ order.toFinset = Finset.univ ∧
      order.Pairwise (fun a b => N.equations.graph.canReach (.inl b) (.inl a) = false) := by
    by_contra h
    by_cases hxy : Disjoint X Y <;> simp [DAG.identify, hxy, h] at result
  exact N.identify_sound_of_componentLaws order
    (N.componentLaws_of_independentNoise locality laws independent positive ok.2.1 ok.2.2)
    X Y result f

/-- Successful ID identifies the queried joint probability throughout the
class satisfying the c-component identities. -/
theorem identify_prob_eq_of_observationalDist_eq
    {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (M₁ : CausalModel V L State Ω₁) (M₂ : CausalModel V L State Ω₂)
    (order : List V) (laws₁ : M₁.IDComponentLaws order) (laws₂ : M₂.IDComponentLaws order)
    (graph : M₁.equations.graph = M₂.equations.graph)
    (observed : M₁.observationalDist = M₂.observationalDist) (X Y : Finset V)
    {e : IDExpr V} (result : M₁.equations.graph.identify order X Y = .ok e) (f : ∀ v, State v) :
    M₁.law.prob (fun ω =>
        covariates (M₁.intervene (fixOutside (Finset.univ \ X) f) ω) Y = covariates f Y) =
      M₂.law.prob (fun ω =>
        covariates (M₂.intervene (fixOutside (Finset.univ \ X) f) ω) Y = covariates f Y) := by
  have h₁ := M₁.identify_sound_of_componentLaws order laws₁ X Y result f
  have h₂ := M₂.identify_sound_of_componentLaws order laws₂ X Y (graph ▸ result) f
  rw [observed, h₂] at h₁
  exact (Option.some.inj h₁).symm

end CausalModel

namespace DAG

universe u
variable {V L : Type u} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

private theorem componentOf_eq_singleton_of_no_hidden_parents (D : DAG (V ⊕ L))
    (h : ∀ (l : L) (v : V), D.hasEdge (.inr l) (.inl v) = false)
    (S : Finset V) {v : V} (hv : v ∈ S) : D.componentOf S v = {v} := by
  let G := D.componentGraph S
  have isolated (b : V ⊕ L) : b ∉ G.outNeighbors (.inl v) := by
    intro hb
    have e := (G.mem_outNeighbors_iff _ _).mp hb
    cases b with
    | inl w => contradiction
    | inr l =>
      change (D.hasEdge (.inr l) (.inl v) && _) = true at e
      simp [h] at e
  have unreachable (n : Nat) (b : V ⊕ L) : b ∉ G.reachableN n (.inl v) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [G.mem_reachableN_succ_iff]
      exact fun e => e.elim (isolated b) (fun ⟨c, hc, _⟩ => isolated c hc)
  ext w
  simp [D.mem_componentOf, ComponentConnected, show Sum.inl w ∉ G.reachable (.inl v) from
    unreachable _ _, G, eq_comm]
  rintro rfl
  exact hv

/-- ID always returns an estimand on a valid query if no hidden vertex parents
an observed vertex. This includes every fully observed DAG. -/
theorem identify_succeeds_of_no_hidden_parents (D : DAG (V ⊕ L))
    (h : ∀ (l : L) (v : V), D.hasEdge (.inr l) (.inl v) = false)
    (order : List V) (X Y : Finset V) (hxy : Disjoint X Y) (nodup : order.Nodup)
    (full : order.toFinset = Finset.univ)
    (sorted : order.Pairwise (fun a b => D.canReach (.inl b) (.inl a) = false)) :
    ∃ e, D.identify order X Y = .ok e := by
  have valid := And.intro nodup (And.intro full sorted)
  simp only [identify, if_neg (not_not.mpr hxy), if_neg (not_not.mpr valid)]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  let A := D.observedAncestors (Finset.univ \ X) Y
  let run : Finset V → Except (IDError V) (IDExpr V) := fun T =>
    match (D.components order Finset.univ).find? (fun c => decide (T ⊆ c)) with
    | none => .error .inconsistentComponents
    | some c => D.identifyComponent order T (c.card + 1) c (extract order Finset.univ c .joint)
  have ok (T : Finset V) (ht : T ∈ D.components order A) : ∃ e, run T = .ok e := by
    obtain ⟨v, ho, hv, rfl⟩ := (D.mem_components order A T).mp ht
    rw [D.componentOf_eq_singleton_of_no_hidden_parents h A hv]
    have self : {v} ∈ D.components order Finset.univ := (D.mem_components ..).mpr
      ⟨v, ho, Finset.mem_univ _, D.componentOf_eq_singleton_of_no_hidden_parents h _ (Finset.mem_univ _)⟩
    dsimp only [run]
    cases eq : (D.components order Finset.univ).find? (fun c => decide ({v} ⊆ c)) with
    | none => have bad := List.find?_eq_none.mp eq _ self; simp at bad
    | some c =>
      have mem := List.mem_of_find?_eq_some eq
      obtain ⟨w, _, hw, he⟩ := (D.mem_components ..).mp mem
      rw [D.componentOf_eq_singleton_of_no_hidden_parents h _ hw] at he
      have sub := List.find?_some eq
      have hvw : v = w := by simpa [← he] using sub
      subst w
      subst c
      have anc : D.observedAncestors {v} {v} = {v} := by ext; simp [observedAncestors]; tauto
      exact ⟨extract order Finset.univ {v} .joint, by simp [identifyComponent, anc, sumOut]⟩
  have all (cs : List (Finset V)) (sub : ∀ c ∈ cs, c ∈ D.components order A) :
      ∃ es, cs.mapM run = .ok es := by
    induction cs with
    | nil => exact ⟨_, rfl⟩
    | cons c cs ih =>
      obtain ⟨e, he⟩ := ok c (sub _ (List.mem_cons_self ..))
      obtain ⟨es, hs⟩ := ih (fun k hk => sub k (List.mem_cons_of_mem _ hk))
      exact ⟨e :: es, by simp [List.mapM_cons, he, hs]; rfl⟩
  obtain ⟨es, he⟩ := all _ (fun _ h => h)
  change ∃ e, (match (D.components order A).mapM run with
    | .error err => Except.error err
    | .ok es => Except.ok (sumOut (A \ Y) (es.foldl IDExpr.multiply .one))) = Except.ok e
  rw [he]
  exact ⟨_, rfl⟩

/-- Graph-level joint-effect identification over finite observed state spaces
and independent local noise models with positive observed mass. Both models
may choose their own latent states, equations and noise spaces. -/
def JointEffectIdentifiable (D : DAG (V ⊕ L)) (X Y : Finset V) : Prop :=
  ∀ (State : V → Type u) [∀ v, Fintype (State v)]
    (Noise₁ Noise₂ : (V ⊕ L) → Type u) [∀ i, Fintype (Noise₁ i)] [∀ i, Fintype (Noise₂ i)]
    (M₁ : CausalModel V L State (∀ i, Noise₁ i)) (M₂ : CausalModel V L State (∀ i, Noise₂ i))
    (laws₁ : ∀ i, FiniteDistribution (Noise₁ i)) (laws₂ : ∀ i, FiniteDistribution (Noise₂ i)),
    M₁.equations.graph = D → M₂.equations.graph = D → M₁.HasLocalNoise → M₂.HasLocalNoise →
    M₁.law = .independentProduct laws₁ → M₂.law = .independentProduct laws₂ →
    (∀ f, 0 < M₁.observationalDist.weight f) → M₁.observationalDist = M₂.observationalDist →
    ∀ f, M₁.law.prob (fun ω => covariates (M₁.intervene
      (CausalModel.fixOutside (Finset.univ \ X) f) ω) Y = covariates f Y) =
      M₂.law.prob (fun ω => covariates (M₂.intervene
        (CausalModel.fixOutside (Finset.univ \ X) f) ω) Y = covariates f Y)

/-- An estimand returned by ID identifies the joint effect across the model class. -/
theorem jointEffectIdentifiable_of_identify (D : DAG (V ⊕ L)) (order : List V) (X Y : Finset V)
    {e : IDExpr V} (success : D.identify order X Y = .ok e) : D.JointEffectIdentifiable X Y := by
  intro State _ Noise₁ Noise₂ _ _ M₁ M₂ laws₁ laws₂ graph₁ graph₂ local₁ local₂ ind₁ ind₂ pos obs f
  have h₁ := M₁.identify_sound local₁ laws₁ ind₁ pos order X Y (graph₁ ▸ success) f
  have h₂ := M₂.identify_sound local₂ laws₂ ind₂ (obs ▸ pos) order X Y (graph₂ ▸ success) f
  exact Option.some.inj (h₁.symm.trans ((congrArg (fun p => e.eval p f) obs).trans h₂))

end DAG
end CausalLib
