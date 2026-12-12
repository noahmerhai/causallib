import CausalLib.CausalModel
import Mathlib.Data.Fintype.Option

/-! Do-calculus on a full DAG. The Markov hypotheses concern joint assignments
in mutilated graphs, so the rules apply to sets of vertices. -/

namespace CausalLib

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
variable {State : V → Type*}

namespace Intervention

/-- The vertices whose equations are replaced. -/
def domain (I : Intervention State) : Finset V := Finset.univ.filter (I · |>.isSome)

/-- Force an assignment on a set of vertices. -/
def assign (Z : Finset V) (z : CovariateValues State Z) : Intervention State :=
  fun v => if h : v ∈ Z then some (z ⟨v, h⟩) else none

/-- Apply an additional intervention, taking its value at any shared vertex. -/
def override (I J : Intervention State) : Intervention State := fun v => (J v).or (I v)

omit [DecidableEq V] in
@[simp] theorem domain_empty : (empty : Intervention State).domain = ∅ := by
  ext v
  simp [domain, empty]

@[simp] theorem domain_assign (Z : Finset V) (z : CovariateValues State Z) :
    (assign Z z).domain = Z := by
  ext v
  by_cases h : v ∈ Z <;> simp [domain, assign, h]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem override_empty (I : Intervention State) : I.override empty = I := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem empty_override (I : Intervention State) : empty.override I = I := by
  funext v
  simp [override, empty]

end Intervention

namespace FiniteDistribution

/-- Conditional independence permits deletion of an observation on supported strata. -/
theorem CondIndep.cond_eq {A B C : Type*} {p : FiniteDistribution Ω}
    {Y : Ω → A} {Z : Ω → B} {W : Ω → C} (h : p.CondIndep Y Z W)
    (y : A) (z : B) (w : C) (hs : p.prob (fun ω => Z ω = z ∧ W ω = w) ≠ 0) :
    p.cond (fun ω => Y ω = y) (fun ω => Z ω = z ∧ W ω = w) =
      p.cond (fun ω => Y ω = y) (fun ω => W ω = w) := by
  have hw : p.prob (fun ω => W ω = w) ≠ 0 := fun hf =>
    hs (p.prob_zero_of_subset (fun _ hzw => hzw.2) hf)
  exact (div_eq_div_iff hs hw).mpr (h y z w)

end FiniteDistribution

namespace StructuralEquations

variable (S : StructuralEquations V State Ω) (p : FiniteDistribution Ω)

/-- Random vertices for action–observation exchange. Hard interventions `I`
remain fixed. At each vertex forced by `J`, retain the output of its natural
equation evaluated with the parents from the joint intervention. -/
def splitSolve (I J : Intervention State) (ω : Ω) (v : V) : State v :=
  if v ∈ J.domain then
    S.equation v (fun u => S.solve (I.override J) ω u) ω
  else S.solve (I.override J) ω v

omit [Fintype Ω] in
@[simp] theorem splitSolve_empty (I : Intervention State) (ω : Ω) :
    S.splitSolve I Intervention.empty ω = S.solve I ω := by
  funext v
  simp [splitSolve]

omit [Fintype Ω] in
theorem covariates_splitSolve_of_disjoint (I J : Intervention State) {A : Finset V}
    (h : Disjoint A J.domain) (ω : Ω) :
    covariates (S.splitSolve I J ω) A = covariates (S.solve (I.override J) ω) A := by
  funext v
  exact if_neg (Finset.disjoint_left.mp h v.property)

omit [Fintype Ω] in
/-- Observing the assigned values in either world selects the same units.
On those units all solved coordinates agree. -/
private theorem exchange_event (I : Intervention State) {Z : Finset V}
    (z : CovariateValues State Z) (hIZ : Disjoint I.domain Z) (ω : Ω) :
    (covariates (S.splitSolve I (Intervention.assign Z z) ω) Z = z ↔
      covariates (S.solve I ω) Z = z) ∧
    (covariates (S.solve I ω) Z = z →
      S.solve (I.override (Intervention.assign Z z)) ω = S.solve I ω) := by
  have hi (v : V) (hv : v ∈ Z) : I v = none := by
    have hn := Finset.disjoint_right.mp hIZ hv
    cases he : I v with
    | none => rfl
    | some a => exact False.elim (hn (by simp [Intervention.domain, he]))
  have agreement (h : covariates (S.solve I ω) Z = z) :
      S.solve (I.override (Intervention.assign Z z)) ω = S.solve I ω := by
    symm
    apply S.solution_unique
    intro v
    by_cases hv : v ∈ Z
    · simpa [Intervention.override, Intervention.assign, hv, covariates] using
        congrFun h ⟨v, hv⟩
    · simpa [Intervention.override, Intervention.assign, hv] using S.solve_eq I ω v
  refine ⟨⟨?_, ?_⟩, agreement⟩
  · intro h
    have he : S.solve (I.override (Intervention.assign Z z)) ω = S.solve I ω := by
      apply S.solution_unique
      intro v
      by_cases hv : v ∈ Z
      · have forced := S.solve_forced (I.override (Intervention.assign Z z)) ω v
          (z ⟨v, hv⟩) (by simp [Intervention.override, Intervention.assign, hv])
        simpa [hi v hv, forced, splitSolve, hv, covariates] using (congrFun h ⟨v, hv⟩).symm
      · simpa [Intervention.override, Intervention.assign, hv] using
          S.solve_eq (I.override (Intervention.assign Z z)) ω v
    funext v
    have forced := S.solve_forced (I.override (Intervention.assign Z z)) ω v
      (z v) (by simp [Intervention.override, Intervention.assign, v.property])
    exact congrFun he.symm v |>.trans forced
  · intro h
    funext v
    have equation := S.solve_eq I ω v
    simpa [splitSolve, v.property, agreement h, hi _ v.property, covariates] using
      equation.symm.trans (congrFun h v)

/-- Global Markov condition for split intervention worlds. This is a model
hypothesis for simultaneous interventions and joint assignments. -/
def SplitMarkov : Prop :=
  ∀ (I J : Intervention State) (Y Z W : Finset V),
    Disjoint I.domain J.domain →
    ((S.graph.cutIncoming I.domain).cutOutgoing J.domain).dSepSet Y Z W →
    p.CondIndep (fun ω => covariates (S.splitSolve I J ω) Y)
      (fun ω => covariates (S.splitSolve I J ω) Z)
      (fun ω => covariates (S.splitSolve I J ω) W)

noncomputable section

/-- Conditional outcome probability under a hard intervention. -/
def query (I : Intervention State) {Y W : Finset V}
    (y : CovariateValues State Y) (w : CovariateValues State W) : ℝ :=
  p.cond (fun ω => covariates (S.solve I ω) Y = y)
    (fun ω => covariates (S.solve I ω) W = w)

/-- Rule 1, insertion or deletion of observations. -/
theorem do_rule1 (hm : S.SplitMarkov p) (I : Intervention State)
    {Y Z W : Finset V} (y : CovariateValues State Y) (z : CovariateValues State Z)
    (w : CovariateValues State W) (hs : (S.graph.cutIncoming I.domain).dSepSet Y Z W)
    (support : p.prob (fun ω => covariates (S.solve I ω) Z = z ∧
      covariates (S.solve I ω) W = w) ≠ 0) :
    p.cond (fun ω => covariates (S.solve I ω) Y = y)
      (fun ω => covariates (S.solve I ω) Z = z ∧ covariates (S.solve I ω) W = w) =
        S.query p I y w := by
  have hGraph : ((S.graph.cutIncoming I.domain).cutOutgoing
      (Intervention.empty : Intervention State).domain).dSepSet Y Z W := by
    have he : (S.graph.cutIncoming I.domain).cutOutgoing ∅ = S.graph.cutIncoming I.domain := by
      cases (S.graph.cutIncoming I.domain) with
      | mk g h =>
        cases g
        simp [DAG.cutOutgoing, DAG.filterEdges]
    simpa only [Intervention.domain_empty, he] using hs
  have h := hm I Intervention.empty Y Z W (by simp) hGraph
  simp only [splitSolve_empty] at h
  exact h.cond_eq y z w support

/-- Rule 2, action–observation exchange. -/
theorem do_rule2 (hm : S.SplitMarkov p) (I : Intervention State)
    {Y Z W : Finset V} (y : CovariateValues State Y) (z : CovariateValues State Z)
    (w : CovariateValues State W)
    (hIZ : Disjoint I.domain Z) (hYZ : Disjoint Y Z) (hWZ : Disjoint W Z)
    (hs : ((S.graph.cutIncoming I.domain).cutOutgoing Z).dSepSet Y Z W)
    (support : p.prob (fun ω => covariates (S.solve I ω) Z = z ∧
      covariates (S.solve I ω) W = w) ≠ 0) :
    p.cond (fun ω => covariates (S.solve I ω) Y = y)
      (fun ω => covariates (S.solve I ω) Z = z ∧ covariates (S.solve I ω) W = w) =
        S.query p (I.override (Intervention.assign Z z)) y w := by
  let J := Intervention.assign Z z
  have hdom : J.domain = Z := Intervention.domain_assign Z z
  have hy := S.covariates_splitSolve_of_disjoint I J (hdom ▸ hYZ)
  have hw := S.covariates_splitSolve_of_disjoint I J (hdom ▸ hWZ)
  have event (ω : Ω) :
      (covariates (S.splitSolve I J ω) Z = z ∧ covariates (S.splitSolve I J ω) W = w) ↔
        (covariates (S.solve I ω) Z = z ∧ covariates (S.solve I ω) W = w) := by
    have ⟨hz, he⟩ := S.exchange_event I z hIZ ω
    rw [hz, hw ω]
    exact and_congr_right (fun hh => by rw [he hh])
  have joint (ω : Ω) :
      (covariates (S.splitSolve I J ω) Y = y ∧
        covariates (S.splitSolve I J ω) Z = z ∧ covariates (S.splitSolve I J ω) W = w) ↔
      (covariates (S.solve I ω) Y = y ∧
        covariates (S.solve I ω) Z = z ∧ covariates (S.solve I ω) W = w) := by
    rw [event ω, hy ω]
    have h := (S.exchange_event I z hIZ ω).2
    exact and_congr_left (fun hh => by rw [h hh.1])
  have hsupport : p.prob (fun ω => covariates (S.splitSolve I J ω) Z = z ∧
      covariates (S.splitSolve I J ω) W = w) ≠ 0 :=
    (p.prob_congr event).symm ▸ support
  have h := (hm I J Y Z W (hdom.symm ▸ hIZ) (hdom.symm ▸ hs)).cond_eq y z w hsupport
  unfold FiniteDistribution.cond at h ⊢
  rw [p.prob_congr event, p.prob_congr joint] at h
  change _ = p.cond (fun ω => covariates (S.solve (I.override J) ω) Y = y)
    (fun ω => covariates (S.solve (I.override J) ω) W = w)
  simpa only [hy, hw, FiniteDistribution.cond] using h

end
end StructuralEquations

namespace DAG

/-- Deleting directed edges from a DAG preserves existing separations. -/
theorem dSep_of_edge_subset {G H : DAG V}
    (edge : ∀ a b, H.hasEdge a b = true → G.hasEdge a b = true)
    {x y : V} {Z : Finset V} (h : G.dSep x y Z) : H.dSep x y Z := by
  have adj (a b : V) (hab : H.Adj a b) : G.Adj a b :=
    hab.imp (edge a b) (edge b a)
  have direction (a b : V) (hab : H.Adj a b) : H.hasEdge a b = G.hasEdge a b := by
    rcases hab with he | he
    · rw [he, edge a b he]
    · rw [H.no_2cycle he, G.no_2cycle (edge b a he)]
  have descendants (a : V) : H.descendants a ⊆ G.descendants a :=
    DirectedGraph.reachableN_subset_of_edges edge (Fintype.card V) a
  have segment (a b c : V) (hab : H.Adj a b) (hbc : H.Adj b c)
      (hblock : G.segmentBlocked Z a b c = true) : H.segmentBlocked Z a b c = true := by
    have collider : H.isCollider a b c = G.isCollider a b c := by
      simp only [DAG.isCollider, direction a b hab, direction c b hbc.symm]
    unfold DAG.segmentBlocked at hblock ⊢
    rw [collider]
    by_cases hc : G.isCollider a b c = true
    · rw [if_pos hc] at hblock ⊢
      have hnz : b ∉ Z := by intro hb; simp [hb] at hblock
      have hn : ¬ (G.descendants b ∩ Z).Nonempty := by intro hb; simp [hb] at hblock
      have hn' : ¬ (H.descendants b ∩ Z).Nonempty := by
        rintro ⟨v, hv⟩
        have ⟨hd, hz⟩ := Finset.mem_inter.mp hv
        exact hn ⟨v, Finset.mem_inter.mpr ⟨descendants b hd, hz⟩⟩
      simp [hnz, hn']
    · simpa only [if_neg hc] using hblock
  have blocked : ∀ path, path.IsChain H.Adj →
      G.pathBlocked Z path = true → H.pathBlocked Z path = true := by
    intro path
    induction path with
    | nil => exact fun _ hh => hh
    | cons a tail ih =>
      intro hc hh
      rcases tail with _ | ⟨b, tail⟩
      · exact hh
      rcases tail with _ | ⟨c, tail⟩
      · exact hh
      have ⟨hab, ht⟩ := List.isChain_cons_cons.mp hc
      change (_ || _) = true at hh ⊢
      rcases Bool.or_eq_true_iff.mp hh with hh | hh
      · exact Bool.or_eq_true_iff.mpr (Or.inl (segment a b c hab
          (List.isChain_cons_cons.mp ht).1 hh))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (ih ht hh))
  intro path hp hx hy
  exact blocked path hp.1 (h path ⟨hp.1.imp adj, hp.2⟩ hx hy)

/-- Backdoor blocking gives separation in the outgoing-deleted DAG. -/
theorem dSep_cutOutgoing_of_backdoorSep (D : DAG V) {x y : V} {Z : Finset V}
    (hne : x ≠ y) (h : D.backdoorSep x y Z) : (D.cutOutgoing {x}).dSep x y Z :=
  ((D.cutOutgoing {x}).toADMG_dSep_iff x y Z).mp
    (D.toADMG.dSep_cutOutgoing_of_backdoorSep hne
      ((D.toADMG_backdoorSep_iff x y Z).mpr h))

/-- Pearl's graph for insertion or deletion of actions. The incoming edges
to additional treatment vertices ancestral to the conditioning set are kept. -/
def actionDeletionGraph (D : DAG V) (X Z W : Finset V) : DAG V :=
  let G := D.cutIncoming X
  G.cutIncoming (Z.filter fun z => ¬ ∃ w ∈ W, z = w ∨ G.canReach z w = true)

private theorem rank_lt_of_reachable (G : DirectedGraph V) (rank : V → ℕ)
    (edge : ∀ a b, G.hasEdge a b = true → rank a < rank b) :
    ∀ n a b, b ∈ G.reachableN n a → rank a < rank b := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro a b hb
    rcases (G.mem_reachableN_succ_iff n a b).mp hb with hb | ⟨c, hc, hb⟩
    · exact edge a b ((G.mem_outNeighbors_iff a b).mp hb)
    · exact (edge a c ((G.mem_outNeighbors_iff a c).mp hc)).trans (ih c b hb)

/-- A graph with a rank strictly increasing along directed edges is acyclic. -/
def ofRank (G : DirectedGraph V) (rank : V → ℕ)
    (edge : ∀ a b, G.hasEdge a b = true → rank a < rank b) : DAG V where
  toDirectedGraph := G
  acyclic v := by
    apply Bool.eq_false_iff.mpr
    intro hv
    exact (Nat.lt_irrefl _) (rank_lt_of_reachable G rank edge _ v v (of_decide_eq_true hv))

end DAG

namespace FiniteDistribution

noncomputable section

/-- An independent fair switch, with the same noise law in both regimes. -/
def withSwitch (p : FiniteDistribution Ω) : FiniteDistribution (Bool × Ω) where
  weight u := p.weight u.2 / 2
  nonneg u := div_nonneg (p.nonneg u.2) (by norm_num)
  total := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [← Finset.sum_div, p.total]
    norm_num

theorem prob_switch (p : FiniteDistribution Ω) (r : Bool) (E : Ω → Prop) :
    p.withSwitch.prob (fun u => u.1 = r ∧ E u.2) = p.prob E / 2 := by
  classical
  cases r <;> simp [prob, withSwitch, Fintype.sum_prod_type, Finset.sum_div, ite_div]

end
end FiniteDistribution

namespace StructuralEquations

variable (S : StructuralEquations V State Ω) (p : FiniteDistribution Ω)

/-- Add a root indicating whether the additional intervention is active.
The original vertices and arrows remain explicit in the full DAG. -/
def regimeGraph (I J : Intervention State) : DAG (Option V) :=
  let G := S.graph.cutIncoming I.domain
  DAG.ofRank
    { adj := fun a b => match a, b with
        | some v, some w => G.hasEdge v w
        | none, some w => decide (w ∈ J.domain)
        | _, none => false
      no_self_loop := fun v => by cases v with
        | none => rfl
        | some v => exact G.no_self_loop v }
    (fun v => v.elim 0 (fun w => S.rank w + 1))
    (by
      intro a b h
      cases b with
      | none => cases a <;> contradiction
      | some b =>
        cases a with
        | none => exact Nat.zero_lt_succ _
        | some a =>
          change (S.graph.adj a b && decide (b ∉ I.domain)) = true at h
          exact Nat.succ_lt_succ (S.parent_rank a b (Bool.and_eq_true_iff.mp h).1))

/-- Select the baseline or augmented intervention without changing the noise draw. -/
def regimeSolve (I J : Intervention State) (u : Bool × Ω) : ∀ v, State v :=
  S.solve (if u.1 then I.override J else I) u.2

/-- Markov condition for an independently randomized intervention switch.
This condition uses d-separation in the full graph with the switch root. -/
def RegimeMarkov : Prop :=
  ∀ (I J : Intervention State) (Y W : Finset V),
    (∀ y ∈ Y, (S.regimeGraph I J).dSep (some y) none (W.map ⟨some, fun _ _ => Option.some.inj⟩)) →
    p.withSwitch.CondIndep (fun u => covariates (S.regimeSolve I J u) Y) Prod.fst
      (fun u => covariates (S.regimeSolve I J u) W)

noncomputable section

private theorem prob_regime (I J : Intervention State) (r : Bool) (E : (∀ v, State v) → Prop) :
    p.withSwitch.prob (fun u => u.1 = r ∧ E (S.regimeSolve I J u)) =
      p.prob (fun ω => E (S.solve (if r then I.override J else I) ω)) / 2 := by
  rw [← p.prob_switch r]
  apply p.withSwitch.prob_congr
  intro u
  exact and_congr_right (fun h => by simp [regimeSolve, h])

private theorem cond_regime (I J : Intervention State) {Y W : Finset V}
    (y : CovariateValues State Y) (w : CovariateValues State W) (r : Bool) :
    p.withSwitch.cond (fun u => covariates (S.regimeSolve I J u) Y = y)
      (fun u => u.1 = r ∧ covariates (S.regimeSolve I J u) W = w) =
        S.query p (if r then I.override J else I) y w := by
  let f := S.solve (if r then I.override J else I)
  have hw : p.withSwitch.prob (fun u => u.1 = r ∧ covariates (S.regimeSolve I J u) W = w) =
      p.prob (fun ω => covariates (f ω) W = w) / 2 :=
    S.prob_regime p I J r (fun f => covariates f W = w)
  have hy : p.withSwitch.prob (fun u => covariates (S.regimeSolve I J u) Y = y ∧
      u.1 = r ∧ covariates (S.regimeSolve I J u) W = w) =
      p.prob (fun ω => covariates (f ω) Y = y ∧ covariates (f ω) W = w) / 2 := by
    rw [← p.prob_switch r]
    apply p.withSwitch.prob_congr
    intro u
    constructor
    · rintro ⟨hy, h, hw⟩
      exact ⟨h, by simpa [regimeSolve, h, f] using hy, by simpa [regimeSolve, h, f] using hw⟩
    · rintro ⟨h, hy, hw⟩
      exact ⟨by simpa [regimeSolve, h, f] using hy, h, by simpa [regimeSolve, h, f] using hw⟩
  unfold FiniteDistribution.cond query
  rw [hy, hw, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

/-- Rule 3 in the intervention-indicator formulation. Compare the conditional
outcome laws in the two supported regimes when the switch is d-separated. -/
theorem do_rule3 (hm : S.RegimeMarkov p) (I J : Intervention State) {Y W : Finset V}
    (y : CovariateValues State Y) (w : CovariateValues State W)
    (hs : ∀ v ∈ Y,
      (S.regimeGraph I J).dSep (some v) none (W.map ⟨some, fun _ _ => Option.some.inj⟩))
    (supportBefore : p.prob (fun ω => covariates (S.solve I ω) W = w) ≠ 0)
    (supportAfter : p.prob (fun ω => covariates (S.solve (I.override J) ω) W = w) ≠ 0) :
    S.query p (I.override J) y w = S.query p I y w := by
  have h := hm I J Y W hs
  have supported (r : Bool) : p.withSwitch.prob (fun u => u.1 = r ∧
      covariates (S.regimeSolve I J u) W = w) ≠ 0 := by
    rw [S.prob_regime p I J r (fun f => covariates f W = w)]
    apply div_ne_zero _ (by norm_num)
    cases r
    · exact supportBefore
    · exact supportAfter
  have ht := h.cond_eq y true w (supported true)
  have hf := h.cond_eq y false w (supported false)
  calc
    _ = _ := (S.cond_regime p I J y w true).symm
    _ = _ := ht.trans hf.symm
    _ = _ := S.cond_regime p I J y w false

end
end StructuralEquations
end CausalLib
