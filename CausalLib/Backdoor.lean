import CausalLib.ADMG

/-! The graphical backdoor criterion, using the existing simple-path blocking
rules. This module does not assume a probability model or an adjustment formula.
For mixed graphs, an initial bidirected edge also points into the treatment.
-/

namespace CausalLib

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace DAG

/-- A simple path of at least two vertices whose first edge points into its head. -/
def IsBackdoorPath (G : DAG V) (path : List V) : Prop :=
  G.IsPath path ∧ match path with
    | x :: p :: _ => G.hasEdge p x = true
    | _ => False

instance (G : DAG V) (path : List V) : Decidable (G.IsBackdoorPath path) := by
  letI : DecidableRel G.Adj := fun a b =>
    inferInstanceAs (Decidable (G.hasEdge a b = true ∨ G.hasEdge b a = true))
  unfold IsBackdoorPath IsPath
  cases path with
  | nil => infer_instance
  | cons a path => cases path <;> infer_instance

/-- Every backdoor path from treatment `x` to outcome `y` is blocked by `Z`. -/
def backdoorSep (G : DAG V) (x y : V) (Z : Finset V) : Prop :=
  ∀ path, G.IsBackdoorPath path → path.head? = some x →
    path.getLast? = some y → G.pathBlocked Z path = true

/-- Pairwise backdoor blocking for treatment and outcome sets. -/
def backdoorSepSet (G : DAG V) (X Y Z : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, G.backdoorSep x y Z

/-- Pearl's backdoor criterion for distinct endpoints and an adjustment set
excluding both endpoints: no treatment descendant is adjusted for, and every
path starting with an arrow into the treatment is blocked. -/
def backdoorCriterion (G : DAG V) (x y : V) (Z : Finset V) : Prop :=
  x ≠ y ∧ x ∉ Z ∧ y ∉ Z ∧ Disjoint (G.descendants x) Z ∧ G.backdoorSep x y Z

/-- The pairwise backdoor criterion for disjoint treatment, outcome, and
adjustment sets. Descendants of every treatment are excluded, even if `Y` is empty. -/
def backdoorCriterionSet (G : DAG V) (X Y Z : Finset V) : Prop :=
  Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
    (∀ x ∈ X, Disjoint (G.descendants x) Z) ∧ G.backdoorSepSet X Y Z

lemma backdoorSep_of_dSep (G : DAG V) {x y : V} {Z : Finset V}
    (h : G.dSep x y Z) : G.backdoorSep x y Z :=
  fun path hp => h path hp.1

lemma not_backdoorSep_of_active_path (G : DAG V) {x y : V} {Z : Finset V}
    {path : List V} (hp : G.IsBackdoorPath path) (hx : path.head? = some x)
    (hy : path.getLast? = some y) (ha : G.pathBlocked Z path = false) :
    ¬ G.backdoorSep x y Z := by
  intro h
  have hb := h path hp hx hy
  rw [ha] at hb
  contradiction

lemma not_backdoorCriterion_of_descendant (G : DAG V) {x y z : V} {Z : Finset V}
    (hd : z ∈ G.descendants x) (hz : z ∈ Z) : ¬ G.backdoorCriterion x y Z := by
  intro h
  exact Finset.disjoint_left.mp h.2.2.2.1 hd hz

/-- A treatment with no incoming directed edge has no backdoor paths. -/
lemma backdoorSep_of_no_parents (G : DAG V) (x y : V) (Z : Finset V)
    (h : ∀ p, G.hasEdge p x = false) : G.backdoorSep x y Z := by
  intro path hp hx _
  rcases path with _ | ⟨a, path⟩
  · exact False.elim hp.2
  rcases path with _ | ⟨p, rest⟩
  · exact False.elim hp.2
  have hax : a = x := Option.some.inj hx
  subst a
  have he := hp.2
  change G.hasEdge p x = true at he
  rw [h p] at he
  contradiction

@[simp] lemma backdoorSepSet_singleton (G : DAG V) (x y : V) (Z : Finset V) :
    G.backdoorSepSet {x} {y} Z ↔ G.backdoorSep x y Z := by
  simp [backdoorSepSet]

@[simp] lemma backdoorCriterionSet_singleton (G : DAG V) (x y : V) (Z : Finset V) :
    G.backdoorCriterionSet {x} {y} Z ↔ G.backdoorCriterion x y Z := by
  simp [backdoorCriterionSet, backdoorCriterion]

end DAG

namespace ADMG

/-- A marked simple path whose first chosen edge has an arrowhead at the head.
Both a backward directed edge and a bidirected edge qualify. -/
def IsBackdoorPath (G : ADMG V) (path : List V) (marks : List Mark) : Prop :=
  G.IsPath path marks ∧ match marks with
    | m :: _ => m.intoLeft = true
    | [] => False

instance (G : ADMG V) (path : List V) (marks : List Mark) :
    Decidable (G.IsBackdoorPath path marks) := by
  unfold IsBackdoorPath
  cases marks <;> infer_instance

/-- Every marked backdoor path from `x` to `y` is m-blocked by `Z`. -/
def backdoorSep (G : ADMG V) (x y : V) (Z : Finset V) : Prop :=
  ∀ path marks, G.IsBackdoorPath path marks → path.head? = some x →
    path.getLast? = some y → G.pathBlocked Z path marks = true

def backdoorSepSet (G : ADMG V) (X Y Z : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, G.backdoorSep x y Z

/-- The backdoor criterion in a mixed graph. Descendants follow directed edges
only, while blocking uses the chosen marks, including bidirected confounding. -/
def backdoorCriterion (G : ADMG V) (x y : V) (Z : Finset V) : Prop :=
  x ≠ y ∧ x ∉ Z ∧ y ∉ Z ∧ Disjoint (G.descendants x) Z ∧ G.backdoorSep x y Z

/-- Set-level backdoor criterion with pairwise disjoint endpoint and adjustment
sets and no adjusted descendant of any treatment. -/
def backdoorCriterionSet (G : ADMG V) (X Y Z : Finset V) : Prop :=
  Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
    (∀ x ∈ X, Disjoint (G.descendants x) Z) ∧ G.backdoorSepSet X Y Z

lemma backdoorSep_of_dSep (G : ADMG V) {x y : V} {Z : Finset V}
    (h : G.dSep x y Z) : G.backdoorSep x y Z :=
  fun path marks hp => h path marks hp.1

lemma not_backdoorSep_of_active_path (G : ADMG V) {x y : V} {Z : Finset V}
    {path : List V} {marks : List Mark} (hp : G.IsBackdoorPath path marks)
    (hx : path.head? = some x) (hy : path.getLast? = some y)
    (ha : G.pathBlocked Z path marks = false) : ¬ G.backdoorSep x y Z := by
  intro h
  have hb := h path marks hp hx hy
  rw [ha] at hb
  contradiction

lemma not_backdoorCriterion_of_descendant (G : ADMG V) {x y z : V} {Z : Finset V}
    (hd : z ∈ G.descendants x) (hz : z ∈ Z) : ¬ G.backdoorCriterion x y Z := by
  intro h
  exact Finset.disjoint_left.mp h.2.2.2.1 hd hz

/-- No backdoor path can start at a treatment with neither parents nor spouses. -/
lemma backdoorSep_of_no_arrowheads (G : ADMG V) (x y : V) (Z : Finset V)
    (hdir : ∀ p, G.directed p x = false)
    (hbid : ∀ p, G.bidirected x p = false) : G.backdoorSep x y Z := by
  intro path marks hp hx _
  rcases path with _ | ⟨a, path⟩
  · simp at hx
  have ha : a = x := Option.some.inj hx
  subst a
  rcases path with _ | ⟨p, rest⟩
  · cases marks with
    | nil => exact False.elim hp.2
    | cons m ms => exact False.elim hp.1.1
  rcases marks with _ | ⟨m, ms⟩
  · exact False.elim hp.2
  have hv : Mark.valid G x p m = true := hp.1.1.1
  cases m with
  | dirFwd => exact False.elim (Bool.noConfusion hp.2)
  | dirBack => simp [Mark.valid, hdir p] at hv
  | bidir => simp [Mark.valid, hbid p] at hv

/-- A direct bidirected edge is an unblockable backdoor path. -/
lemma not_backdoorSep_of_bidirected (G : ADMG V) {x y : V}
    (h : G.bidirected x y = true) (Z : Finset V) : ¬ G.backdoorSep x y Z := by
  have hne : x ≠ y := by
    intro he
    subst y
    rw [G.bid_no_loop] at h
    contradiction
  apply G.not_backdoorSep_of_active_path (path := [x, y]) (marks := [.bidir])
  · exact ⟨⟨⟨h, trivial⟩, by simp [hne]⟩, rfl⟩
  · rfl
  · rfl
  · rfl

/-- Direct bidirected confounding rules out every backdoor adjustment set. -/
lemma not_backdoorCriterion_of_bidirected (G : ADMG V) {x y : V}
    (h : G.bidirected x y = true) (Z : Finset V) : ¬ G.backdoorCriterion x y Z :=
  fun hc => G.not_backdoorSep_of_bidirected h Z hc.2.2.2.2

@[simp] lemma backdoorSepSet_singleton (G : ADMG V) (x y : V) (Z : Finset V) :
    G.backdoorSepSet {x} {y} Z ↔ G.backdoorSep x y Z := by
  simp [backdoorSepSet]

@[simp] lemma backdoorCriterionSet_singleton (G : ADMG V) (x y : V) (Z : Finset V) :
    G.backdoorCriterionSet {x} {y} Z ↔ G.backdoorCriterion x y Z := by
  simp [backdoorCriterionSet, backdoorCriterion]

end ADMG

namespace DAG

/-- Embedding a DAG preserves backdoor paths, including their initial orientation. -/
lemma toADMG_isBackdoorPath_iff (D : DAG V) (P : List V) (M : List ADMG.Mark)
    (hp : D.toADMG.IsPath P M) : D.toADMG.IsBackdoorPath P M ↔ D.IsBackdoorPath P := by
  have hd := D.toADMG_isPath_recover P M hp
  cases P with
  | nil =>
    cases M <;> simp_all [ADMG.IsBackdoorPath, IsBackdoorPath, ADMG.IsPath, ADMG.ValidSteps]
  | cons a P =>
    cases P with
    | nil =>
      cases M <;> simp_all [ADMG.IsBackdoorPath, IsBackdoorPath, ADMG.IsPath, ADMG.ValidSteps]
    | cons b rest =>
      cases M with
      | nil => exact False.elim hp.1
      | cons m ms =>
        have hv : ADMG.Mark.valid D.toADMG a b m = true := hp.1.1
        cases m with
        | dirFwd =>
          have hback := D.no_2cycle hv
          simp [ADMG.IsBackdoorPath, IsBackdoorPath, ADMG.Mark.intoLeft, hp, hd, hback]
        | dirBack =>
          simp [ADMG.IsBackdoorPath, IsBackdoorPath, ADMG.Mark.intoLeft, hp, hd,
            ADMG.Mark.valid] at hv ⊢
          exact hv
        | bidir => simp [ADMG.Mark.valid, toADMG] at hv

@[simp] theorem toADMG_backdoorSep_iff (D : DAG V) (x y : V) (Z : Finset V) :
    D.toADMG.backdoorSep x y Z ↔ D.backdoorSep x y Z := by
  constructor
  · intro h P hp hx hy
    have hm := D.toADMG_isPath P hp.1
    rw [← D.toADMG_pathBlocked Z P (D.toADMGMarks P) hm]
    exact h P (D.toADMGMarks P) ((D.toADMG_isBackdoorPath_iff P _ hm).mpr hp) hx hy
  · intro h P M hp hx hy
    rw [D.toADMG_pathBlocked Z P M hp.1]
    exact h P ((D.toADMG_isBackdoorPath_iff P M hp.1).mp hp) hx hy

@[simp] theorem toADMG_backdoorSepSet_iff (D : DAG V) (X Y Z : Finset V) :
    D.toADMG.backdoorSepSet X Y Z ↔ D.backdoorSepSet X Y Z := by
  simp only [ADMG.backdoorSepSet, backdoorSepSet, toADMG_backdoorSep_iff]

@[simp] theorem toADMG_backdoorCriterion_iff (D : DAG V) (x y : V) (Z : Finset V) :
    D.toADMG.backdoorCriterion x y Z ↔ D.backdoorCriterion x y Z := by
  simp only [ADMG.backdoorCriterion, backdoorCriterion, toADMG_descendants,
    toADMG_backdoorSep_iff]

@[simp] theorem toADMG_backdoorCriterionSet_iff (D : DAG V) (X Y Z : Finset V) :
    D.toADMG.backdoorCriterionSet X Y Z ↔ D.backdoorCriterionSet X Y Z := by
  simp only [ADMG.backdoorCriterionSet, backdoorCriterionSet, toADMG_descendants,
    toADMG_backdoorSepSet_iff]

end DAG
end CausalLib
