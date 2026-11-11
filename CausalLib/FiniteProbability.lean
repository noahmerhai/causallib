import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field

/-! Finite probability in real-valued coordinates. Conditioning is defined by
division; theorems that cancel a conditioning probability require support.
The finite representation can be constructed from Mathlib's `PMF`.
-/

namespace CausalLib

open scoped BigOperators

/-- A normalized, nonnegative probability table on a finite sample space. -/
structure FiniteDistribution (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  total : ∑ ω, weight ω = 1

namespace FiniteDistribution

variable {Ω : Type*} [Fintype Ω]

noncomputable section

def ofPMF (p : PMF Ω) : FiniteDistribution Ω where
  weight ω := (p ω).toReal
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    rw [← ENNReal.toReal_sum (fun ω _ => p.apply_ne_top ω)]
    have hp : ∑ ω, p ω = 1 := by simpa using p.tsum_coe
    rw [hp, ENNReal.toReal_one]

/-- Probability of an event, as a finite sum. -/
def prob (p : FiniteDistribution Ω) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if E ω then p.weight ω else 0

/-- Conditional probability. A zero denominator gives zero; results that use
conditioning substantively state positivity or nonzero-support assumptions. -/
def cond (p : FiniteDistribution Ω) (E C : Ω → Prop) : ℝ :=
  p.prob (fun ω => E ω ∧ C ω) / p.prob C

lemma prob_nonneg (p : FiniteDistribution Ω) (E : Ω → Prop) : 0 ≤ p.prob E := by
  classical
  unfold prob
  exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp [p.nonneg])

lemma prob_congr (p : FiniteDistribution Ω) {E F : Ω → Prop}
    (h : ∀ ω, E ω ↔ F ω) : p.prob E = p.prob F := by
  classical
  unfold prob
  apply Finset.sum_congr rfl
  intro ω _
  simp [h ω]

lemma prob_mono (p : FiniteDistribution Ω) {E F : Ω → Prop}
    (h : ∀ ω, E ω → F ω) : p.prob E ≤ p.prob F := by
  classical
  unfold prob
  apply Finset.sum_le_sum
  intro ω _
  by_cases he : E ω
  · simp [he, h ω he]
  · simp only [he, ↓reduceIte]
    split_ifs <;> simp [p.nonneg]

lemma prob_zero_of_subset (p : FiniteDistribution Ω) {E F : Ω → Prop}
    (h : ∀ ω, E ω → F ω) (hf : p.prob F = 0) : p.prob E = 0 :=
  le_antisymm (hf ▸ p.prob_mono h) (p.prob_nonneg E)

@[simp] lemma prob_true (p : FiniteDistribution Ω) : p.prob (fun _ => True) = 1 := by
  simp [prob, p.total]

@[simp] lemma prob_false (p : FiniteDistribution Ω) : p.prob (fun _ => False) = 0 := by
  simp [prob]

/-- The distribution of a finite-valued random variable. -/
def map (p : FiniteDistribution Ω) {A : Type*} [Fintype A]
    (f : Ω → A) : FiniteDistribution A where
  weight a := p.prob (fun ω => f ω = a)
  nonneg _ := p.prob_nonneg _
  total := by
    classical
    unfold prob
    rw [Finset.sum_comm]
    simpa using p.total

@[simp] theorem prob_map (p : FiniteDistribution Ω) {A : Type*} [Fintype A]
    (f : Ω → A) (E : A → Prop) :
    (p.map f).prob E = p.prob (fun ω => E (f ω)) := by
  classical
  unfold prob map
  change (∑ a, if E a then ∑ ω, if f ω = a then p.weight ω else 0 else 0) = _
  trans ∑ a, ∑ ω, if f ω = a then (if E a then p.weight ω else 0) else 0
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : E a <;> simp [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp

@[simp] theorem cond_map (p : FiniteDistribution Ω) {A : Type*} [Fintype A]
    (f : Ω → A) (E C : A → Prop) :
    (p.map f).cond E C = p.cond (fun ω => E (f ω)) (fun ω => C (f ω)) := by
  simp [cond]

@[ext] theorem ext {p q : FiniteDistribution Ω} (h : ∀ ω, p.weight ω = q.weight ω) :
    p = q := by
  cases p
  cases q
  simp_all only [mk.injEq]
  exact funext h

theorem map_map (p : FiniteDistribution Ω) {A B : Type*} [Fintype A] [Fintype B]
    (f : Ω → A) (g : A → B) : (p.map f).map g = p.map (g ∘ f) := by
  ext b
  exact p.prob_map f (fun a => g a = b)

/-- Partition an event by all values of a finite random variable. -/
lemma prob_partition (p : FiniteDistribution Ω) {C : Type*} [Fintype C]
    (E : Ω → Prop) (Z : Ω → C) :
    ∑ z, p.prob (fun ω => E ω ∧ Z ω = z) = p.prob E := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases he : E ω <;> simp [he]

/-- Division-free conditional independence, valid also on null strata. -/
def CondIndep (p : FiniteDistribution Ω) {A B C : Type*}
    (Y : Ω → A) (T : Ω → B) (Z : Ω → C) : Prop :=
  ∀ y t z,
    p.prob (fun ω => Y ω = y ∧ T ω = t ∧ Z ω = z) * p.prob (fun ω => Z ω = z) =
      p.prob (fun ω => Y ω = y ∧ Z ω = z) * p.prob (fun ω => T ω = t ∧ Z ω = z)

lemma condIndep_const_left (p : FiniteDistribution Ω) {A B C : Type*}
    (a : A) (T : Ω → B) (Z : Ω → C) : p.CondIndep (fun _ => a) T Z := by
  classical
  intro y t z
  by_cases ha : a = y
  · simp only [ha, true_and]
    exact mul_comm _ _
  · simp [prob, ha]

lemma condIndep_const_right (p : FiniteDistribution Ω) {A B C : Type*}
    (a : B) (Y : Ω → A) (Z : Ω → C) : p.CondIndep Y (fun _ => a) Z := by
  classical
  intro y t z
  by_cases ha : a = t
  · simp only [ha, true_and]
  · simp [prob, ha]

/-- The probability-algebra core of adjustment: consistency, conditional
exchangeability, and overlap imply standardization over the covariates. -/
theorem adjustment (p : FiniteDistribution Ω) {A B C : Type*} [Fintype C]
    (Y Ypotential : Ω → A) (T : Ω → B) (Z : Ω → C) (a : B) (y : A)
    (consistency : ∀ ω, T ω = a → Ypotential ω = Y ω)
    (exchangeability : p.CondIndep Ypotential T Z)
    (overlap : ∀ z, p.prob (fun ω => Z ω = z) ≠ 0 →
      p.prob (fun ω => T ω = a ∧ Z ω = z) ≠ 0) :
    p.prob (fun ω => Ypotential ω = y) =
      ∑ z, p.cond (fun ω => Y ω = y) (fun ω => T ω = a ∧ Z ω = z) *
        p.prob (fun ω => Z ω = z) := by
  classical
  rw [← p.prob_partition (fun ω => Ypotential ω = y) Z]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : p.prob (fun ω => Z ω = z) = 0
  · rw [hz, mul_zero]
    exact p.prob_zero_of_subset (fun _ h => h.2) hz
  have ht := overlap z hz
  have hc := exchangeability y a z
  have he : p.prob (fun ω => Ypotential ω = y ∧ T ω = a ∧ Z ω = z) =
      p.prob (fun ω => Y ω = y ∧ (T ω = a ∧ Z ω = z)) := by
    apply p.prob_congr
    intro ω
    constructor
    · rintro ⟨hy, ht, hz⟩
      exact ⟨(consistency ω ht) ▸ hy, ht, hz⟩
    · rintro ⟨hy, ht, hz⟩
      exact ⟨(consistency ω ht).symm ▸ hy, ht, hz⟩
  rw [he] at hc
  unfold cond
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff ht).2
  exact hc.symm

end
end FiniteDistribution
end CausalLib
