module

public import TameBins.SparseDetChart
public import LineUpper.Replace
import Mathlib.Tactic

/-!
# The sparse law, deterministic part: costs of bins and replacements

`cost V X a b` is `n²` times `binValue`. If a part of a near fit between two knots is replaced by
other bins, then the sum of the costs decreases by at most `q = n² τ` (`Near.best`). The old bins
need not cover the interval.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Det
open OracleCount (Bins LineFit binValue sampleMass sampleMass_card IsKnot insideBins Patch)

variable {n : ℕ} {X : Fin n → ℝ} {V f : ℝ → ℝ} {D : Set ℝ} {P C : Bins}
  {a b c l r w x y q τ r₀ : ℝ}

/-- The number of observations in `[a, b)`. -/
def obs (X : Fin n → ℝ) (a b : ℝ) : ℕ := (Finset.univ.filter fun i => X i ∈ Ico a b).card

/-- `n²` times the part of the loss of the bin `[a, b)`. -/
def cost (V : ℝ → ℝ) (X : Fin n → ℝ) (a b : ℝ) : ℝ :=
  obs X a b * (obs X a b - 2 * (V b - V a)) / (b - a)

theorem obs_pos : 1 ≤ obs X a b ↔ ∃ i, X i ∈ Ico a b := by
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, obs, Finset.card_pos]
  simp [Finset.Nonempty]

theorem obs_le (X : Fin n → ℝ) (a b : ℝ) : obs X a b ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

theorem obs_mono (h : ∀ i, X i ∈ Ico a b → X i ∈ Ico x y) : obs X a b ≤ obs X x y :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact h i hi

theorem obs_congr (h : ∀ i, X i ∈ Ico a b ↔ X i ∈ Ico x y) : obs X a b = obs X x y :=
  le_antisymm (obs_mono fun i => (h i).1) (obs_mono fun i => (h i).2)

theorem obs_eq (hn : 1 ≤ n) (X : Fin n → ℝ) (a b : ℝ) : n * sampleMass X a b = obs X a b := by
  have : (n : ℝ) ≠ 0 := by positivity
  rw [sampleMass_card, obs]; field_simp

theorem obs_split (hab : a ≤ b) (hbc : b ≤ c) : obs X a b + obs X b c = obs X a c := by
  rw [obs, obs, obs, ← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ico]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans_le hbc⟩
      · exact ⟨hab.trans h.1, h.2⟩
    · intro h
      rcases lt_or_ge (X i) b with h1 | h1
      · exact .inl ⟨h.1, h1⟩
      · exact .inr ⟨h1, h.2⟩
  · refine Finset.disjoint_filter.2 fun i _ h1 h2 => ?_
    exact h1.2.not_ge h2.1

theorem cost_empty (h : obs X a b = 0) : cost V X a b = 0 := by simp [cost, h]

/-- A bin with at least twice as many observations as mass does not lower the loss. -/
theorem cost_nonneg (hab : a < b) (h : 1 ≤ obs X a b → 2 * (V b - V a) ≤ 1) :
    0 ≤ cost V X a b := by
  rcases Nat.eq_zero_or_pos (obs X a b) with h0 | h0
  · rw [cost_empty h0]
  · have h1 : (1 : ℝ) ≤ obs X a b := by exact_mod_cast h0
    exact div_nonneg (mul_nonneg (by positivity) (by linarith [h h0])) (sub_pos.2 hab).le

theorem cost_eq (hn : 1 ≤ n) (hf : Integrable f) (X : Fin n → ℝ) (hab : a ≤ b) :
    (n : ℝ) ^ 2 * binValue f X a b = cost (place f n r₀) X a b := by
  have h1 : place f n r₀ b - place f n r₀ a = n * ∫ s in Ico a b, f s := by
    rw [place, place, ← mul_sub, intervalIntegral.integral_interval_sub_left
      hf.intervalIntegrable hf.intervalIntegrable, intervalIntegral.integral_of_le hab,
      integral_Ico_eq_integral_Ioc]
  rw [cost, h1, ← obs_eq hn, binValue, ← mul_div_assoc]
  congr 1; ring

/-! ### Near fits -/

/-- A fit with a loss within `q / n²` of the least one, seen on the scale `V`. -/
structure Near (V : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) (q : ℝ) (P : Bins) : Prop where
  fit : LineFit X P
  dom : ∀ e ∈ P, e.1 ∈ D ∧ e.2 ∈ D
  best : ∀ a b C, a ∈ D → b ∈ D → IsKnot P a → IsKnot P b → Patch (fun _ => True) a b C →
    ∑ e ∈ insideBins P a b, cost V X e.1 e.2 ≤ ∑ e ∈ C, cost V X e.1 e.2 + q

theorem near_of (hf : Integrable f) (hn : 1 ≤ n) (hD : D.OrdConnected) (h : NearD D f X τ P) :
    Near (place f n r₀) D X (n ^ 2 * τ) P := by
  refine ⟨h.1.1, h.1.2, fun a b C ha hb hka hkb hC => ?_⟩
  obtain ⟨hfit, hdis⟩ := h.1.swap hD ha hb hka hkb hC
  have h1 := h.2 _ hfit
  have hs : ∑ e ∈ P, binValue f X e.1 e.2 = ∑ e ∈ P \ insideBins P a b, binValue f X e.1 e.2 +
      ∑ e ∈ insideBins P a b, binValue f X e.1 e.2 :=
    (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
  rw [Finset.sum_union hdis, hs] at h1
  have e1 : ∑ e ∈ insideBins P a b, cost (place f n r₀) X e.1 e.2 =
      n ^ 2 * ∑ e ∈ insideBins P a b, binValue f X e.1 e.2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he =>
      (cost_eq hn hf X (h.1.1.proper e (Finset.mem_filter.1 he).1).le).symm
  have e2 : ∑ e ∈ C, cost (place f n r₀) X e.1 e.2 = n ^ 2 * ∑ e ∈ C, binValue f X e.1 e.2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he => (cost_eq hn hf X (hC.proper e he).2.1.le).symm
  rw [e1, e2, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem patch_one (h : a < b) : Patch (fun _ => True) a b {(a, b)} := by
  refine ⟨?_, by simp, ?_, fun t ht => ⟨_, Finset.mem_singleton_self _, ht⟩⟩
  · intro e he; rw [Finset.mem_singleton.1 he]; exact ⟨le_rfl, h, le_rfl⟩
  · intro e he g hg
    exact .inl ((Finset.mem_singleton.1 he).trans (Finset.mem_singleton.1 hg).symm)

namespace Near

variable (h : Near V D X q P)
include h

theorem best_one (ha : a ∈ D) (hb : b ∈ D) (hka : IsKnot P a) (hkb : IsKnot P b) (hab : a < b) :
    ∑ e ∈ insideBins P a b, cost V X e.1 e.2 ≤ cost V X a b + q := by
  simpa using h.best a b _ ha hb hka hkb (patch_one hab)

theorem best_two (ha : a ∈ D) (hb : b ∈ D) (hka : IsKnot P a) (hkb : IsKnot P b) (hax : a < x)
    (hxb : x < b) :
    ∑ e ∈ insideBins P a b, cost V X e.1 e.2 ≤ cost V X a x + cost V X x b + q := by
  have h1 := h.best a b _ ha hb hka hkb ((patch_one hax).append (patch_one hxb) hax.le hxb.le)
  rwa [Finset.sum_union ((patch_one hax).disjoint (patch_one hxb)), Finset.sum_singleton,
    Finset.sum_singleton] at h1

theorem best_three (ha : a ∈ D) (hb : b ∈ D) (hka : IsKnot P a) (hkb : IsKnot P b) (hax : a < x)
    (hxy : x < y) (hyb : y < b) :
    ∑ e ∈ insideBins P a b, cost V X e.1 e.2 ≤
      cost V X a x + cost V X x y + cost V X y b + q := by
  have h2 := (patch_one hax).append (patch_one hxy) hax.le hxy.le
  have h1 := h.best a b _ ha hb hka hkb (h2.append (patch_one hyb) (hax.trans hxy).le hyb.le)
  rwa [Finset.sum_union (h2.disjoint (patch_one hyb)),
    Finset.sum_union ((patch_one hax).disjoint (patch_one hxy)), Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_singleton] at h1

/-- The bin `[l, r)` is the only one inside of `[l, r)`. -/
theorem inside_self (hlr : (l, r) ∈ P) :
    ∑ e ∈ insideBins P l r, cost V X e.1 e.2 = cost V X l r := by
  have : insideBins P l r = {(l, r)} := by
    ext e
    simp only [insideBins, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, h1, h2⟩
      have h3 := h.fit.proper e he
      rcases h.fit.sep e he _ hlr with h4 | h4 | h4
      · exact h4
      · dsimp only at h4; linarith
      · dsimp only at h4; linarith
    · rintro rfl; exact ⟨hlr, le_rfl, le_rfl⟩
  rw [this, Finset.sum_singleton]

end Near

/-! ### The first occupied bin after a knot -/

/-- `[l, r)` is the first occupied bin of `P` that starts at or after `a`. -/
structure First (X : Fin n → ℝ) (P : Bins) (a l r : ℝ) : Prop where
  mem : (l, r) ∈ P
  le : a ≤ l
  pos : 1 ≤ obs X l r
  empty : ∀ i, a ≤ X i → l ≤ X i

theorem First.obs_eq (h : First X P a l r) (x : ℝ) : obs X a x = obs X l x :=
  obs_congr fun i => ⟨fun hi => ⟨h.empty i hi.1, hi.2⟩, fun hi => ⟨h.le.trans hi.1, hi.2⟩⟩

theorem First.lt (h : First X P a l r) : l < r := by
  obtain ⟨i, hi⟩ := obs_pos.1 h.pos; exact hi.1.trans_lt hi.2

/-- If there is an observation at or after the knot `a`, there is a first occupied bin. -/
theorem exists_first (h : LineFit X P) (ha : IsKnot P a) {i : Fin n} (hi : a ≤ X i) :
    ∃ l r, First X P a l r := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => a ≤ X i) X
    ⟨i, by simpa using hi⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  obtain ⟨⟨l, r⟩, he, h1⟩ := h.covers j
  refine ⟨l, r, he, not_lt.1 fun h2 => ?_, obs_pos.2 ⟨j, h1⟩, fun k hk => h1.1.trans (hmin k hk)⟩
  exact (h1.2.trans_le (ha _ he h2)).not_ge hj

/-- Up to the end of the first occupied bin, this bin has all the cost. -/
theorem First.inside (h : First X P a l r) (hP : Near V D X q P) :
    ∑ e ∈ insideBins P a r, cost V X e.1 e.2 = cost V X l r := by
  have hm : (l, r) ∈ insideBins P a r := Finset.mem_filter.2 ⟨h.mem, h.le, le_rfl⟩
  refine Finset.sum_eq_single_of_mem (l, r) hm fun e he hne => cost_empty ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 he
  have h4 := hP.fit.proper e h1
  by_contra h5
  obtain ⟨i, hi⟩ := obs_pos.1 (Nat.one_le_iff_ne_zero.2 h5)
  have h6 := h.empty i (h2.trans hi.1)
  rcases hP.fit.sep e h1 _ h.mem with h7 | h7 | h7
  · exact hne h7
  · exact (hi.2.trans_le h7).not_ge h6
  · dsimp only at h7; linarith

end TameBins.Sparse.Det
