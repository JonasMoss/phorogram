module

public import FixedBin.Gap
public import FixedBin.Density
import Mathlib.Tactic

/-! The two centers in the probability clock, as in oracle/note/fixed-bin/README.md,
“Proof order and local tools”. The lower margin only holds relative to a nearest
center. The upper margin holds relative to either center, even across the midpoint. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

/-- The derivative of the least-squares score in its mass argument at the true mass. -/
def slope (t : ℝ) := -P (2*t-1)/2

/-- Choose the smaller center at the midpoint. -/
def near (t : ℝ) := if t ≤ 21/40 then first else second

def order (s : ℝ) : ℕ := if s = first then 4 else 2

theorem near_cases (t : ℝ) : near t = first ∨ near t = second := by
  unfold near
  split <;> simp

theorem center_mem {s : ℝ} (hs : s = first ∨ s = second) : s ∈ cuts := by
  rcases hs with rfl | rfl <;> norm_num [cuts, first, second]

theorem center_score {s : ℝ} (hs : s = first ∨ s = second) : M s = 65/64 := by
  have hm := center_mem hs
  exact (score_eq_iff (by linarith [hm.1]) (by linarith [hm.2])).mpr hs

theorem cuts_unit {t : ℝ} (ht : t ∈ cuts) : t ∈ Icc (0:ℝ) 1 := by
  constructor <;> linarith [ht.1, ht.2]

theorem F_mem {t : ℝ} (ht : t ∈ cuts) : F t ∈ Icc (0:ℝ) 1 := by
  have hu := cuts_unit ht
  constructor
  · simpa using F_strictMonoOn.monotoneOn (left_mem_Icc.mpr zero_le_one) hu hu.1
  · simpa using F_strictMonoOn.monotoneOn hu (right_mem_Icc.mpr zero_le_one) hu.2

theorem slope_bounds {t : ℝ} (ht : t ∈ cuts) : -2 ≤ slope t ∧ slope t ≤ -(1/4) := by
  obtain ⟨hc, hc', hd, hd'⟩ := coeff_bounds
  have hy : |2*t-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [ht.1, ht.2])
  have hs : |d*(2*t-1)| ≤ d := by
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le hy
  have h : 0 ≤ c + d*(2*t-1) ∧ c + d*(2*t-1) ≤ 1 := by
    constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2]
  have hb (n : ℕ) : (2*t-1)^n ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hy
  have hp := (mul_le_of_le_one_left h.1 (hb 4)).trans h.2
  have hn := mul_nonneg (show 0 ≤ (2*t-1)^4 by positivity) h.1
  unfold slope P
  constructor <;> linarith [hb 2, sq_nonneg (2*t-1)]

theorem slope_lip : ∃ L > (0:ℝ), ∀ s ∈ cuts, ∀ t ∈ cuts,
    |slope t - slope s| ≤ L * |F t - F s| := by
  have hd : ContDiff ℝ 1 slope := by unfold slope P; fun_prop
  obtain ⟨K, hK⟩ := hd.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (1/10 : ℝ) (9/10)) isCompact_Icc
  refine ⟨2*(K:ℝ)+1, by positivity, fun s hs t ht => ?_⟩
  have h := hK.dist_le_mul t ht s hs
  rw [Real.dist_eq, Real.dist_eq] at h
  have hl : |t-s| ≤ 2*|F t-F s| := by linarith [(F_sub_bounds (cuts_unit hs) (cuts_unit ht)).1]
  calc
    _ ≤ (K:ℝ) * |t-s| := h
    _ ≤ (K:ℝ) * (2 * |F t-F s|) := by gcongr
    _ ≤ _ := by linarith [abs_nonneg (F t-F s)]

private theorem gap_abs {t : ℝ} (ht : t ∈ cuts) :
    1/25 * |t-first|^4 * |t-second|^2 ≤ 65/64 - M t ∧
    65/64 - M t ≤ 5/4 * |t-first|^4 * |t-second|^2 := by
  rw [sq_abs, ← abs_pow, abs_of_nonneg (show 0 ≤ (t-first)^4 by positivity)]
  exact gap_bounds_of_interior (by linarith [ht.1]) (by linarith [ht.2])

theorem lower_gap {t : ℝ} (ht : t ∈ cuts) :
    (1/10000000000 : ℝ) * |F t - F (near t)|^(order (near t)) ≤ 65/64 - M t := by
  refine le_trans ?_ (gap_abs ht).1
  have h := (F_sub_bounds (cuts_unit (center_mem (near_cases t))) (cuts_unit ht)).2
  unfold near at h ⊢
  by_cases he : t ≤ 21/40
  · simp only [he, ↓reduceIte] at h ⊢
    have hb : 1/40 ≤ |t-second| := by
      unfold second
      linarith [neg_le_abs (t-11/20)]
    simp only [order, ↓reduceIte]
    calc
      _ ≤ 1/10000000000 * (3*|t-first|/2)^4 := by gcongr
      _ ≤ 1/25 * |t-first|^4 * (1/40)^2 := by linarith [show 0 ≤ |t-first|^4 by positivity]
      _ ≤ _ := by gcongr
  · simp only [he, ↓reduceIte] at h ⊢
    have hb : 1/40 ≤ |t-first| := by
      unfold first
      linarith [le_abs_self (t-1/2)]
    simp only [order, show second ≠ first by norm_num [first, second], ↓reduceIte]
    calc
      _ ≤ 1/10000000000 * (3*|t-second|/2)^2 := by gcongr
      _ ≤ 1/25 * (1/40)^4 * |t-second|^2 := by linarith [sq_nonneg |t-second|]
      _ ≤ _ := by gcongr

theorem upper_gap {s t : ℝ} (hs : s = first ∨ s = second) (ht : t ∈ cuts) :
    65/64 - M t ≤ 100 * |F t - F s|^(order s) := by
  refine (gap_abs ht).2.trans ?_
  have h : |t-s| ≤ 2*|F t-F s| := by
    linarith [(F_sub_bounds (cuts_unit (center_mem hs)) (cuts_unit ht)).1]
  rcases hs with rfl | rfl
  · have hb : |t-second| ≤ 1 := by
      unfold second
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    simp only [order, ↓reduceIte]
    calc
      _ ≤ 5/4 * (2*|F t-F first|)^4 * 1^2 := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ |F t-F first|^4 by positivity]
  · have hb : |t-first| ≤ 1 := by
      unfold first
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    simp only [order, show second ≠ first by norm_num [first, second], ↓reduceIte]
    calc
      _ ≤ 5/4 * 1^4 * (2*|F t-F second|)^2 := by gcongr
      _ ≤ _ := by linarith [sq_nonneg |F t-F second|]

theorem trial {s u : ℝ} (hs : s = first ∨ s = second) (hu : u ∈ Icc (0:ℝ) (1/10)) :
    ∃ t ∈ cuts, F t = F s + u := by
  have h := center_mem hs
  have hs' : s ≤ 11/20 := by rcases hs with rfl | rfl <;> norm_num [first, second]
  have hr : 9/10 ∈ Icc (0:ℝ) 1 := by norm_num
  have hl := (F_sub_bounds (cuts_unit h) hr).1
  rw [abs_of_nonneg (sub_nonneg.mpr h.2),
    abs_of_nonneg (sub_nonneg.mpr (F_strictMonoOn.monotoneOn (cuts_unit h) hr h.2))] at hl
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc h.2 continuous_F.continuousOn
    (show F s + u ∈ Icc (F s) (F (9/10)) from ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  exact ⟨t, ⟨h.1.trans ht.1, ht.2⟩, he⟩

end OracleCount.FixedBin
