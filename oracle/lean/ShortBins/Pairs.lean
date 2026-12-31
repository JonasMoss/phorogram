import ShortBins.Swap
import ClosePair.Mean
import Mathlib.Tactic

/-! # A window with n² w |J| large holds a close pair

Cut the window J in cells of width w and count the ordered pairs in the same cell. The mean is at
least of order n² w |J| and the variance is at most of this order (`pair_var`). So the chance of no
pair is at most of order 1/(n² w |J|) (`no_pair`). -/

open MeasureTheory ProbabilityTheory Set Finset
noncomputable section
namespace OracleCount.ShortBins
open GeneralPilot SharpRisk ClosePair

variable {n m : ℕ} {f g : ℝ → ℝ} {α w F c₀ : ℝ}

/-- The cell c of the window that starts at α. -/
def cell (α w : ℝ) (c : ℕ) : Set ℝ := Set.Ico (α + c*w) (α + (c+1)*w)

theorem cell_meas (α w : ℝ) (c : ℕ) : MeasurableSet (cell α w c) := measurableSet_Ico

/-- 1 if x and y are in the same cell. -/
def same (α w : ℝ) (m : ℕ) (x y : ℝ) : ℝ :=
  ∑ c ∈ range m, (cell α w c).indicator 1 x * (cell α w c).indicator 1 y

theorem ind_cases (s : Set ℝ) (x : ℝ) : s.indicator (1 : ℝ → ℝ) x = 0 ∨ s.indicator (1 : ℝ → ℝ) x = 1 := by
  by_cases h : x ∈ s <;> simp [h]

theorem ind_nonneg (s : Set ℝ) (x : ℝ) : 0 ≤ s.indicator (1 : ℝ → ℝ) x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

@[fun_prop] theorem ind_meas (α w : ℝ) (c : ℕ) : Measurable ((cell α w c).indicator (1 : ℝ → ℝ)) :=
  measurable_one.indicator (cell_meas α w c)

theorem same_nonneg (x y : ℝ) : 0 ≤ same α w m x y :=
  sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)

theorem same_comm (x y : ℝ) : same α w m x y = same α w m y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

/-- The window. -/
def window (α w : ℝ) (m : ℕ) : Set ℝ := Set.Ico α (α + m*w)

theorem same_pos (hw : 0 < w) {x y : ℝ} (h : same α w m x y ≠ 0) :
    x ∈ window α w m ∧ y ∈ window α w m ∧ |x-y| < w := by
  obtain ⟨c, hc, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  have hx := mem_of_indicator_ne_zero (left_ne_zero_of_mul h1)
  have hy := mem_of_indicator_ne_zero (right_ne_zero_of_mul h1)
  have hc : (c:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hc
  have h2 : ((c:ℝ)+1)*w ≤ m*w := by gcongr
  have h3 : 0 ≤ (c:ℝ)*w := by positivity
  have e : α + ((c:ℝ)+1)*w = α + c*w + w := by ring
  obtain ⟨a1, a2⟩ := hx
  obtain ⟨b1, b2⟩ := hy
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by rw [abs_lt]; constructor <;> linarith⟩

theorem same_le_one (hw : 0 < w) (x y : ℝ) : same α w m x y ≤ 1 := by
  by_cases h : ∃ c ∈ range m, x ∈ cell α w c
  · obtain ⟨c, hc, hx⟩ := h
    rw [same, sum_eq_single_of_mem c hc]
    · rcases ind_cases (cell α w c) x with h1 | h1 <;> rcases ind_cases (cell α w c) y with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    · intro d _ hd
      rw [indicator_of_notMem, zero_mul]
      intro hx'
      refine hd ?_
      have h1 : (d:ℝ) < c+1 := by
        have := hx'.1.trans_lt hx.2
        exact lt_of_mul_lt_mul_right (by linarith) hw.le
      have h2 : (c:ℝ) < d+1 := by
        have := hx.1.trans_lt hx'.2
        exact lt_of_mul_lt_mul_right (by linarith) hw.le
      have h1 : d < c+1 := by exact_mod_cast h1
      have h2 : c < d+1 := by exact_mod_cast h2
      omega
  · push Not at h
    rw [same, sum_eq_zero fun c hc => by rw [indicator_of_notMem (h c hc), zero_mul]]
    norm_num

theorem same_le (hw : 0 < w) (x y : ℝ) :
    same α w m x y ≤ (window α w m).indicator 1 x * near w (x-y) := by
  by_cases h : same α w m x y = 0
  · rw [h]; exact mul_nonneg (ind_nonneg _ _) (near_nonneg _ _)
  · obtain ⟨h1, -, h2⟩ := same_pos hw h
    rw [indicator_of_mem h1, near, ite_eq_left h2]
    simpa using same_le_one hw x y

@[fun_prop] theorem same_meas : Measurable fun z : ℝ × ℝ => same α w m z.1 z.2 := by
  unfold same; fun_prop

/-- Ordered pairs in the same cell. -/
def count (α w : ℝ) (m : ℕ) (X : Fin n → ℝ) : ℝ := ∑ i, ∑ j ∈ univ.erase i, same α w m (X i) (X j)

/-- The pairs with the observation k. -/
def with_ (α w : ℝ) (m : ℕ) (k : Fin n) (X : Fin n → ℝ) : ℝ := ∑ j ∈ univ.erase k, same α w m (X k) (X j)

theorem same_meas' (i j : Fin n) : Measurable fun X : Fin n → ℝ => same α w m (X i) (X j) :=
  same_meas.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

theorem with_meas (k : Fin n) : Measurable (with_ (n := n) α w m k) :=
  Finset.measurable_sum _ fun _ _ => same_meas' _ _

theorem count_meas : Measurable (count (n := n) α w m) :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ => same_meas' _ _

theorem count_step (k : Fin n) (X : Fin n → ℝ) : count α w m X = 2*with_ α w m k X +
    ∑ i ∈ univ.erase k, ∑ j ∈ (univ.erase i).erase k, same α w m (X i) (X j) := by
  have h (i) (hi : i ∈ univ.erase k) : ∑ j ∈ univ.erase i, same α w m (X i) (X j) =
      same α w m (X k) (X i) + ∑ j ∈ (univ.erase i).erase k, same α w m (X i) (X j) := by
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨(ne_of_mem_erase hi).symm, mem_univ k⟩), same_comm]
  rw [count, ← add_sum_erase _ _ (mem_univ k), sum_congr rfl h, sum_add_distrib]
  unfold with_; ring

theorem count_change (k : Fin n) (X : Fin n → ℝ) (y : ℝ) :
    count α w m (Function.update X k y) - count α w m X ≤ 2*with_ α w m k (Function.update X k y) := by
  rw [count_step k, count_step k X]
  have h : ∑ i ∈ univ.erase k, ∑ j ∈ (univ.erase i).erase k,
      same α w m (Function.update X k y i) (Function.update X k y j) =
      ∑ i ∈ univ.erase k, ∑ j ∈ (univ.erase i).erase k, same α w m (X i) (X j) :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_erase hi), Function.update_of_ne (ne_of_mem_erase hj)]
  have : 0 ≤ with_ α w m k X := sum_nonneg fun _ _ => same_nonneg _ _
  linarith

end OracleCount.ShortBins
