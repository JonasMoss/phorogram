import ShortBins.Ceiling
import CountCurve.Cells
import Mathlib.Tactic

/-! # The long bins

The squared error of all bins longer than β is at most a random variable with mean of order
1/(nβ), for all partitions at once (`long_mean`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open GeneralPilot SharpRisk CountCurve

variable {n m : ℕ} {f g : ℝ → ℝ} {w β r a b : ℝ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)} {M : ℕ → ℝ}

/-- The point of the cell j next to t. -/
def cut (r : ℝ) (j : ℕ) (t : ℝ) : ℝ := max (j*r) (min t ((j+1)*r))

theorem cut_sum (φ : ℝ → ℝ) (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ∑ j ∈ Finset.range k, (φ (cut r j t) - φ (j*r)) = φ (min t (k*r)) - φ 0 := by
  induction k with
  | zero => simp [min_eq_right ht]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    unfold cut
    have h1 : (k:ℝ)*r ≤ (k+1)*r := by nlinarith
    rcases le_total t (k*r) with h | h
    · rw [min_eq_left h, min_eq_left (h.trans h1), max_eq_left h]; ring
    · rw [min_eq_right h, max_eq_right (le_min h h1)]; ring

theorem cut_err (hr : 0 < r) (hm : m*r = 1) (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) :
    massErr f X a b = ∑ j ∈ Finset.range m, (gap f X (cut r j b) - gap f X (cut r j a)) := by
  have h2 := cut_sum (gap f X) hr (h0.trans hab) m
  have h3 := cut_sum (gap f X) hr h0 m
  rw [hm, min_eq_left h1] at h2
  rw [hm, min_eq_left (hab.trans h1)] at h3
  rw [err_eq hab]
  have : ∑ j ∈ Finset.range m, (gap f X (cut r j b) - gap f X (cut r j a)) =
      ∑ j ∈ Finset.range m, (gap f X (cut r j b) - gap f X (j*r)) -
      ∑ j ∈ Finset.range m, (gap f X (cut r j a) - gap f X (j*r)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, h2, h3]; ring

/-- The bin meets the cell j. -/
def Hit (r : ℝ) (j : ℕ) (e : ℝ × ℝ) : Prop := j*r < e.2 ∧ e.1 < (j+1)*r

open Classical in
theorem long_bin (hβ : 0 < β) (hβr : β ≤ r) (hm : m*r = 1) (hM : CellBound f X m r M)
    (h0 : 0 ≤ a) (hab : β < b - a) (h1 : b ≤ 1) : noise f X (a, b) ≤
      3/β*∑ j ∈ Finset.range m, M j^2*(if Hit r j (a, b) then 1 else 0) := by
  have hr : 0 < r := hβ.trans_le hβr
  have hh : 0 < b - a := hβ.trans hab
  let H := (Finset.range m).filter fun j => Hit r j (a, b)
  have hmono (j : ℕ) {s t : ℝ} (h : s ≤ t) : cut r j s ≤ cut r j t :=
    max_le_max le_rfl (min_le_min h le_rfl)
  have e1 : massErr f X a b = ∑ j ∈ H, (gap f X (cut r j b) - gap f X (cut r j a)) := by
    rw [cut_err hr hm h0 (by linarith) h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · have h2 : (j:ℝ)*r ≤ (j+1)*r := by nlinarith
      unfold Hit at h
      rw [not_and_or, not_lt, not_lt] at h
      unfold cut
      rcases h with h | h
      · simp only at h
        rw [min_eq_left (h.trans h2), max_eq_left h, min_eq_left (by linarith), max_eq_left (by linarith), sub_self]
      · simp only at h
        rw [min_eq_right h, min_eq_right (by linarith), sub_self]
  have h2 : massErr f X a b^2 ≤ H.card*∑ j ∈ H, M j^2 := by
    rw [e1]
    refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have h3 := hM j hj' (cut r j a) (cut r j b) (le_max_left _ _) (hmono j (by linarith))
      (max_le (by nlinarith) (min_le_right _ _))
    rw [err_eq (hmono j (by linarith))] at h3
    exact sq_le_sq' (abs_le.mp h3).1 (abs_le.mp h3).2
  have h3 : (H.card:ℝ)*β ≤ 3*(b-a) := by
    have hs : H ⊆ Finset.Ico ⌊a/r⌋₊ ⌈b/r⌉₊ := fun j hj => by
      obtain ⟨-, h4, h5⟩ := Finset.mem_filter.mp hj
      simp only at h4 h5
      rw [Finset.mem_Ico]
      constructor
      · have : a/r < (j+1:ℕ) := by rw [div_lt_iff₀ hr]; push_cast; exact h5
        exact Nat.lt_succ_iff.mp ((Nat.floor_lt (div_nonneg h0 hr.le)).mpr this)
      · exact Nat.lt_ceil.mpr (by rwa [lt_div_iff₀ hr])
    have h4 := Finset.card_le_card hs
    rw [Nat.card_Ico] at h4
    have h5 := Nat.lt_floor_add_one (a/r)
    have h6 := Nat.ceil_lt_add_one (show 0 ≤ b/r by exact div_nonneg (by linarith) hr.le)
    have h7 : (H.card:ℝ) ≤ (⌈b/r⌉₊:ℝ) - ⌊a/r⌋₊ := by
      have h8 : ⌊a/r⌋₊ ≤ ⌈b/r⌉₊ := by
        have : a/r ≤ b/r := by gcongr; linarith
        exact (Nat.floor_le_floor this).trans (Nat.floor_le_ceil _)
      rw [← Nat.cast_sub h8]; exact_mod_cast h4
    have h8 : (b-a)/r ≤ (b-a)/β := by gcongr
    have h9 : 1 < (b-a)/β := by rwa [lt_div_iff₀ hβ, one_mul]
    have e2 : b/r - a/r = (b-a)/r := by ring
    have h10 : (H.card:ℝ) ≤ 3*((b-a)/β) := by linarith
    calc _ ≤ 3*((b-a)/β)*β := by gcongr
      _ = _ := by field_simp
  have e3 : ∑ j ∈ Finset.range m, M j^2*(if Hit r j (a, b) then 1 else 0) = ∑ j ∈ H, M j^2 := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  rw [e3]
  have hS : 0 ≤ ∑ j ∈ H, M j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [noise]
  rw [div_le_iff₀ hh]
  refine h2.trans ?_
  have : (H.card:ℝ) ≤ 3/β*(b-a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]; exact h3
  calc _ ≤ 3/β*(b-a)*∑ j ∈ H, M j^2 := by gcongr
    _ = _ := by ring

/-- A long bin that meets the cell takes a stretch of length β next to it. -/
def spread (r β : ℝ) (j : ℕ) (t : ℝ) : ℝ := max (j*r-β) (min t ((j+1)*r+β))

open Classical in
theorem hit_le (hβ : 0 < β) (hr : 0 < r) (j : ℕ) (hab : a ≤ b) :
    (if β < b - a then (if Hit r j (a, b) then (1:ℝ) else 0) else 0) ≤
      (spread r β j b - spread r β j a)/β := by
  have h0 : 0 ≤ (spread r β j b - spread r β j a)/β :=
    div_nonneg (sub_nonneg.mpr (max_le_max le_rfl (min_le_min hab le_rfl))) hβ.le
  split_ifs with h1 h2
  · obtain ⟨h2, h3⟩ := h2
    simp only at h2 h3
    rw [le_div_iff₀ hβ, one_mul]
    have e1 : min a (((j:ℝ)+1)*r+β) = a := min_eq_left (by linarith)
    unfold spread
    rw [e1]
    have h4 : (j:ℝ)*r ≤ (j+1)*r := by nlinarith
    rcases le_total a (j*r-β) with h | h
    · rw [max_eq_left h]
      have : (j:ℝ)*r ≤ min b ((j+1)*r+β) := le_min h2.le (by linarith)
      linarith [le_max_right ((j:ℝ)*r-β) (min b ((j+1)*r+β))]
    · rw [max_eq_right h]
      have : a+β ≤ min b ((j+1)*r+β) := le_min (by linarith) (by linarith)
      linarith [le_max_right ((j:ℝ)*r-β) (min b ((j+1)*r+β))]
  · exact h0
  · exact h0

open Classical in
theorem Chain.long_le (h : Chain w a b l) (hw : 0 ≤ w) (hβ : 0 < β) (hβr : β ≤ r) (hm : m*r = 1)
    (hM : CellBound f X m r M) (h0 : 0 ≤ a) (h1 : b ≤ 1) : total (long β f X) l ≤
      3/β*∑ j ∈ Finset.range m, M j^2*((spread r β j b - spread r β j a)/β) := by
  induction h with
  | nil a => simp
  | @cons a s b l h t ih =>
    have hs := t.le hw
    have ih := ih (by linarith) h1
    have key : long β f X (a, s) ≤
        3/β*∑ j ∈ Finset.range m, M j^2*((spread r β j s - spread r β j a)/β) := by
      have h2 : long β f X (a, s) ≤ 3/β*∑ j ∈ Finset.range m,
          M j^2*(if β < s - a then (if Hit r j (a, s) then (1:ℝ) else 0) else 0) := by
        unfold long
        split_ifs with h3
        · exact long_bin hβ hβr hm hM h0 h3 (hs.trans h1)
        · simp
      refine h2.trans ?_
      gcongr with j _
      exact hit_le hβ (hβ.trans_le hβr) j (by linarith)
    rw [total_cons]
    have e : ∑ j ∈ Finset.range m, M j^2*((spread r β j b - spread r β j a)/β) =
        ∑ j ∈ Finset.range m, M j^2*((spread r β j s - spread r β j a)/β) +
        ∑ j ∈ Finset.range m, M j^2*((spread r β j b - spread r β j s)/β) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e, mul_add]; linarith

theorem Chain.long_sum (h : Chain w 0 1 l) (hw : 0 ≤ w) (hβ : 0 < β) (hβr : β ≤ r) (hr2 : r ≤ 2*β)
    (hm : m*r = 1) (hM : CellBound f X m r M) :
    total (long β f X) l ≤ 12*((∑ j ∈ Finset.range m, M j^2)/β) := by
  refine (h.long_le hw hβ hβr hm hM le_rfl le_rfl).trans ?_
  have h1 (j : ℕ) : (spread r β j 1 - spread r β j 0)/β ≤ 4 := by
    rw [div_le_iff₀ hβ]
    have h2 : spread r β j 1 ≤ (j+1)*r+β :=
      max_le (by nlinarith) (min_le_right _ _)
    have h3 : j*r-β ≤ spread r β j 0 := le_max_left _ _
    linarith
  calc _ ≤ 3/β*∑ j ∈ Finset.range m, M j^2*4 := by gcongr with j _; exact h1 j
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- **The squared error of all long bins.** -/
theorem long_mean (hD : Dens f g) : ∃ C > 0, ∃ β₀ > 0, ∀ (n : ℕ), 2 ≤ n → ∀ β : ℝ, 0 < β → β ≤ β₀ →
    1 ≤ n*β → ∃ Z : (Fin n → ℝ) → ℝ, Measurable Z ∧ (∀ X, 0 ≤ Z X) ∧
      Integrable Z (sampleLaw f n) ∧ ∫ X, Z X ∂sampleLaw f n ≤ C/(n*β) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ (w : ℝ) (l : List (ℝ × ℝ)), 0 < w → Chain w 0 1 l →
        total (long β f X) l ≤ Z X := by
  have := hD.prob
  obtain ⟨D, hD0, w₀, hw₀, H⟩ := CountCurve.cells hD
  refine ⟨12*√D, by positivity, min w₀ (1/2), by positivity, fun n hn β hβ hβ0 hnβ => ?_⟩
  have hβ2 : β ≤ 1/2 := hβ0.trans (min_le_right _ _)
  -- a whole number of cells
  let m := ⌊1/β⌋₊
  have h1 : (2:ℝ) ≤ 1/β := by rw [le_div_iff₀ hβ]; linarith
  have hm1 : 2 ≤ m := Nat.le_floor (by exact_mod_cast h1)
  have hm0 : (2:ℝ) ≤ m := by exact_mod_cast hm1
  have hm2 := Nat.floor_le (show 0 ≤ 1/β by positivity)
  have hm3 := Nat.lt_floor_add_one (1/β)
  rw [le_div_iff₀ hβ] at hm2
  rw [div_lt_iff₀ hβ] at hm3
  have hβr : β ≤ 1/m := by rw [le_div_iff₀ (by linarith)]; linarith
  have hr2 : 1/(m:ℝ) ≤ 2*β := by
    rw [div_le_iff₀ (by linarith)]
    change 1 < ((m:ℝ)+1)*β at hm3
    nlinarith
  have hmr : (m:ℝ)*(1/m) = 1 := by field_simp
  obtain ⟨Z, a1, a2, a3, a4, a5⟩ := H n hn β hβ (hβ0.trans (min_le_left _ _)) hnβ m (1/m) hβr hr2 hmr
  have hn' : (0:ℝ) < n := by positivity
  have h2 := mean_sqrt (μ := sampleLaw f n) (a := 1/(n*β)) (M := D) a3 (fun X => sq_nonneg _)
    (by positivity) (a4.trans_eq (by ring))
  simp only [Real.sqrt_sq (a2 _)] at h2
  refine ⟨fun X => 12*Z X, a1.const_mul _, fun X => by have := a2 X; positivity, h2.1.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    calc _ ≤ 12*(√D*(1/(n*β))) := by gcongr; exact h2.2
      _ = _ := by ring
  · filter_upwards [a5] with X ⟨M, hM, hZ⟩ w l hw hl
    rw [← hZ]
    exact hl.long_sum hw.le hβ hβr hr2 hmr hM

end OracleCount.ShortBins
