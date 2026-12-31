module

public import SlopeRule.Main

/-! # The integral of a histogram, and the existence of fits

`exists_slopeFit`: for a positive tolerance there is always a near minimizer. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {s : ℝ → ℝ} {x y w τ : ℝ}

theorem histogram_nonneg (hB : FreePartition B) (X : Fin n → ℝ) (x : ℝ) : 0 ≤ histogram X B x := by
  refine Finset.sum_nonneg fun e he => indicator_nonneg (fun _ _ => ?_) _
  exact div_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> simp)
    (Nat.cast_nonneg n)) (sub_nonneg.mpr (hB.proper e he).2.1.le)

theorem hist_int (hB : FreePartition B) (X : Fin n → ℝ) (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ 1) :
    IntervalIntegrable (histogram X B) volume x y := by
  refine (hB.histogram_integrable X).mono_set ?_
  rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc h0 h1

theorem path_sub (hB : FreePartition B) (X : Fin n → ℝ) (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ 1) :
    (∫ t in (0:ℝ)..y, histogram X B t) - ∫ t in (0:ℝ)..x, histogram X B t =
      ∫ t in x..y, histogram X B t :=
  intervalIntegral.integral_interval_sub_left (hist_int hB X le_rfl (h0.trans hxy) h1)
    (hist_int hB X le_rfl h0 (hxy.trans h1))

theorem path_mono (hB : FreePartition B) (X : Fin n → ℝ) (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ 1) :
    ∫ t in (0:ℝ)..x, histogram X B t ≤ ∫ t in (0:ℝ)..y, histogram X B t := by
  have := path_sub hB X h0 hxy h1
  have := intervalIntegral.integral_nonneg (μ := volume) hxy fun t (_ : t ∈ Icc x y) => histogram_nonneg hB X t
  linarith

theorem leftCDF_mem (X : Fin n → ℝ) (x : ℝ) : leftCDF X x ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> simp) (Nat.cast_nonneg n), ?_⟩
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  split_ifs <;> simp

theorem gap_abs_le (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B)
    (hx : x ∈ Icc (0:ℝ) 1) : |gapF X B x| ≤ 1 := by
  have h1 := leftCDF_mem X x
  have h2 := path_mono hB X le_rfl hx.1 hx.2
  have h3 := path_mono hB X hx.1 hx.2 le_rfl
  rw [intervalIntegral.integral_same] at h2
  rw [histogram_one hn hX hB] at h3
  rw [gapF, abs_le]; constructor <;> linarith [h1.1, h1.2]

/-- A lower bound for the criterion that does not depend on the partition. -/
theorem slopeCrit_ge (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hs : MemLp s 2 unitVol)
    (hB : FreePartition B) : -(2 * ∫ x in (0:ℝ)..1, |s x|) ≤ slopeCrit X s B := by
  have i1 := FrequencyRule.mul_int (gap_memLp hB X) hs
  have i2 : IntervalIntegrable s volume 0 1 := by
    simpa using FrequencyRule.mul_int (memLp_const (1:ℝ)) hs
  have h1 : ∫ x in (0:ℝ)..1, gapF X B x * s x ≤ ∫ x in (0:ℝ)..1, |s x| := by
    refine intervalIntegral.integral_mono_on zero_le_one i1 i2.abs fun x hx => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (gap_abs_le hn hX hB hx)
  have h2 : 0 ≤ ∫ x in (0:ℝ)..1, histogram X B x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  rw [slopeCrit]; linarith

/-- For a positive tolerance there is a near minimizer. -/
theorem exists_slopeFit (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hs : MemLp s 2 unitVol)
    (hτ : 0 < τ) (hw : ∃ B, Short w B) : ∃ B, SlopeFit X w s τ B := by
  let S := (slopeCrit X s) '' {B | Short w B}
  have hb : BddBelow S := by
    refine ⟨-(2 * ∫ x in (0:ℝ)..1, |s x|), ?_⟩
    rintro _ ⟨B, hB, rfl⟩
    exact slopeCrit_ge hn hX hs hB.1
  obtain ⟨B₀, h0⟩ := hw
  obtain ⟨_, ⟨B, hB, rfl⟩, h⟩ := exists_lt_of_csInf_lt (s := S) ⟨_, B₀, h0, rfl⟩
    (lt_add_of_pos_right (sInf S) hτ)
  exact ⟨B, hB, fun C hC => by linarith [csInf_le hb ⟨C, hC, rfl⟩]⟩

end OracleCount.SlopeRule
