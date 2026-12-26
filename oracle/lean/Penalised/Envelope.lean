module
public import Penalised.Local
import Mathlib.Tactic

/-! A pathwise lower bound for all partitions, paid for by the squared
oscillations of deterministic unit windows. Long bins need no dyadic net. -/
open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.Penalised.Local

def stepOsc (W : Path) (i : ℕ) := osc (shift i W)

theorem step_bound (W : Path) (i : ℕ) {x : ℝ} (hx : i ≤ x) (hy : x ≤ i + 1) :
    |W x - W i| ≤ stepOsc W i := by
  let F := fun y : Icc (0:ℝ) 1 => |shift i W y - shift i W 0|
  have h : Continuous F := by unfold F; fun_prop
  have h₀ : 0 ≤ x - i := sub_nonneg.mpr hx
  have h₁ : x - i ≤ 1 := by linarith
  have H := le_ciSup (f := F) (isCompact_range h).bddAbove ⟨_,h₀,h₁⟩
  change F _ ≤ stepOsc W i at H
  simpa [F,shift,max_eq_left h₀] using H

theorem step_nonneg (W : Path) (i : ℕ) : 0 ≤ stepOsc W i :=
  (abs_nonneg _).trans (step_bound W i le_rfl (by linarith))

def cells (a b : ℝ) := Finset.Ico ⌊a⌋₊ (⌊b⌋₊+1)
def amount (W : Path) (a b : ℝ) := ∑ i ∈ cells a b, stepOsc W i
def charge (W : Path) (a b : ℝ) := ∑ i ∈ cells a b, stepOsc W i ^ 2

theorem level_le (W : Path) {a b x : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) (hy : x ≤ b) :
    |W x - W ⌊a⌋₊| ≤ amount W a b := by
  have h := Nat.floor_mono hx
  have hs : |W ⌊x⌋₊ - W ⌊a⌋₊| ≤ ∑ i ∈ Finset.Ico ⌊a⌋₊ ⌊x⌋₊, stepOsc W i := by
    rw [← Finset.sum_Ico_sub (fun i : ℕ => W i) h]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact step_bound W i (by simp) (by simp)
  have ht := step_bound W ⌊x⌋₊ (Nat.floor_le (ha.trans hx)) (Nat.lt_floor_add_one x).le
  calc
    _ ≤ |W x - W ⌊x⌋₊| + |W ⌊x⌋₊ - W ⌊a⌋₊| := abs_sub_le _ _ _
    _ ≤ stepOsc W ⌊x⌋₊ + ∑ i ∈ Finset.Ico ⌊a⌋₊ ⌊x⌋₊, stepOsc W i := add_le_add ht hs
    _ = amount W a x := by
      unfold amount cells
      rw [Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_Ico_eq_sub _ (by omega),
        Finset.sum_range_succ]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => step_nonneg W i)
      exact Finset.Ico_subset_Ico le_rfl (Nat.succ_le_succ (Nat.floor_mono hy))

theorem amount_sq (W : Path) {a b : ℝ} (ha : 0 ≤ a) (hab : a + 1 ≤ b) :
    amount W a b ^ 2 ≤ 3 * (b-a) * charge W a b := by
  have h : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono (by linarith)
  have hc : ((cells a b).card : ℝ) ≤ 3*(b-a) := by
    rw [cells,Nat.card_Ico,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    linarith [Nat.lt_floor_add_one a, Nat.floor_le (show 0 ≤ b by linarith)]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (cells a b) (fun _ => (1:ℝ)) (stepOsc W)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem local_bounds (W : Path) (θ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a + 1 ≤ b) :
    noise W (a,b) ≤ 12 * charge W a b ∧
    |2 * cross W θ (a,b)| ≤ bias θ (a,b)/4 + 576 * charge W a b := by
  have h : 0 < b-a := by linarith
  have H := level_le W ha (x := a) le_rfl (by linarith : a ≤ b)
  have G := level_le W ha (x := b) (by linarith) le_rfl
  have hu := amount_sq W ha hab
  let S := amount W a b
  let z := W ⌊a⌋₊
  constructor
  · have hb : |W b - W a| ≤ 2 * amount W a b := by
      linarith [abs_sub_le (W b) (W ⌊a⌋₊) (W a), abs_sub_comm (W ⌊a⌋₊) (W a)]
    change (W b-W a)^2 / (b-a) ≤ _
    rw [div_le_iff₀ h, ← sq_abs]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hb 2]
  have hi : |∫ x in a..b, W x - z| ≤ S * (b-a) := by
    rw [← Real.norm_eq_abs, ← abs_of_pos h]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le (by linarith : a ≤ b)]
    intro x hx
    rw [Real.norm_eq_abs]
    exact level_le W ha hx.1.le hx.2
  rw [intervalIntegral.integral_sub (W.continuous.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hi
  let D := (b-a)*(W a+W b)/2 - ∫ x in a..b, W x
  have hd : |D| ≤ 2 * S * (b-a) := by
    have h₁ : |W a - z| ≤ S := H
    have h₂ : |W b - z| ≤ S := G
    rw [abs_le] at h₁ h₂ hi
    unfold D
    rw [abs_le]
    constructor <;> nlinarith
  change |2 * (θ * D)| ≤ θ^2*(b-a)^3/12/4 + 576 * charge W a b
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd (abs_nonneg θ)) (by norm_num : (0:ℝ) ≤ 2))
  apply le_of_mul_le_mul_right _ h
  have hsq := sq_nonneg (|θ| *(b-a)^2 - 96*S)
  have ht := sq_abs θ
  rw [show θ^2 = |θ|^2 from ht.symm]
  change S^2 ≤ _ at hu
  linarith only [hsq,hu]

end OracleCount.Penalised.Local
