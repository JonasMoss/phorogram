module

public import PseudoRegular.SixMerge
import Mathlib.Tactic

/-! # Exceptional groups have nearly equal packet increments -/
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

private theorem packet_noise_le {g : ℕ → ℝ} {δ : ℝ} {i w d : ℕ}
    (hd : 0 < δ) (hw : 0 < w) (hp : 0 < d) :
    (∑ l ∈ Finset.Ico i (i+d*w), g l)^2 / (↑(d*w) : ℝ) ≤
      stretch (modelCost 1 1 δ g) i w d := by
  have h := merge_grid hd g i hw hp
  rw [modelCost,show (↑(i+d*w) : ℝ) - ↑i = (↑(d*w) : ℝ) by push_cast; ring,
    one_pow,one_mul,one_mul,Nat.cast_mul] at h
  rw [Nat.cast_mul]
  linarith

private theorem packet_sum_le {g : ℕ → ℝ} {δ : ℝ} {i w d : ℕ}
    (hd : 0 < δ) (hw : 0 < w) (hp : 0 < d) (r : ℕ) :
    (∑ k ∈ Finset.range r,
      (∑ l ∈ Finset.Ico (i+k*(d*w)) (i+(k+1)*(d*w)), g l)^2) / (↑(d*w) : ℝ) ≤
      stretch (modelCost 1 1 δ g) i w (r*d) := by
  induction r with
  | zero => simp [stretch]
  | succ r ih =>
    rw [Finset.sum_range_succ,add_div]
    have he (c : ℕ → ℕ → ℝ) :
        stretch c i w ((r+1)*d) = stretch c i w (r*d) + stretch c (i+r*(d*w)) w d := by
      unfold stretch
      rw [Nat.succ_mul,Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [add_mul,add_assoc,mul_assoc]
    rw [he,show i+(r+1)*(d*w) = i+r*(d*w)+d*w by rw [Nat.succ_mul,add_assoc]]
    exact add_le_add ih (packet_noise_le hd hw hp)

private theorem six_residual (Y : ℕ → ℝ) (k : ℕ) (hk : k < 6) :
    |Y k - Y 0|^2 ≤ 4*((∑ j ∈ Finset.range 6, Y j^2) -
      (∑ j ∈ Finset.range 6, Y j)^2/6) := by
  let μ := (∑ j ∈ Finset.range 6, Y j)/6
  have he : (∑ j ∈ Finset.range 6, (Y j - μ)^2) =
      (∑ j ∈ Finset.range 6, Y j^2) - (∑ j ∈ Finset.range 6, Y j)^2/6 := by
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold μ
    norm_num
    ring
  have hb (j : ℕ) (hj : j < 6) : (Y j - μ)^2 ≤
      (∑ a ∈ Finset.range 6, (Y a - μ)^2) :=
    Finset.single_le_sum (f := fun a => (Y a - μ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hj)
  rw [sq_abs,← he]
  linarith [hb k hk,hb 0 (by decide),sq_nonneg (Y k + Y 0 - 2*μ)]

/-- Each packet differs from the first by at most twenty times its standard
deviation times the packet width to the power 3/2. -/
theorem rare_residual {g : ℕ → ℝ} {δ : ℝ} {i w d : ℕ} (hd : 0 < δ)
    (hw : 0 < w) (hp : 0 < d) (hr : RareGroup g δ i w d) (k : ℕ) (hk : k < 6) :
    |(∑ l ∈ Finset.Ico (i+k*(d*w)) (i+(k+1)*(d*w)), g l) -
      (∑ l ∈ Finset.Ico i (i+d*w), g l)|^2 ≤
      400 * (↑(d*w) : ℝ) * ((↑(d*w):ℝ)*δ)^3 := by
  let n := d*w
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  let Y (j : ℕ) := ∑ l ∈ Finset.Ico (i+j*n) (i+(j+1)*n), g l
  have hy (r : ℕ) : ∑ j ∈ Finset.range r, Y j = ∑ l ∈ Finset.Ico i (i+r*n), g l := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ,ih]
      exact Finset.sum_Ico_consecutive g (Nat.le_add_right _ _) (by rw [Nat.succ_mul]; omega)
  have h := (packet_sum_le (g := g) (i := i) hd hw hp 6).trans_lt hr
  rw [Nat.mul_assoc 6 d w,modelCost,show (↑(i+6*n) : ℝ) - ↑i = 6*(n:ℝ) by push_cast; ring,
    one_pow,one_mul,one_mul,← hy,← Nat.cast_mul] at h
  change (∑ j ∈ Finset.range 6, Y j^2) / (n:ℝ) <
    (6*(n:ℝ)*δ)^3/12 + (∑ j ∈ Finset.range 6, Y j)^2/(6*(n:ℝ)) + 64*((n:ℝ)*δ)^3 at h
  rw [div_lt_iff₀ hn,add_mul,add_mul,← div_div,div_mul_cancel₀ _ hn.ne'] at h
  have hY : Y 0 = ∑ l ∈ Finset.Ico i (i+d*w), g l := by simp [Y,n]
  rw [← hY]
  refine (six_residual Y k hk).trans ?_
  change _ ≤ 400 * (n:ℝ) * ((n:ℝ)*δ)^3
  linarith [show 0 ≤ (n:ℝ) * ((n:ℝ)*δ)^3 by positivity]

end OracleCount.PseudoRegular
