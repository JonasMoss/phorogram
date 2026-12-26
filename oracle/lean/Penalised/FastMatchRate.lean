module
public import Penalised.FastAttain
import Mathlib.Tactic

/-! The comparison partitions attain both targets uniformly on compact ranges of the design parameter. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.Bias
open MeasureTheory Real Set Filter Topology
open scoped Asymptotics

private theorem close {L T X E : ℝ} (hl : 12 ≤ L) (ht : 0 ≤ T) (he : 0 ≤ E)
    (h1 : (1-1/L)^6*T ≤ X) (h2 : (1-1/L)^6*X ≤ T+E/L) :
    |X-T| ≤ (12*T+2*E)/L := by
  have hp : 0 < L := by linarith
  have hr : 0 ≤ 1-1/L := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have hx := (mul_nonneg (pow_nonneg hr 6) ht).trans h1
  have hb : 1-6/L ≤ (1-1/L)^6 := by
    have h := one_add_mul_le_pow (show -2 ≤ -(1/L) by linarith) 6
    push_cast at h
    rw [sub_eq_add_neg]
    convert h using 1; ring
  have lo := (mul_le_mul_of_nonneg_right hb ht).trans h1
  have hi := (mul_le_mul_of_nonneg_right hb hx).trans h2
  field_simp at lo hi
  rw [abs_le]
  constructor
  · rw [← neg_div,div_le_iff₀ hp]
    linarith only [lo,ht,he]
  rw [le_div_iff₀ hp]
  by_cases hu : X ≤ T
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hp.le).trans (by positivity)
  linarith only [hi,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (le_of_not_ge hu))]

variable {w : ℕ → ℝ} {f g : ℝ → ℝ} {a V C c₀ c₁ M b B : ℝ} {P : Bins} {k : ℕ}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)

private theorem dominates (hw : Dense w) {A : ℝ} (ha : 0 < A) (j : ℕ) :
    ∀ᶠ n in atTop, (Λ n)^j ≤ A*δ n := by
  filter_upwards [count_power hw (j+1),hw.gap_top.eventually (eventually_ge_atTop (1/A)),
    hw.gap_top.eventually (eventually_gt_atTop 0)] with n hn hl hp
  rw [pow_succ] at hn
  linarith only [mul_le_mul_of_nonneg_left hn ha.le,
    mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp hl) (pow_nonneg hp.le j)]

theorem matching (hw : Dense w) (h : Regular f g a V C) (ha : 0 ≤ a) (hV : 0 ≤ V)
    (hP : Layout f g a b B P k) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ c₁)
    (hm : M = ∫ x in (0:ℝ)..1, profile f g a x) (hm' : 0 ≤ M) :
    ∃ ε : ℕ → ℝ, ε =o[atTop] draftRate w ∧ ∀ᶠ n in atTop,
      ∀ c ∈ Icc c₀ c₁, ∃ D, Valid (w n) D ∧ shorts D (splitAt (δ n) (Λ n)) = ∅ ∧
        |priceCount f a (Λ n) (δ n) D - c*M| ≤ ε n ∧
        |scaledBias f a (δ n) D - M/(12*c^2)| ≤ ε n := by
  have hb := hP.lo
  have hB := hP.hi
  have hc₁' := hc₀.trans_le hc₁
  let E := P.card*V
  let A := 12*c₁*M+2*E
  let J := M/c₀^2
  have he : 0 ≤ E := by unfold E; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨_,little hw (A+J),?_⟩
  filter_upwards [hw.gap_top.eventually hP.smooth,hw.scales.identity,hw.count_large,
    hw.gap_top.eventually (eventually_ge_atTop 12),
    hw.gap_top.eventually (eventually_gt_atTop (2*c₁*B)),
    hw.gap_top.eventually (eventually_gt_atTop (4*c₁*B)),
    dominates hw (show 0 < c₀*(b*b) by positivity) 1,
    dominates hw (show 0 < c₀*b by positivity) k,
    dominates hw (show 0 < 2*c₀*B*b by positivity) 0] with n hsm hid hd hl hu hv hs hk hmin
  have hl' : 0 < Λ n := by linarith
  have hd' : 0 < δ n := hl'.trans_le hd
  have hl1 : 1 ≤ Λ n := by linarith
  have hr : 0 ≤ 1-1/Λ n := sub_nonneg.mpr ((div_le_one hl').mpr hl1)
  have hr' : 1-1/Λ n ≤ 1 := sub_le_self _ (by positivity)
  intro c hc
  have hc' := hc₀.trans_le hc.1
  have hcb := mul_le_mul_of_nonneg_right hc.2 hB.le
  have hmin' : 1/(2*c*δ n*B) ≤ b := by
    rw [div_le_iff₀ (by positivity : 0 < 2*c*δ n*B)]
    rw [pow_zero] at hmin
    linarith only [hmin,mul_le_mul_of_nonneg_right hc.1 (show 0 ≤ B*b*δ n by positivity)]
  have hw' : w n ≤ 1/(2*c*δ n*B) := by
    have h1 : 2*c*B ≤ exp (Λ n/2) := by linarith [add_one_le_exp (Λ n/2)]
    have h2 : 1 ≤ (Λ n)^(1/3:ℝ) := one_le_rpow hl1 (by norm_num)
    rw [le_div_iff₀ (by positivity : 0 < 2*c*δ n*B)]
    have h3 := hid.1
    linarith only [hid.2.2,mul_le_mul_of_nonneg_right h1
      (show 0 ≤ δ n*w n by positivity),mul_le_mul_of_nonneg_left h2
      (show 0 ≤ δ n * exp (Λ n/2) * w n by positivity)]
  have hu' : splitAt (δ n) (Λ n) < 1/(2*c*δ n*B) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    have hle : 2*c*B < (Λ n)^6 := by linarith [le_self_pow₀ hl1 (by decide : 6 ≠ 0)]
    linarith only [mul_lt_mul_of_pos_left hle hd']
  rw [pow_one] at hs
  obtain ⟨D,hD,hshort,h1,h2,h3,h4⟩ := competitor h ha hV hP hc' hd' hm (by linarith : 2 ≤ Λ n)
    (by linarith only [hs,mul_le_mul_of_nonneg_right hc.1 (show 0 ≤ δ n*(b*b) by positivity)])
    (by linarith only [hk,mul_le_mul_of_nonneg_right hc.1 (show 0 ≤ δ n*b by positivity)])
    hw' hu' hmin' hsm
  refine ⟨D,hD,hshort,?_,?_⟩
  · have hlow : (1-1/Λ n)^6*(c*M) ≤ priceCount f a (Λ n) (δ n) D := by
      rw [mul_assoc] at h1
      exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one hr hr' (by decide : 6 ≠ 0))
        (by positivity : 0 ≤ c*M)).trans h1
    have hn := (mul_nonneg (pow_nonneg hr 6) (by positivity : 0 ≤ c*M)).trans hlow
    refine (close hl (by positivity) he hlow ?_).trans
      (div_le_div_of_nonneg_right (by unfold A; nlinarith [hc.2]) hl'.le)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr' (by decide : 2 ≤ 6)) hn).trans
      (h2.trans (add_le_add le_rfl (div_le_div_of_nonneg_left he hl' hd)))
  have hn := (mul_nonneg (pow_nonneg hr 6) hm').trans h3
  have h5 : (1-1/Λ n)^6*(12*c^2*scaledBias f a (δ n) D) ≤ M+0/Λ n := by
    simp only [zero_div,add_zero]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr' (by decide : 4 ≤ 6)) hn).trans ?_
    linarith only [h4]
  have h6 := close hl hm' le_rfl h3 h5
  have hp : 0 < 12*c^2 := by positivity
  rw [← mul_div_cancel_left₀ (scaledBias f a (δ n) D) hp.ne',← sub_div,abs_div,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right h6 hp.le).trans ?_
  have hj : M ≤ J*c^2 := by
    exact (div_mul_cancel₀ M (by positivity : c₀^2 ≠ 0)).symm.le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le hc.1 2) hJ)
  field_simp
  nlinarith [mul_nonneg hA (sq_nonneg c)]

end OracleCount.Penalised.Extreme.Fast.Bias
