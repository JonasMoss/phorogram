module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace OracleCount.Information

def classicalK : ℝ := 3 / (2 * (6:ℝ)^(1/3:ℝ))
def target (a b : ℝ) := classicalK * (b * |a|)^(2/3:ℝ)

theorem classical_min {a b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) :
    target a b ≤ a^2/12*t^2 + b/t := by
  have h6 : ((6:ℝ)^(1/3:ℝ))^3 = 6 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]; norm_num
  have hpow : ((b * |a|)^(2/3:ℝ))^3 = b^2*a^2 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ b*|a|)]
    norm_num [mul_pow]
  have he : target a b ^ 3 = 27/4 * (a^2/12*t^2) * (b/t)^2 := by
    rw [target, classicalK, mul_pow, div_pow, mul_pow, h6, hpow]
    field_simp; ring
  let x := a^2/12*t^2
  let y := b/t
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  by_contra! h
  have hc := pow_lt_pow_left₀ h (by positivity) (by decide : 3 ≠ 0)
  rw [he] at hc
  change (x+y)^3 < 27/4*x*y^2 at hc
  nlinarith [mul_nonneg (sq_nonneg (2*x-y)) (show 0 ≤ x+4*y by positivity)]

/-- Robust to small downward errors in both local bias and local variance. -/
theorem robust_min {a b ε : ℝ} (ha : a ≠ 0) (hb : 0 < b) (he : 0 < ε) :
    ∃ η > 0, ∀ t : ℝ, 0 < t →
      target a b - ε ≤ (a^2/12 - η)*t^2 + (b-η)/t := by
  let g := target a b
  have hg : 0 < g := by unfold g target classicalK; positivity
  let q := min (1:ℝ) (ε/g)
  have hq : 0 < q := lt_min zero_lt_one (by positivity)
  have hq1 : q ≤ 1 := min_le_left _ _
  have hqe : q*g ≤ ε := (le_div_iff₀ hg).mp (min_le_right _ _)
  let η := min (q*(a^2/12)) (q*b)
  refine ⟨η,lt_min (by positivity) (by positivity),fun t ht => ?_⟩
  calc
    _ ≤ (1-q)*target a b := by change g-ε ≤ (1-q)*g; nlinarith
    _ ≤ (1-q)*(a^2/12*t^2+b/t) := mul_le_mul_of_nonneg_left (classical_min hb.le ht)
      (sub_nonneg.mpr hq1)
    _ = (a^2/12-q*(a^2/12))*t^2 + (b-q*b)/t := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl (min_le_left _ _)) (sq_nonneg _))
      (div_le_div_of_nonneg_right (sub_le_sub le_rfl (min_le_right _ _)) ht.le)
end OracleCount.Information
