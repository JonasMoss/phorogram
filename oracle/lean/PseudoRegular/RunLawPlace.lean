module

public import PseudoRegular.RunLawDual
public import PseudoRegular.RunLawSlope
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open BudgetPilot (Rule)

open Budget PriceLimit

variable {f T : ℝ → ℝ} {c : ℝ}

/-- The normalized run-start density has the same L¹ limit as the bin density. -/
theorem Maximizes.large_placement (hm : Maximizes f T) (hu : RunLaw c) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hQ : budgetQ f ≠ ⊤) :
    Tendsto (fun l => ∫ x, |startDens f (T l) x / l - qDens f x / (budgetQ f).toReal| ∂unitVol)
      atTop (𝓝 0) := by
  have hq := q_pos h hne hQ
  have hqi := qDens_unit h hQ
  have hqI : ∫ x, qDens f x ∂unitVol = (budgetQ f).toReal := by
    rw [budgetQ_integral h, intervalIntegral.integral_of_le zero_le_one]; rfl
  set q := (budgetQ f).toReal
  have hc := hu.pos
  have hlaw := hm.large_budget_scale hu h hQ
  have hlim := (((hu.start h hQ).comp (hm.vanishes h)).add
    (hlaw.const_sub (5/6*c*q)).abs).div hlaw (by positivity)
  rw [sub_self, abs_zero, add_zero, zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  have ht := (hm l hl).1
  have hB := startDens_int h ht
  set m := (T l)^(1/6:ℝ)
  have hm0 : 0 < m := by positivity
  have hy : 0 < l*m := mul_pos hl hm0
  have hD : Integrable (fun x => |m * startDens f (T l) x - 5/6*c * qDens f x|) unitVol :=
    ((hB.const_mul m).sub (hqi.const_mul (5/6*c))).abs
  have h6 : ∫ x, |startDens f (T l) x / l - qDens f x / q| ∂unitVol ≤
      ∫ x, (|m * startDens f (T l) x - 5/6*c * qDens f x| / (l*m) +
        qDens f x * (|5/6*c*q - l*m| / (l*m*q))) ∂unitVol := by
    refine integral_mono_ae ((hB.div_const l).sub (hqi.div_const q)).abs
      ((hD.div_const _).add (hqi.mul_const _)) ?_
    filter_upwards [ScoreWeight.h1_ae h] with x hx
    have e1 : startDens f (T l) x / l - qDens f x / q = (m * startDens f (T l) x - 5/6*c * qDens f x) / (l*m) +
        qDens f x * ((5/6*c*q - l*m) / (l*m*q)) := by field_simp; ring
    simp only [e1]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_div, abs_of_pos hy, abs_mul (qDens f x), abs_of_nonneg (qDens_nonneg hx.1), abs_div,
      abs_of_pos (mul_pos hy hq)]
  rw [integral_add (hD.div_const _) (hqi.mul_const _), integral_div, integral_mul_const, hqI] at h6
  have h8 : q * (|5/6*c*q - l*m| / (l*m*q)) = |5/6*c*q - l*m| / (l*m) := by field_simp
  rw [h8, ← add_div] at h6
  exact h6

/-- The iterated sample statement. The threshold for n may depend on
the ratio and on its approximating budget sequence. -/
theorem large_starts (hp : RunLaw c) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hQ : budgetQ f ≠ ⊤) (hm : Maximizes f T)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ (B : Rule) (K : ℕ → ℕ), Placed B f K (T l) →
    (∀ᶠ n in atTop, Integrable (fun X => |(startsIn u v (B n (K n) X):ℝ)/scale n -
      ∫ x in u..v, startDens f (T l) x|) (sampleLaw f n)) →
    ∀ᶠ n : ℕ in atTop, (∫ X, |(startsIn u v (B n (K n) X):ℝ)/scale n/l -
      (∫ x in Ico u v, qDens f x / (budgetQ f).toReal ∂unitVol)| ∂sampleLaw f n) < ε := by
  have := h.prob
  filter_upwards [eventually_gt_atTop 0,(hm.large_placement hp h hne hQ).eventually_lt_const (half_pos he)]
    with l hl hlim
  have hl0 : 0 < l := hl
  have ht := (hm l hl).1
  let m := ∫ x in u..v, startDens f (T l) x
  let z := ∫ x in Ico u v, qDens f x / (budgetQ f).toReal ∂unitVol
  have hloc : |m/l-z| < ε/2 := by
    have hm' : m = ∫ x in Ico u v, startDens f (T l) x ∂unitVol := by
      unfold m
      rw [← startDens_part f _ hu huv hv]
      exact integral_congr_ae (ae_restrict_of_ae (startDens_ae f _))
    let D := fun x => startDens f (T l) x/l-qDens f x/(budgetQ f).toReal
    have i1 := (startDens_int h ht).div_const l
    have i2 := (qDens_unit h hQ).div_const ((budgetQ f).toReal)
    have hd : m/l-z = ∫ x in Ico u v, D x ∂unitVol := by
      unfold z D
      rw [integral_sub i1.restrict i2.restrict, integral_div,integral_div,hm']
    rw [hd]
    exact abs_integral_le_integral_abs.trans_lt
      ((setIntegral_le_integral (i1.sub i2).abs (ae_of_all _ fun x => abs_nonneg _) ).trans_lt hlim)
  intro B K hB hiB
  have htend := ((hB u v hu huv hv).1).div_const l
  rw [zero_div] at htend
  filter_upwards [htend.eventually_lt_const (half_pos he),hiB] with n hn hi'
  let Y := fun X => (startsIn u v (B n (K n) X):ℝ)/scale n
  let D := fun X => |Y X-m|/l
  have hi : Integrable D (sampleLaw f n) := hi'.div_const l
  refine lt_of_le_of_lt (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hi.add (integrable_const |m/l-z|)) (ae_of_all _ fun X => ?_)) ?_
  · change |Y X/l-z| ≤ D X + |m/l-z|
    refine (abs_sub_le _ (m/l) _).trans ?_
    rw [← sub_div,abs_div,abs_of_pos hl0]
  · rw [integral_add' hi (integrable_const _),integral_const,probReal_univ,one_smul]
    unfold D Y m
    rw [integral_div]
    exact (add_lt_add hn hloc).trans_eq (add_halves ε)

end OracleCount.PseudoRegular
