module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Two gains and their ratio

`halfMean x` and `halfSecond x` are the first two moments of the local time at zero of a Brownian
bridge of length `1/2` from zero to `x`. Moving the midpoint from `x` to zero raises them. The gain
in the second moment divided by the gain in the mean decreases in `x` (`gain_ratio`). The variance
of the local time under pinning is in `TwoNormal.PinCalculus2`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal

/-- The mean local time at zero of a bridge of length `1/2` from zero to `x`. This local time
exceeds `l` with probability `exp (-l ^ 2 - 2 l x)`. That formula is not proved here. -/
def halfMean (x : ℝ) : ℝ := ∫ l in Ioi (0 : ℝ), Real.exp (-l ^ 2 - 2 * l * x)

/-- The second moment of the same local time. -/
def halfSecond (x : ℝ) : ℝ := 2 * ∫ l in Ioi (0 : ℝ), l * Real.exp (-l ^ 2 - 2 * l * x)

/-- The density on `(0, ∞)` of the modulus of a Brownian bridge at the midpoint. -/
def midDensity (x : ℝ) : ℝ := 2 * √(2 / Real.pi) * Real.exp (-2 * x ^ 2)

/-- The midpoint after pinning: `0` below the threshold `a`. -/
def pin (a x : ℝ) : ℝ := if x < a then 0 else x

/-- The mean of the local time with pinning below `a`. -/
def pinFirst (a : ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), 2 * halfMean (pin a x) * midDensity x

/-- The second moment of the local time with pinning below `a`. -/
def pinSecond (a : ℝ) : ℝ := ∫ x in Ioi (0 : ℝ),
  (2 * halfSecond (pin a x) + 2 * halfMean (pin a x) ^ 2) * midDensity x

/-! ### Gaussian tails -/

/-- The tail of `exp (-u ^ 2)`. -/
def gaussTail (x : ℝ) : ℝ := ∫ u in Ioi x, Real.exp (-u ^ 2)

theorem integrable_gauss : Integrable fun u : ℝ => Real.exp (-u ^ 2) := by
  simpa using integrable_exp_neg_mul_sq one_pos

theorem integrable_mul_gauss : Integrable fun u : ℝ => u * Real.exp (-u ^ 2) := by
  simpa using integrable_mul_exp_neg_mul_sq one_pos

theorem tendsto_gauss : Tendsto (fun x : ℝ => Real.exp (-x ^ 2)) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)

theorem integral_Ioi_shift (F : ℝ → ℝ) (x : ℝ) :
    ∫ l in Ioi (0 : ℝ), F (l + x) = ∫ u in Ioi x, F u := by
  have h := (measurePreserving_add_right volume x).setIntegral_preimage_emb
    (measurableEmbedding_addRight x) F (Ioi x)
  simpa using h

theorem exp_shift (l x : ℝ) :
    Real.exp (-l ^ 2 - 2 * l * x) = Real.exp (x ^ 2) * Real.exp (-(l + x) ^ 2) := by
  rw [← Real.exp_add]; ring_nf

theorem integrable_half (x : ℝ) : Integrable fun l : ℝ => Real.exp (-l ^ 2 - 2 * l * x) := by
  simp only [exp_shift]
  exact (integrable_gauss.comp_add_right x).const_mul _

theorem integrable_mul_half (x : ℝ) :
    Integrable fun l : ℝ => l * Real.exp (-l ^ 2 - 2 * l * x) := by
  have h := ((integrable_mul_gauss.comp_add_right x).const_mul (Real.exp (x ^ 2))).sub
    ((integrable_half x).const_mul x)
  refine h.congr (.of_forall fun l => ?_)
  simp only [Pi.sub_apply, exp_shift]; ring

theorem halfMean_eq (x : ℝ) : halfMean x = Real.exp (x ^ 2) * gaussTail x := by
  simp only [halfMean, gaussTail, exp_shift, integral_const_mul]
  rw [integral_Ioi_shift fun u => Real.exp (-u ^ 2)]

theorem gaussTail_eq (x : ℝ) : gaussTail x = Real.exp (-x ^ 2) * halfMean x := by
  rw [halfMean_eq, ← mul_assoc, ← Real.exp_add]; simp

theorem hasDerivAt_gauss (x : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2)) (-(2 * x * Real.exp (-x ^ 2))) x := by
  convert ((hasDerivAt_pow 2 x).fun_neg).exp using 1
  simp; ring

theorem integral_mul_gauss (x : ℝ) :
    ∫ u in Ioi x, u * Real.exp (-u ^ 2) = Real.exp (-x ^ 2) / 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x) (m := 0)
    (f := fun u : ℝ => -(1 / 2) * Real.exp (-u ^ 2)) (f' := fun u => u * Real.exp (-u ^ 2))
    (fun u _ => by convert (hasDerivAt_gauss u).const_mul (-(1 / 2)) using 1; ring)
    integrable_mul_gauss.integrableOn
    (by simpa only [mul_zero] using tendsto_gauss.const_mul (-(1 / 2)))
  rw [h]; ring

/-- The second moment in terms of the mean. -/
theorem halfSecond_eq (x : ℝ) : halfSecond x = 1 - 2 * x * halfMean x := by
  have h : ∫ l in Ioi (0 : ℝ), l * Real.exp (-l ^ 2 - 2 * l * x) =
      Real.exp (x ^ 2) * (Real.exp (-x ^ 2) / 2) - x * halfMean x := by
    rw [← integral_mul_gauss, ← integral_Ioi_shift (fun u => u * Real.exp (-u ^ 2)), halfMean,
      ← integral_const_mul, ← integral_const_mul, ← integral_sub]
    · refine integral_congr_ae (.of_forall fun l => ?_)
      simp only [exp_shift]; ring
    · exact ((integrable_mul_gauss.comp_add_right x).const_mul _).integrableOn
    · exact ((integrable_half x).const_mul x).integrableOn
  rw [halfSecond, h, ← mul_div_assoc, ← Real.exp_add]; simp; ring

theorem hasDerivAt_gaussTail (x : ℝ) : HasDerivAt gaussTail (-Real.exp (-x ^ 2)) x := by
  have hc : Continuous fun u : ℝ => Real.exp (-u ^ 2) := by fun_prop
  have h := ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt).const_sub (gaussTail 0)
  refine h.congr_of_eventuallyEq (.of_forall fun y => ?_)
  have := intervalIntegral.integral_Ioi_sub_Ioi' (a := 0) (b := y)
    integrable_gauss.integrableOn integrable_gauss.integrableOn
  simp only [gaussTail]; linarith

theorem continuous_halfMean : Continuous halfMean := by
  have h : Continuous gaussTail :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_gaussTail x).continuousAt
  rw [funext halfMean_eq]; fun_prop

theorem continuous_halfSecond : Continuous halfSecond := by
  have := continuous_halfMean
  rw [funext halfSecond_eq]; fun_prop

theorem halfMean_nonneg (x : ℝ) : 0 ≤ halfMean x :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem halfSecond_nonneg (x : ℝ) : 0 ≤ halfSecond x :=
  mul_nonneg two_pos.le (setIntegral_nonneg measurableSet_Ioi fun _ hl =>
    mul_nonneg (le_of_lt hl) (Real.exp_pos _).le)

theorem halfMean_zero : halfMean 0 = √Real.pi / 2 := by
  simpa [halfMean] using integral_gaussian_Ioi 1

theorem halfSecond_zero : halfSecond 0 = 1 := by simp [halfSecond_eq]

/-! ### The gains of the two moments -/

/-- The gain in the half mean if the midpoint moves from `x` to zero. -/
def gainMean (x : ℝ) : ℝ := halfMean 0 - halfMean x

/-- Half the gain in the second moment if the midpoint moves from `x` to zero. -/
def gainSecond (x : ℝ) : ℝ := halfSecond 0 - halfSecond x + (halfMean 0 ^ 2 - halfMean x ^ 2)

theorem exp_split (l x : ℝ) :
    Real.exp (-l ^ 2) * (1 - Real.exp (-(l * (2 * x)))) =
      Real.exp (-l ^ 2 - 2 * l * 0) - Real.exp (-l ^ 2 - 2 * l * x) := by
  rw [mul_sub, ← Real.exp_add]; ring_nf

theorem gainMean_eq (x : ℝ) : gainMean x =
    ∫ l in Ioi (0 : ℝ), Real.exp (-l ^ 2) * (1 - Real.exp (-(l * (2 * x)))) := by
  simp only [exp_split]
  exact (integral_sub (integrable_half 0).integrableOn (integrable_half x).integrableOn).symm

theorem halfSecond_sub_eq (x : ℝ) : halfSecond 0 - halfSecond x =
    2 * ∫ l in Ioi (0 : ℝ), l * (Real.exp (-l ^ 2) * (1 - Real.exp (-(l * (2 * x))))) := by
  simp only [exp_split]
  rw [halfSecond, halfSecond, ← mul_sub,
    ← integral_sub (integrable_mul_half 0).integrableOn (integrable_mul_half x).integrableOn]
  simp only [mul_sub]

theorem gainMean_pos {x : ℝ} (hx : 0 < x) : 0 < gainMean x := by
  rw [gainMean_eq, setIntegral_pos_iff_support_of_nonneg_ae]
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (0 : ℝ)) fun l hl => ⟨?_, hl⟩)
    · simp
    · have : Real.exp (-(l * (2 * x))) < 1 := by
        rw [Real.exp_lt_one_iff]; have := mem_Ioi.1 hl; nlinarith [mul_pos this hx]
      exact (mul_pos (Real.exp_pos _) (sub_pos.2 this)).ne'
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun l hl => ?_
    have : Real.exp (-(l * (2 * x))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := mem_Ioi.1 hl; nlinarith [mul_pos this hx]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 this)
  · simp only [exp_split]
    exact ((integrable_half 0).sub (integrable_half x)).integrableOn

/-- The ratio of `1 - exp (-l y)` and `1 - exp (-l x)` decreases in `l` if `x ≤ y`. -/
theorem one_sub_exp_ratio {x y c l : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hc : 0 < c) (hcl : c ≤ l) :
    (1 - Real.exp (-(l * y))) * (1 - Real.exp (-(c * x))) ≤
      (1 - Real.exp (-(c * y))) * (1 - Real.exp (-(l * x))) := by
  have hl := hc.trans_le hcl
  have h1 : 1 ≤ y / x := (one_le_div hx).2 hxy
  have e (t : ℝ) : Real.exp (-(t * x)) ^ (y / x) = Real.exp (-(t * y)) := by
    rw [← Real.exp_mul]; congr 1; field_simp
  have lt (t : ℝ) (ht : 0 < t) : Real.exp (-(t * x)) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [mul_pos ht hx]
  have h := (convexOn_rpow h1).secant_mono (a := 1) (x := Real.exp (-(l * x)))
    (y := Real.exp (-(c * x))) (mem_Ici.2 zero_le_one) (Real.exp_pos _).le (Real.exp_pos _).le
    (lt l hl).ne (lt c hc).ne (Real.exp_le_exp.2 (by nlinarith))
  simp only [e, Real.one_rpow] at h
  rw [← neg_div_neg_eq, ← neg_div_neg_eq (Real.exp (-(c * y)) - 1), neg_sub, neg_sub, neg_sub,
    neg_sub, div_le_div_iff₀ (by linarith [lt l hl]) (by linarith [lt c hc])] at h
  nlinarith

/-- The mean of `l` under the density `exp (-l ^ 2) (1 - exp (-2 l x))` decreases in `x`. -/
theorem secondGain_ratio {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (halfSecond 0 - halfSecond y) * gainMean x ≤ (halfSecond 0 - halfSecond x) * gainMean y := by
  set G : ℝ → ℝ → ℝ := fun z l => Real.exp (-l ^ 2) * (1 - Real.exp (-(l * (2 * z)))) with hG
  have i0 (z : ℝ) : IntegrableOn (G z) (Ioi 0) := by
    simp only [hG, exp_split]; exact ((integrable_half 0).sub (integrable_half z)).integrableOn
  have i1 (z : ℝ) : IntegrableOn (fun l => l * G z l) (Ioi 0) := by
    refine ((integrable_mul_half 0).sub (integrable_mul_half z)).integrableOn.congr_fun
      (fun l _ => ?_) measurableSet_Ioi
    simp only [hG, exp_split, Pi.sub_apply]; ring
  have hK := gainMean_pos hx
  set J : ℝ → ℝ := fun z => ∫ l in Ioi (0 : ℝ), l * G z l with hJ
  have hs (z : ℝ) : halfSecond 0 - halfSecond z = 2 * J z := halfSecond_sub_eq z
  have hm (z : ℝ) : gainMean z = ∫ l in Ioi (0 : ℝ), G z l := gainMean_eq z
  have gpos (l : ℝ) (hl : 0 < l) : 0 < 1 - Real.exp (-(l * (2 * x))) := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith [mul_pos hl hx]
  have hJx : 0 < J x := by
    rw [hJ]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (i1 x)).2 ?_
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun l hl => ?_
      exact (mul_pos (mem_Ioi.1 hl) (mul_pos (Real.exp_pos _) (gpos l hl))).le
    · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (0 : ℝ)) fun l hl => ⟨?_, hl⟩)
      · simp
      · exact (mul_pos (mem_Ioi.1 hl) (mul_pos (Real.exp_pos _) (gpos l hl))).ne'
  set c := J x / gainMean x with hc
  have hc0 : 0 < c := div_pos hJx hK
  have hcK : c * gainMean x = J x := div_mul_cancel₀ _ hK.ne'
  set u := 1 - Real.exp (-(c * (2 * x)))
  set v := 1 - Real.exp (-(c * (2 * y)))
  have iz (z : ℝ) : ∫ l in Ioi (0 : ℝ), (l * G z l - c * G z l) = J z - c * gainMean z := by
    rw [integral_sub (i1 z) ((i0 z).const_mul c), integral_const_mul, hm]
  have key : u * (J y - c * gainMean y) ≤ v * (J x - c * gainMean x) := by
    rw [← iz, ← iz, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on (((i1 y).sub ((i0 y).const_mul c)).const_mul u)
      (((i1 x).sub ((i0 x).const_mul c)).const_mul v) measurableSet_Ioi fun l hl => ?_
    have h : 0 ≤ (l - c) * (v * (1 - Real.exp (-(l * (2 * x)))) -
        (1 - Real.exp (-(l * (2 * y)))) * u) := by
      rcases le_total c l with h | h
      · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2
          (one_sub_exp_ratio (by positivity) (by linarith) hc0 h))
      · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 ?_)
        have := one_sub_exp_ratio (x := 2 * x) (y := 2 * y) (by positivity) (by linarith)
          (mem_Ioi.1 hl) h
        linarith
    have := mul_nonneg (Real.exp_pos (-l ^ 2)).le h
    simp only [hG]; nlinarith
  rw [hcK, sub_self, mul_zero] at key
  have hy : J y ≤ c * gainMean y := by
    have := gpos c hc0
    by_contra! hlt
    exact absurd key (not_le.2 (mul_pos this (sub_pos.2 hlt)))
  rw [hs, hs, ← hcK]
  nlinarith [mul_le_mul_of_nonneg_right hy hK.le]

theorem halfMean_antitone {x y : ℝ} (hxy : x ≤ y) : halfMean y ≤ halfMean x := by
  refine setIntegral_mono_on (integrable_half y).integrableOn (integrable_half x).integrableOn
    measurableSet_Ioi fun l hl => Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_left hxy (le_of_lt (mem_Ioi.1 hl))]

/-- The ratio of the two gains decreases in `x`. -/
theorem gain_ratio {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    gainSecond y * gainMean x ≤ gainSecond x * gainMean y := by
  have h1 := secondGain_ratio hx hxy
  have h2 := mul_nonneg (mul_nonneg (gainMean_pos hx).le (gainMean_pos (hx.trans_le hxy)).le)
    (sub_nonneg.2 (halfMean_antitone hxy))
  simp only [gainSecond, gainMean] at *
  nlinarith

end TwoNormal
