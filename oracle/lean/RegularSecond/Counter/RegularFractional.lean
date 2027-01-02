module

public import RegularSecond.Counter.RegularModulus

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Fractional Sobolev regularity below the critical order -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter

/-- Finite intrinsic Gagliardo seminorm of order σ on the unit interval. -/
def Fractional (h : ℝ → ℝ) (σ : ℝ) : Prop :=
  Integrable (fun p : ℝ × ℝ => (h p.1 - h p.2)^2 / |p.1-p.2| ^ (1+2*σ))
    ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc (0:ℝ) 1)))

/-- The one-dimensional diagonal singularity is integrable for exponents above −1. -/
private theorem kernel_integrable {r : ℝ} (hr : -1 < r) :
    Integrable (fun p : ℝ × ℝ => |p.1-p.2| ^ r)
      ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc (0:ℝ) 1))) := by
  let u := (Icc (0:ℝ) 1).indicator (fun z => z ^ r)
  have hu : Integrable u := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hr)
  have mu : Measurable u := Measurable.indicator (by fun_prop) measurableSet_Icc
  let g (z : ℝ) := u z + u (0-z)
  have hg : Integrable g := hu.add (hu.comp_sub_left 0)
  have mg : Measurable g := mu.add (mu.comp (by fun_prop : Measurable fun z : ℝ => 0-z))
  have h : Integrable (fun p : ℝ × ℝ => g (p.1 - p.2))
      ((volume.restrict (Icc (0:ℝ) 1)).prod volume) := by
    have mg' : Measurable (fun p : ℝ × ℝ => g (p.1 - p.2)) := mg.comp (measurable_fst.sub measurable_snd)
    rw [integrable_prod_iff mg'.aestronglyMeasurable]
    refine ⟨.of_forall fun x => hg.comp_sub_left x, ?_⟩
    have e (x : ℝ) : (∫ y, ‖g (x-y)‖) = ∫ y, ‖g y‖ :=
      integral_sub_left_eq_self (fun y => ‖g y‖) volume x
    simp only [e]
    exact integrable_const _
  refine (h.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := hp
  have hn (z : ℝ) : 0 ≤ u z := by
    by_cases hz : z ∈ Icc (0:ℝ) 1
    · rw [show u z = z ^ r from indicator_of_mem hz _]
      exact rpow_nonneg hz.1 _
    · exact le_of_eq (indicator_of_notMem hz _).symm
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ |p.1-p.2| ^ r)]
  dsimp only [g]
  rcases le_total p.2 p.1 with hle | hle
  · have ha : p.1-p.2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg ha.1]
    exact le_add_of_le_of_nonneg (le_of_eq (indicator_of_mem ha (fun z : ℝ => z ^ r)).symm) (hn _)
  · have ha : 0-(p.1-p.2) ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [abs_of_nonpos (by linarith : p.1 - p.2 ≤ 0), ← zero_sub]
    exact le_add_of_nonneg_of_le (hn _) (le_of_eq (indicator_of_mem ha (fun z : ℝ => z ^ r)).symm)

/-- A Hölder slope has finite fractional seminorm at every smaller positive order. -/
theorem fractional_of_holder {h : ℝ → ℝ} (hm : Continuous h) {σ β C : ℝ}
    (hβ : σ < β) (hh : ∀ x y, |h x - h y| ≤ C * |x-y| ^ β) :
    Fractional h σ := by
  let r := β * 2 - (1 + 2*σ)
  have hr : -1 < r := by unfold r; linarith
  refine ((kernel_integrable hr).const_mul (C^2)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  apply Eventually.of_forall
  rintro ⟨x,y⟩
  simp only
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (h x-h y)^2 / |x-y| ^ (1+2*σ))]
  by_cases he : x = y
  · rw [he, sub_self, sq, mul_zero, zero_div]
    positivity
  have hxy : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr he)
  have hs := pow_le_pow_left₀ (abs_nonneg _) (hh x y) 2
  rw [sq_abs, mul_pow] at hs
  refine (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ |x-y| ^ (1+2*σ))).trans ?_
  unfold r
  rw [rpow_sub hxy, rpow_mul hxy.le, rpow_two, mul_div_assoc]

theorem series_fractional {N : ℕ → ℕ} (h16 : ∀ i, 16 ≤ N i)
    (hN : ∀ i, 16 * N i ≤ N (i+1)) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1/2) :
    Fractional (series N) σ := by
  obtain ⟨β, hβ, hβ'⟩ := exists_between hσ'
  obtain ⟨C, _, hh⟩ := series_holder h16 hN (hσ.trans hβ) hβ'
  exact fractional_of_holder (series_continuous h16 hN) hβ hh

/-- The intrinsic modulus in the convention of `UnitDensity`, allowing one logarithm. -/
theorem series_modulus_sq {N : ℕ → ℕ} (h16 : ∀ i, 16 ≤ N i)
    (hN : ∀ i, 16 * N i ≤ N (i+1)) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    ∫ x in (0:ℝ)..(1-t), (series N (x+t) - series N x)^2 ≤
      160^2 * t * (log (1/t) + 4)^2 := by
  have h : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h0 := ht.1
  have hc := series_continuous h16 hN
  have hint : Continuous (fun x => (series N (x+t) - series N x)^2) := by fun_prop
  calc
    _ ≤ ∫ _x in (0:ℝ)..(1-t), (160 * √t * (log (1/t) + 4))^2 := by
      refine intervalIntegral.integral_mono_on h (hint.intervalIntegrable _ _)
        intervalIntegrable_const (fun x _ => ?_)
      have hh := series_modulus h16 hN (x := x+t) (y := x) h0 ht.2
        (by rw [add_sub_cancel_left, abs_of_pos h0])
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    _ ≤ _ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_pow, mul_pow, sq_sqrt h0.le]
      exact mul_le_of_le_one_left (by positivity) (by linarith)

end OracleCount.RegularSecond.Counter
