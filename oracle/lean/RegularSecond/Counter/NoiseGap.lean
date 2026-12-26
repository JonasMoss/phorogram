module

public import RegularSecond.Counter.DriftProj
public import RegularSecond.Spline.RhoTail

/-! # The linear part from replacing the density by its projection -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Spline

variable {f v : ℝ → ℝ} {C F : ℝ} {m n J : ℕ}


theorem holder_dev (hv : MemLp v 2 unitVol) (hC : 0 ≤ C)
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |v x - v y| ≤ C * |x-y|^(1/3:ℝ))
    (hJ : 0 < J) :
    ∫ x, dev J v x ^ 2 ∂unitVol ≤ C^2 * (J:ℝ)⁻¹ ^ (2/3:ℝ) := by
  have hm' : (0:ℝ) < J := by exact_mod_cast hJ
  have := unitVol_isProb
  have hb : ∀ᵐ x ∂unitVol, ‖dev J v x ^ 2‖ ≤ C^2 * (J:ℝ)⁻¹ ^ (2/3:ℝ) := by
    filter_upwards [unit_ae] with x hx
    rw [Real.norm_eq_abs]
    obtain ⟨hj, hxj⟩ := mem_tag hJ hx
    set j := meshTag J x with hjd
    have hi := cell_int hJ (l2_int hv) hj
    have hc : IntegrableOn (fun _ : ℝ => v x) (ucell J j) := integrableOn_const (volume_ucell_ne J j)
    have e : dev J v x = J * ∫ y in ucell J j, (v x - v y) := by
      rw [integral_sub hc hi, setIntegral_const, volume_ucell hJ, smul_eq_mul]
      simp only [dev, av, rise, ← hjd]; field_simp
    have hb : ‖∫ y in ucell J j, (v x - v y)‖ ≤ C * (J:ℝ)⁻¹ ^ (1/3:ℝ) * volume.real (ucell J j) := by
      refine norm_setIntegral_le_of_norm_le_const (volume_ucell_ne J j).lt_top fun y hy => ?_
      rw [Real.norm_eq_abs]
      refine (h x (Ioc_subset_Icc_self hx) y (Ioc_subset_Icc_self (ucell_subset hJ hj hy))).trans ?_
      have hxy : |x-y| ≤ (J:ℝ)⁻¹ := by
        obtain ⟨a1, a2⟩ := (mem_ucell J j x).mp hxj
        obtain ⟨b1, b2⟩ := (mem_ucell J j y).mp hy
        have : ((j:ℝ) + 1) / J = j / J + (J:ℝ)⁻¹ := by ring
        rw [abs_le]; constructor <;> linarith
      gcongr
    rw [e, abs_pow, abs_mul, abs_of_pos hm', ← Real.norm_eq_abs (∫ y in ucell J j, (v x - v y))]
    calc _ ≤ ((J:ℝ) * (C * (J:ℝ)⁻¹ ^ (1/3:ℝ) * volume.real (ucell J j))) ^ 2 := by gcongr
         _ = _ := by
           rw [volume_ucell hJ, show (2/3:ℝ) = (1/3) * (2:ℕ) by norm_num,
             Real.rpow_mul (by positivity), Real.rpow_natCast]
           field_simp
  exact (le_abs_self _).trans (by simpa using norm_integral_le_of_norm_le_const hb)

theorem gap_square (hf : UnitH1 f v) (hF : ∀ x, f x ≤ F) (hC : 0 ≤ C)
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |v x - v y| ≤ C * |x-y|^(1/3:ℝ))
    (hJ : 0 < J) (hm : 0 < m) :
    ∫ x, gapFn f J m x ^ 2 ∂obs f ≤ F * (98 * C^2 * (J:ℝ)⁻¹ ^ (2/3:ℝ) / m ^ 2) := by
  have hv : MemLp v 2 unitVol := hf.slope.mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hE : MemLp (fun x => hatSum J (hatCoef J f) x - f x) 2 unitVol :=
    (hatSum_memLp J _).sub (hf.memLp.restrict _)
  have e : ∀ᵐ x ∂unitVol, dev m (fun x => hatSum J (hatCoef J f) x - f x) x ^ 2 = gapFn f J m x ^ 2 := by
    filter_upwards [unit_ae] with x hx; rw [gapFn, indicator_of_mem hx]
  refine (obs_le hf hF (fun _ => sq_nonneg _) ((dev_memLp hm hE).integrable_sq.congr e)).trans ?_
  rw [← integral_congr_ae e]
  refine mul_le_mul_of_nonneg_left ?_ ((hf.nonneg 0).trans (hF 0))
  refine (osc_sq hm (err_prim hJ hf.ftc hv _) (esl_memLp hJ hv _)).trans ?_
  have hd := (proj_esl_le hJ hv hf.ftc).trans (mul_le_mul_of_nonneg_left (holder_dev hv hC h hJ)
    (by norm_num))
  exact (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 1 / m ^ 2)).trans_eq (by ring)

theorem gap_bound (hf : UnitH1 f v) (hF : ∀ x, f x ≤ F) (hJ : 0 < J) (hm : 0 < m) (x : ℝ) :
    |gapFn f J m x| ≤ 7 * J ^ 2 / m + √(slopeEnergy v / m) := by
  have hP : IsProbabilityMeasure (obs f) := hf.isProbability
  have hv : MemLp v 2 unitVol := hf.slope.mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  by_cases hx : x ∈ Ioc (0:ℝ) 1
  · rw [gapFn_eq hf hm hx]
    refine (abs_sub _ _).trans (add_le_add ((dq_bdd hf hF hJ hm).swap.row_abs x) ?_)
    refine abs_le_sqrt ((osc_sup hm hf.ftc hv hx).trans_eq ?_)
    rw [slopeEnergy, ii_eq]; ring
  · rw [gapFn, indicator_of_notMem hx, abs_zero]; positivity

end OracleCount.RegularSecond.Counter
