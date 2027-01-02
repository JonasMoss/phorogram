module

public import RegularSecond.Counter.DriftOrders
public import RegularSecond.Counter.DriftProj
public import RegularSecond.Values.Wave

/-! # A small resonant perturbation is even smaller after projection -/

open MeasureTheory Set Filter Real
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Spline Values

variable {g h : ℝ → ℝ} {N J : ℕ}

private theorem integral_bound {u : ℝ → ℝ} {B : ℝ} (hu : ∀ x ∈ Ioc (0:ℝ) 1, |u x| ≤ B) :
    (∫ x, u x ^ 2 ∂unitVol) ≤ B ^ 2 := by
  have h := norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    (s := Ioc (0:ℝ) 1) (μ := volume) (f := fun x => u x ^ 2) (C := B ^ 2)
    fun x hx => by rw [Real.norm_eq_abs, abs_pow]; gcongr; exact hu x hx
  simpa [unitVol] using (le_abs_self _).trans h

private theorem perturbation (hg : Adm g) (hh : Adm h) (hn : 1 ≤ (N:ℝ))
    (ht : (∫ x in Ioc (0:ℝ) 1, (h x - (g x + wk N x)) ^ 2) ≤ (1 / (N:ℝ)^5)^2) :
    sqDist (dens h) (dens g) ≤ (amp N + 1 / (N:ℝ)^5)^2 ∧
      (∫ x, (h x - g x)^2 ∂unitVol) ≤
      2 * (1 / (N:ℝ)^5)^2 + 2 * (8 * amp N * N)^2 := by
  let t := fun x => h x - (g x + wk N x)
  have ha : 0 ≤ amp N := div_nonneg (log_nonneg hn) (by positivity)
  have hW := Values.memLp_of_continuous (show Continuous (wk N) by unfold wk waveSlope; fun_prop)
  have hT : MemLp t 2 (volume.restrict (Icc (0:ℝ) 1)) := hh.slope.sub (hg.slope.add hW)
  constructor
  · rw [sqDist_eq]
    apply integral_bound
    intro x hx
    have hx' := Ioc_subset_Icc_self hx
    have hte : |Values.prim t x| ≤ 1 / (N:ℝ)^5 := by
      have hs : Ioc 0 x ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_right hx.2
      have ht1 : MemLp t 2 unitVol := hT.mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      have hh1 : (∫ y in Ioc 0 x, t y ^ 2) ≤ (1 / (N:ℝ)^5)^2 :=
        (setIntegral_mono_set ht1.integrable_sq (.of_forall fun _ => sq_nonneg _)
          hs.eventuallySubset).trans ht
      rw [Values.prim, intervalIntegral.integral_of_le hx.1.le]
      have hb := sq_setIntegral_le measure_Ioc_lt_top.ne
        (ht1.mono_measure (Measure.restrict_mono hs le_rfl))
      rw [Real.volume_real_Ioc_of_le hx.1.le, sub_zero] at hb
      exact abs_le_of_sq_le_sq (hb.trans ((mul_le_of_le_one_left
        (integral_nonneg fun _ => sq_nonneg _) hx.2).trans hh1)) (by positivity)
    have hsum : h = fun x => g x + wk N x + t x := by ext; unfold t; ring
    have he : dens h x - dens g x = Values.wave (amp N) (2*N) x + Values.prim t x := by
      rw [hsum, dens_add (show MemLp (fun x => g x + wk N x) 2 _ from hg.slope.add hW) hT hx',
        dens_add hg.slope hW hx', wk, prim_wave]
      ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ hte)
    rw [Values.wave, abs_mul, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha (abs_sin_le_one _)
  · have hw : (∫ x, wk N x ^ 2 ∂unitVol) ≤ (8 * amp N * N)^2 := by
      apply integral_bound
      intro x _
      rw [wk, waveSlope, abs_mul, abs_of_nonneg (by positivity : 0 ≤ amp N * _)]
      refine (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans ?_
      push_cast
      calc _ ≤ amp N * (4 * (2 * N)) := by gcongr; exact pi_lt_four.le
        _ = _ := by ring
    have iw : Integrable (fun x => wk N x ^ 2) unitVol := (hW.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).integrable_sq
    have it : Integrable (fun x => t x ^ 2) unitVol := (hT.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).integrable_sq
    have i : Integrable (fun x => (h x - g x)^2) unitVol :=
      ((hh.slope.sub hg.slope).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).integrable_sq
    calc
      _ ≤ ∫ x, 2 * t x ^ 2 + 2 * wk N x ^ 2 ∂unitVol := by
        refine integral_mono i ((it.const_mul 2).add (iw.const_mul 2)) ?_
        intro x
        dsimp only [t]
        nlinarith [sq_nonneg (h x - g x - 2 * wk N x)]
      _ ≤ _ := by
        rw [integral_add (it.const_mul _) (iw.const_mul _), integral_const_mul, integral_const_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) (mul_le_mul_of_nonneg_left hw (by positivity))

theorem stage_comparison (hg : Good g) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℝ → ℝ, Adm h →
      (∫ x in Ioc (0:ℝ) 1, (h x - (g x + wk N x)) ^ 2) ≤ (1 / (N:ℝ)^5)^2 →
      let J := ⌈c * (size (slopeEnergy g) N : ℝ) ^ (1/4:ℝ)⌉₊
      0 < J ∧ (∫ x, esl (dens g) g J (hatCoef J (dens h)) x ^ 2 ∂unitVol) ≤ 1 / N ∧
        (∫ x, (h x - g x)^2 ∂unitVol) ≤ 1 / √N := by
  obtain ⟨L, hL, hl⟩ := hg.lip
  filter_upwards [eventually_ge_atTop 1, cells_bounds hg.energy hc, stage_orders hL]
    with N hn ⟨hJ, hu, hi⟩ ho h hh ht
  obtain ⟨he, hv⟩ := perturbation hg.toAdm hh (by exact_mod_cast hn) ht
  obtain ⟨h1, h2⟩ := ho _ hu hi
  refine ⟨hJ, ?_, hv.trans h2⟩
  have hg' : MemLp g 2 unitVol := hg.slope.mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  apply (proj_comparison hJ hg' (show Prim (dens g) g from hg.unitH1.ftc)
    (hh.unitH1.memLp.restrict _)).trans
  refine le_trans ?_ h1
  exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_left (integral_bound (fun _ hx => dev_lip hJ hg' hL (fun x _ y _ => hl x y) hx))
      (by positivity))

end OracleCount.RegularSecond.Counter
