module
public import HaarRisk.ShiftUniform
import Mathlib.Tactic

/-! One common shift of the dyadic grid, chosen with full hindsight, does not lower the
floor for keep-or-drop estimators. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open Information GeneralPilot

variable {f : ℝ → ℝ}

theorem scale_sq (n : ℕ) : widthScale n ^ 2 = (n:ℝ)^(2/3:ℝ) := by
  rw [widthScale, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

/-- From bounds with small loss to a bound on the lower limit. -/
theorem floor_liminf {C : ℝ} {R : ℕ → ℝ≥0∞} (h : ∀ ε : ℝ, 0 < ε → ∃ p : ℕ → ℝ≥0∞,
    Tendsto p atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ENNReal.ofReal (C-ε) * (1 - p n) ≤ R n) :
    ENNReal.ofReal C ≤ liminf R atTop := by
  have h1 (ε : ℝ) (hε : 0 < ε) : ENNReal.ofReal (C-ε) ≤ liminf R atTop := by
    obtain ⟨p,hp,hR⟩ := h ε hε
    have ht : Tendsto (fun n => ENNReal.ofReal (C-ε) * (1 - p n)) atTop
        (𝓝 (ENNReal.ofReal (C-ε) * (1-0))) :=
      ENNReal.Tendsto.const_mul (ENNReal.Tendsto.sub tendsto_const_nhds hp (.inl ENNReal.one_ne_top))
        (.inr ENNReal.ofReal_ne_top)
    rw [tsub_zero, mul_one] at ht
    rw [← ht.liminf_eq]
    exact liminf_le_liminf hR
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (C-ε)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal C)) := by
    have : Tendsto (fun ε : ℝ => C-ε) (𝓝 0) (𝓝 (C-0)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at this
    exact (ENNReal.continuous_ofReal.tendsto C).comp (this.mono_left nhdsWithin_le_nhds)
  exact le_of_tendsto ht (eventually_mem_nhdsWithin.mono h1)

theorem exp_small {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n * Real.exp (-κ * widthScale n))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 κ hκ).comp scale_top
  rw [← ENNReal.ofReal_zero]
  refine (ENNReal.continuous_ofReal.tendsto 0).comp (h.congr fun n => ?_)
  simp only [Function.comp_apply]
  rw [show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast, scale_cube]

theorem scale_le {s v : ℝ} (hs : 0 < s) {L : ℝ≥0∞} (h : ENNReal.ofReal (v/s) ≤ L) :
    ENNReal.ofReal v ≤ ENNReal.ofReal s * L := by
  calc ENNReal.ofReal v = ENNReal.ofReal s * ENNReal.ofReal (v/s) := by
        rw [← ENNReal.ofReal_mul hs.le, mul_div_cancel₀ _ hs.ne']
    _ ≤ _ := by gcongr

/-- The least squared error of a keep-or-drop estimator over all origins θ and all choices of
coefficients. Origin and choices may depend on the sample X and on the density f. -/
def bestShift (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ≥0∞ :=
  ⨅ (θ : ℝ) (g : ℝ → ℝ) (_ : KeepOrDrop θ X g)
    (_ : MemLp g 2 (volume.restrict (Ioc 0 1))), ENNReal.ofReal (sqDist g f)

theorem ext_dist (g f : ℝ → ℝ) : (∫ x in (0:ℝ)..1, (ext f x - g x)^2) = sqDist g f := by
  unfold sqDist
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  simp only [ext_eq hx]
  ring

theorem ext_memLp (hf : H1Density f) : MemLp (ext f) 2 (volume.restrict (Ioc 0 1)) := by
  obtain ⟨B,hB⟩ := density_bound hf
  exact MemLp.of_bound hf.dens.cont.aestronglyMeasurable B
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hf.dens.nonneg x)]; exact hB x)

/-- **One global shift does not beat the floor.** For every density f in H¹[0,1],
liminf n^(2/3) E inf ‖g-f‖² ≥ K E|Z|^(4/3) ∫|f f'|^(2/3), where the infimum is over all
origins of the dyadic grid and all estimators g that keep or drop each empirical
coefficient. The integral is the lower integral, so no measurability is assumed. -/
theorem shift_floor (hf : H1Density f) :
    ENNReal.ofReal (haarK * J f) ≤ liminf (fun n : ℕ =>
      ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * ∫⁻ X, bestShift f X ∂sampleLaw f n) atTop := by
  apply floor_liminf
  intro ε hε
  obtain ⟨κ,hκ,h⟩ := shift_uniform hf hε
  refine ⟨_, exp_small hκ, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n ⟨A,hA,hp,hX⟩ hn
  have := hf.dens.prob
  rw [hf.law_ext] at hp this
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (mul_le_mul_right (tsub_le_tsub_left hp 1) _) (lower_integral hA fun X hXA => ?_)
  have hs : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := by positivity
  apply scale_le hs
  refine le_iInf fun θ => le_iInf fun g => le_iInf fun hg => le_iInf fun hg2 => ?_
  have hh := hX X hXA θ g hg
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hg2.integrable one_le_two))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((ext_memLp hf).sub hg2).integrable_sq)
  rw [ext_dist, scale_sq] at hh
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' hs).mpr hh)

end OracleCount.HaarRisk
