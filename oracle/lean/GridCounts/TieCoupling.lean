module
public import GridCounts.PathPilot
import GridCounts.GMomentTail
import Mathlib.Tactic

/-! # Failure probability for the near-tie comparison

For oracle/notes/ratio-one-general.md, §5, Step 3a(e).
Retain the quadratic KMT tail and pay twice the window mass, once for
Poisson sampling and once for transfer back to the fixed sample. The
resulting path kernel also works in the independent slope comparison.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot KernelSlope

variable {f : ℝ → ℝ} {R : ℝ}

theorem tie_coupling (hf : H1Density f) (hR : 0 < R) :
    ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n in atTop, ∀ {l r : ℝ},
      0 ≤ l → l ≤ r → r ≤ 1 → cubeTime n*(r-l) ≤ 2*R →
      ∃ (J : Measure (LocalPoints × WindowPath l r)) (_ : IsProbabilityMeasure J),
        StrongWindow f n l r C (K/cubeTime n) (K/cubeTime n) J := by
  have := hf.prob
  have hf' : ContinuousOn f (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using hf.ac.continuousOn
  obtain ⟨v,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf'
  have hp := densLaw_le_volume (f := f) (D := |f v|) fun _ ht =>
    (hmax ht).trans (le_abs_self _)
  obtain ⟨C,hC,K,hK,h⟩ := moment_tail hf
  refine ⟨2*C,by positivity,K+4 * |f v| * R,by positivity,?_⟩
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually_ge_atTop 1,
    ht.eventually_gt_atTop (2 * |f v| * R)] with n hn ht' hsmall
  intro l r hl hlr hr hw
  have ht₀ := zero_lt_one.trans_le ht'
  have hw' := (le_div_iff₀' ht₀).mpr hw
  rw [mul_div_assoc] at hw'
  have hm : (densLaw f).real (Ico l r) ≤ 2 * |f v| * R/cubeTime n := by
    rw [mul_div_assoc]
    refine local_window_mass (x := (l+r)/2) (abs_nonneg _) hp (by positivity) ?_
    intro t ht
    exact abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hp' := hm.trans_lt ((div_lt_one ht₀).mpr hsmall)
  obtain ⟨Ω,_,μ,_,X,W,E,hX,hW,_,hE,hgood⟩ := h n hn
  have hk : μ.real {ω | ∃ t ∈ Icc (0:ℝ) 1,
      C*log (n:ℝ) < |bridgeError f (X ω) (fun s => W s ω) t|} ≤ K/cubeTime n := by
    refine (measureReal_mono ?_).trans (hE.trans (div_le_div_of_nonneg_left hK.le ht₀ ?_))
    · rintro ω ⟨t,htu,htω⟩
      exact by_contra fun he => htω.not_ge ((hgood ω he).2 t htu)
    · rw [← cubeTime_cube n,← pow_mul]
      exact le_self_pow₀ ht' (by decide)
  obtain ⟨J,B,hJ,hj,hg,hB,hb⟩ :=
    path_window_comparison hf hn ht₀ (cubeTime_cube n) hl hlr hr hp' hX hW hk
  rw [← mul_assoc] at hB
  have htotal : J.real B + (densLaw f).real (Ico l r) ≤ (K+4 * |f v| * R)/cubeTime n := by
    refine (add_le_add (hb.trans (add_le_add le_rfl hm)) hm).trans_eq ?_
    ring
  exact ⟨J,hJ,hj,hg,B,hB,(le_add_of_nonneg_right measureReal_nonneg).trans htotal,
    (local_path_transfer hn measurableSet_Ico hj hB.1).trans htotal⟩

/-- The independent slope approximation is uniform over the choice of
path kernel and over the tolerances used in the strong approximation. -/
theorem tie_agreement [IsProbabilityMeasure (densLaw f)]
    (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝[>] 0))
    (htb : Tendsto (fun n => cubeTime n * b n) atTop atTop)
    {ζ ε : ℝ} (hz : 0 < ζ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {x l r C δ η : ℝ} {J : Measure (LocalPoints × WindowPath l r)}
      [IsProbabilityMeasure J], x ∈ Icc ζ (1-ζ) → x-R/cubeTime n ≤ l → r ≤ x+R/cubeTime n →
      StrongWindow f n l r C δ η J →
      (∀ s : ℝ, WindowAgreement f n l r ε J (fun _ => s)) ∧
      ∀ χ, LocalCutoff ζ x χ → WindowAgreement f n l r ε J (cutSlope χ (b n) x) := by
  filter_upwards [fixed_single_window hf hR he,
    gaussian_single_window hf hp hb htb hz hR he] with n hd hg
  intro x l r C δ η J _ hx h1 h2 hj
  have hw : ∀ t ∈ Ico l r, |x-t| ≤ R/cubeTime n :=
    fun _ ht => abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨fun s => ?_,fun χ hχ => ?_⟩
  · exact (hd measurableSet_Ico hw s).disintegrate measurableSet_Ico measurable_const hj.record
  · exact (hg hx measurableSet_Ico hw hχ).disintegrate measurableSet_Ico
      (measurable_cutSlope hχ.meas _ _ _) hj.record

end OracleCount.GridCone
