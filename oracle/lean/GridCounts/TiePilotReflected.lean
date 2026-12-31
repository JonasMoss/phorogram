module
public import GridCounts.TiePilotFixed
public import GridCounts.LocalSingle
import Mathlib.Tactic

/-! # Reflected pilot slopes under Theorem 1's oscillation assumption

For oracle/notes/ratio-one-general.md, §§1 and 5, Step 3a.
The deterministic tolerance includes the cutoff error. The event of
a large slope has probability at most 8/n, independently of how slowly
the probability of a large local oscillation tends to zero.
-/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {b G : ℕ → ℝ} {ζ R : ℝ}

/-- Scaled contribution of truncating the reflected slope. -/
private theorem tie_cutoff_limit (hg : SampleRegime cubeTime G)
    (hu : Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5) * (log (n:ℝ)/cubeTime n))
      atTop (𝓝 0)) :
    Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5) * (1/(n:ℝ)^10)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hg.fine.eventually_gt_atTop 0] with n hn
    positivity
  filter_upwards [hg.fine.eventually_gt_atTop 0,stepOmega_log (A := 0) le_rfl] with n hn h
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hn.le _)
  simpa [stepOmega] using h

theorem tie_pilot_reflected (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hlog : Tendsto (fun n => b n * log (n:ℝ)) atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop)
    (hg : SampleRegime cubeTime G)
    (hu : Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5) * (log (n:ℝ)/cubeTime n))
      atTop (𝓝 0))
    (hz : 0 < ζ) (hR : 0 < R) (hosc : TieOscillation f b G ζ R) :
    ∃ D ≥ (0:ℝ), ∃ ω : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ ω n) ∧
      Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5)*ω n) atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ {x l r : ℝ} {χ : ℝ → ℝ},
        x ∈ Icc ζ (1-ζ) → LocalCutoff ζ x χ → ζ ≤ l → l ≤ r → r ≤ 1-ζ →
        x-R/cubeTime n ≤ l → r ≤ x+R/cubeTime n →
        TieSlopes f n l r x D (ω n) δ (kernelPilot (b n)) (cutSlope χ (b n) x) := by
  obtain ⟨M,hM,hs⟩ := kernel_uniform_slope hf hp hb hnb
  obtain ⟨w,ht,ho⟩ := tie_tolerance hg (fun n η =>
    ∃ V : Set (Fin n → ℝ), MeasurableSet V ∧ (iidLaw (densLaw f) n).real V ≤ η ∧
      ∀ X ∉ V, ∀ x ∈ Icc ζ (1-ζ), ∀ y ∈ Icc ζ (1-ζ), cubeTime n*|x-y| ≤ 2*R →
        (G n/cubeTime n)^((17:ℝ)/5) *
          |deriv (kernelPilot (b n) X) x - deriv (kernelPilot (b n) X) y| ≤ η)
    (fun η hη => hosc η hη η hη)
  let ω := fun n => w n + 1/(n:ℝ)^10
  have hw : ∀ᶠ n in atTop, 0 ≤ ω n :=
    ho.mono fun _ h => add_nonneg h.1 (by positivity)
  refine ⟨M+1,by positivity,ω,hw,?_,?_⟩
  · simpa only [ω,mul_add,add_zero] using ht.add (tie_cutoff_limit hg hu)
  intro δ hδ
  filter_upwards [hg.root,hg.fine.eventually_gt_atTop 0,hs hz zero_lt_one,ho,hw,
    ht.eventually (gt_mem_nhds hδ),reflected_cutoff_error hz hb hlog hnb,
    hb.eventually self_mem_nhdsWithin,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1]
    with n hT hL hs' ho' hw' hv hcut hpos hn
  intro x l r χ hx hc hl _ hr h₁ h₂
  obtain ⟨U,hu',hpu,hU⟩ := hs'
  obtain ⟨_,V,hv',hpv,hV⟩ := ho'
  obtain ⟨Z,hz',hpz,hZ⟩ := step_support f n
  refine ⟨measurable_cutSlope hc.meas _ _ _,U ∪ Z,V,hu'.union hz',hv',?_,hpv.trans (le_of_lt hv),?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [hpz,add_zero]
    exact hpu.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  intro X hX
  have htr := hcut hx hc X (hZ X (fun h => hX (.inr h)))
  have hbound := (hU X (fun h => hX (.inl h))).1
  have hstrip : Icc ζ (1-ζ) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hz.le (sub_le_self _ hz.le)
  have hwin : Ioo l r ⊆ Icc ζ (1-ζ) := Ioo_subset_Icc_self.trans (Icc_subset_Icc hl hr)
  have hd := kernelPilot_contDiff (show 0 < b n from hpos) X
  have ha : BoundedSlope l r (M+1) (kernelPilot (b n) X) :=
    ⟨by positivity,hd.continuous.continuousOn,(hd.differentiable one_ne_zero).differentiableOn,
      fun t htt => (hbound t (hstrip (hwin htt))).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hq : |cutSlope χ (b n) x X| ≤ M+1 := by
    have hle : 1/(n:ℝ)^10 ≤ 1 :=
      (div_le_one (zero_lt_one.trans_le (one_le_pow₀ hn))).mpr (one_le_pow₀ hn)
    rw [abs_sub_comm] at htr
    linarith only [htr,hle,hbound x (hstrip hx),
      abs_sub_abs_le_abs_sub (cutSlope χ (b n) x X) (deriv (kernelPilot (b n) X) x)]
  refine ⟨ha,?_,?_⟩
  · have hdiff : Differentiable ℝ (stepLine f x (cutSlope χ (b n) x X)) :=
      fun t => (stepLine_deriv _ _ _ t).differentiableAt
    refine ⟨ha.nonneg,hdiff.continuous.continuousOn,hdiff.differentiableOn,?_⟩
    intro t _
    rwa [(stepLine_deriv _ _ _ t).deriv]
  intro hvX
  refine (step_line_slopes f ha hq hw' ?_).2
  intro t htt
  have ht' : |t-x| ≤ R/cubeTime n := abs_le.mpr ⟨by linarith [htt.1],by linarith [htt.2]⟩
  have hdist := ((le_div_iff₀' hT).mp ht').trans (show R ≤ 2*R by linarith)
  have hosc' := (mul_le_mul_iff_right₀ (rpow_pos_of_pos hL _)).mp
    (hV X hvX t (hwin htt) x hx hdist)
  exact (abs_sub_le _ _ _).trans (add_le_add hosc' htr)

end OracleCount.GridCone
