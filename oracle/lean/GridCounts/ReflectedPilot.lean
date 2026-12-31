module
public import GridCounts.MixPilot
public import KernelSlope.Uniform
import Mathlib.Tactic

/-! # Sample windows with the reflected Gaussian pilot

For oracle/notes/ratio-one-general.md, §§1–3, Corollary 3. The
oracle fit and the reflected pilot fit use the same observations.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open scoped Topology
open KernelSlope Asymptotics

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {b : ℕ → ℝ}

theorem reflected_pilot_slopes (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/Real.log (n:ℝ)) atTop atTop) :
    PilotSlopes f (fun n X => kernelPilot (b n) X) := by
  obtain ⟨M,hM,h⟩ := kernel_uniform_slope hf hp hb hnb
  refine ⟨M,hM,?_⟩
  intro s ε η hs he hη
  have hlim : Tendsto (fun n : ℕ => 4/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h hs he,hb.eventually self_mem_nhdsWithin,
    hlim.eventually (gt_mem_nhds hη)] with n hn hb' hsmall
  obtain ⟨bad,hm,hp',hw⟩ := hn
  refine ⟨bad,hm,hp'.trans (show 4/(n:ℝ) < η from hsmall).le,?_⟩
  intro X hx
  have hcont := kernelPilot_contDiff (show 0 < b n from hb') X
  exact ⟨⟨hM,hcont.continuous.continuousOn,(hcont.differentiable one_ne_zero).differentiableOn,
    fun t ht => (hw X hx).1 t (Ioo_subset_Icc_self ht)⟩,
    fun t ht => (hw X hx).2 t (Ioo_subset_Icc_self ht)⟩

/-- The sample comparison of Corollary 3 with explicit bandwidth conditions. -/
theorem reflected_pilot_windows {T : ℕ → ℝ} {G : ℕ → ℕ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (h : SampleRegime T (fun n => G n))
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/Real.log (n:ℝ)) atTop atTop) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∃ (N : ℕ) (K : ℝ), 0 < N ∧ 0 ≤ K ∧ ∀ {ζ R η : ℝ}, 0 < ζ → 0 < R → 0 < η →
        ∀ᶠ n in atTop, ∃ d : ℝ, 2*R/T n ≤ d ∧ d ≤ 2*R/T n+1/(G n:ℝ) ∧
          ∃ k m p, ∃ v : GuardedCover n k m p (T n) (G n) 0 δ ζ R f, v.Tiled N d ∧
            v.PilotComparison (kernelPilot (b n)) η
              ((K/R + K*ζ + F*δ^((8:ℝ)/15)) * (T n*(G n/T n)^((1:ℝ)/5))) := by
  exact sample_pilot_windows hf hp h hsmall
    (reflected_pilot_slopes hf (fun x hx => (hp x hx).le) hb hnb)

end OracleCount.GridCone
