module
public import GridCounts.StableWidthContact
public import GridCounts.StableWidthCoupling
public import GridCounts.StableWidthLaw
public import GridCounts.StableWidthMean
import Mathlib.Tactic

/-! # Long bins of near-optimal Gaussian routes

For oracle/notes/ratio-one-general.md §8, zero-price stability.
On a fixed lattice take the sample size as large as needed for the
bridge approximation. The contact estimates are uniform in this
sample size, so the expected count loses no factor in the mesh.
-/

open Set MeasureTheory Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open scoped NNReal Topology
open ProbabilityTheory OracleCount.Penalised.Local

/-- The same bound holds for every positive spacing, even for the
larger family compared only with a single bin. -/
theorem stable_width_peak (R : ℝ) (hR : 0 < R) :
    ∃ C > (0:ℝ), ∀ {u L b : ℝ} (hu : 0 < u), 0 < L → L ≤ R → 0 < b → b ≤ R →
      let V := fun p => widthPeak (sampleSites_finite 0 0 L hu) b (linePath p)
      Integrable V lineLaw ∧ (∫ p, V p ∂lineLaw) ≤ C/√b := by
  obtain ⟨A,hA,hr⟩ := stable_width_root
  let D := 1+(2*(R^3/12+1/4)+2)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨(1+D*(A+A))*√R,by positivity,?_⟩
  intro u L b hu hL hLR hb hbR
  have hs := sampleSites_finite 0 0 L hu
  obtain ⟨m,hm,hpow⟩ := stable_width_depth hb hbR
  have hmb := hm.trans (div_le_div_of_nonneg_left hb.le hL hLR)
  obtain ⟨n,hn,hmn,Ω,mo,μ,hμ,Z,W,E,hZ,hW,he,hE,hg⟩ := stable_width_coupling m
    (by positivity : 0 < (u/L)/2) (div_pos hb hR)
  obtain ⟨U,hi,hU,h₀,ha⟩ := hr hn (by decide : 0 < 2) hmn hZ
  obtain ⟨V,hj,hV,h₁,hc⟩ := hr hn (by decide : 1 < 2) hmn hZ
  have hw := hW.toIsPreBrownianReal
  have hlaw := widthPeak_law hs hL b hw
  let P := fun ω => widthPeak hs b (widthScaled L (fun t => W t ω))
  have hp (ω) : P ω ≤ R/b := by
    refine widthPeak_le hs (by positivity) ?_
    intro x j hx _
    have hw' := hx.longBins_width hb
    rw [sub_zero] at hw'
    exact hw'.trans (div_le_div_of_nonneg_right hLR hb.le)
  have hgood : ∀ᵐ ω ∂μ, ω ∉ E → P ω ≤ D*(U ω+V ω)*√((2:ℝ)^m) := by
    filter_upwards [hg,ha,hc,hw.eval_zero_ae_eq_zero] with ω hg' ha' hc' hz hω
    obtain ⟨Y,hY,hY'⟩ := hg' hω
    have := h₀ ω
    have := h₁ ω
    refine widthPeak_le hs (by positivity) ?_
    intro x j hx hcost
    exact hx.stable_width_contact hL hLR hu hz hcost Y hY hY' hmb ha' hc'
  obtain ⟨hip,hbp⟩ := stable_width_integral hb hbR hd hA.le hpow he hE
    hlaw.aemeasurable_snd.aestronglyMeasurable (fun _ => widthPeak_nonneg _ _ _)
    hp hi hU h₀ hj hV h₁ hgood
  exact ⟨hlaw.integrable_iff.mpr hip,hlaw.integral_eq.le.trans hbp⟩

/-- Uniform first-moment bound for the number of bins longer than b,
simultaneously for all routes within 1/4 of optimal Gaussian cost. -/
theorem stable_width (R : ℝ) (hR : 1 ≤ R) :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → (k:ℝ)*u ≤ R →
      ∀ b : ℝ, 0 < b → b ≤ R →
      ∃ V : Path × Path → ℝ, Integrable V lineLaw ∧ (∫ p, V p ∂lineLaw) ≤ C / √b ∧
        ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧ ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
            ((longBins x j b).card:ℝ) ≤ V p := by
  obtain ⟨C,hC,h⟩ := stable_width_peak R (zero_lt_one.trans_le hR)
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu k hk hkR b hb hbR
  change 0 < u at hu
  have hL : 0 < u*(k:ℝ) := by positivity
  rw [mul_comm] at hkR
  obtain ⟨hi,hb'⟩ := h hu hL hkR hb hbR
  refine ⟨_,hi,hb',.of_forall fun p => ⟨widthPeak_nonneg _ _ _,?_⟩⟩
  intro x j hx
  exact hx.le_widthPeak _ hL b

end OracleCount.GridCone
