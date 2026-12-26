module

public import CantorBins.SmoothLimit
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-!
# A smooth density with a large gap

`smoothLargeGap : SmoothLargeGap`. The density is `1 + U` on [0,1] with `U = ∑ φ k`, the limit of
the stages of `exists_stages`. In each gap only one `φ k` is not 0, and the gaps are dense, so the
density is constant on no interval. Each old sample size keeps its wide gap in all later stages, up
to small probabilities, and so also in the limit.

Proof on paper: `oracle/notes/smooth-gap-lean.md`.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace CantorBins.Bumps
open TameBins

/-- **The gap law needs more than C^∞.** -/
theorem _root_.CantorBins.smoothLargeGap : SmoothLargeGap := by
  intro η₀ hη₀ _
  set η := min η₀ (1 / 100) with hη
  have hη0 : 0 < η := lt_min hη₀ (by norm_num)
  have hη1 : η ≤ 1 / 100 := min_le_right _ _
  obtain ⟨G, u, φ, N, hs, u0, hu, hG, hd, hφ, hφ0, hφb, hN, hw, hk⟩ := exists_stages hη0 hη1
  have sum2 : Summable fun k : ℕ => ((1 : ℝ) / 2) ^ k := summable_geometric_two
  have b0 (k : ℕ) (x : ℝ) : ‖φ k x‖ ≤ (1 / 2) ^ k := by
    simpa only [norm_iteratedFDeriv_zero] using hφb k 0 (Nat.zero_le _) x
  -- the limit
  set U : ℝ → ℝ := fun x => ∑' k, φ k x with hU
  have us (k : ℕ) (x : ℝ) : u k x = ∑ i ∈ Finset.range k, φ i x := by
    induction k with
    | zero => rw [u0]; rfl
    | succ k ih => rw [hu, ih, Finset.sum_range_succ]
  have sm (x : ℝ) : Summable fun k => φ k x := Summable.of_norm_bounded sum2 fun k => b0 k x
  have near (k : ℕ) (x : ℝ) : |U x - u k x| ≤ 2 * (1 / 2) ^ k := by
    have h1 : U x - u k x = ∑' i, φ (i + k) x := by
      rw [us, sub_eq_iff_eq_add', (sm x).sum_add_tsum_nat_add k]
    have h2 : HasSum (fun i : ℕ => ((1 : ℝ) / 2) ^ (i + k)) (2 * (1 / 2) ^ k) := by
      simpa only [pow_add] using hasSum_geometric_two.mul_right (((1 : ℝ) / 2) ^ k)
    rw [h1, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded h2 fun i => b0 _ x
  have e0 : Tendsto (fun k : ℕ => 2 * ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2
  have lim (x : ℝ) : Tendsto (fun k => u k x) atTop (𝓝 (U x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun k => ?_) e0)
    rw [Real.norm_eq_abs, abs_sub_comm]; exact near k x
  have smooth : ContDiff ℝ ∞ U := contDiff_tsum_of_eventually (v := fun _ k => (1 / 2) ^ k) hφ
    (fun _ _ => sum2) fun m _ => by
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop m] with k hk x using hφb k m hk x
  have size (x : ℝ) : |U x| ≤ η := le_of_tendsto (lim x).abs (.of_forall fun k => (hs k).size x)
  have slope (x : ℝ) : |deriv U x| ≤ η := by
    rw [← Real.norm_eq_abs]
    refine norm_deriv_le_of_lip' hη0.le (.of_forall fun y => ?_)
    refine le_of_tendsto ((lim y).sub (lim x)).norm (.of_forall fun k => ?_)
    exact convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => ((hs k).smooth.differentiable (by simp)) z) (fun z _ => (hs k).slope z)
      (mem_univ x) (mem_univ y)
  have level : ∫ t in (0 : ℝ)..1, U t = 0 := by
    have h1 (k : ℕ) : |∫ t in (0 : ℝ)..1, U t| ≤ 2 * (1 / 2) ^ k := by
      have h2 : ∫ t in (0 : ℝ)..1, u k t = 0 := (hs k).level 1 (by simp) fun J hJ hx =>
        ((hs k).inside J hJ).2.2.not_ge hx.2
      have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (f := fun t => U t - u k t) fun t _ => near k t
      rw [intervalIntegral.integral_sub (smooth.continuous.intervalIntegrable _ _)
        ((hs k).smooth.continuous.intervalIntegrable _ _), h2] at h3
      simpa using h3
    exact abs_nonpos_iff.1 (ge_of_tendsto e0 (.of_forall h1))
  have nice : Nice (dens U) := nice_dens smooth level (fun x => (size x).trans hη1)
    fun x => (slope x).trans hη1
  -- in a gap the density is that of a stage
  have fixed (k : ℕ) (J) (hJ : J ∈ G k) (x) (hx : x ∈ gap J) : U x = u k x := by
    refine tendsto_nhds_unique (lim x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop k] with j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [hu, hφ0 j J (hG hj hJ) x hx, add_zero, ih]
  refine ⟨dens U, ⟨nice.density, nice.domain, fun x hx => ?_⟩, ?_, fun a b c ha hab hb hc => ?_, ?_,
    N, hN, ?_⟩
  · rw [dens_eq hx, add_sub_cancel_left]; exact (size x).trans (min_le_left _ _)
  · exact (contDiff_const.add smooth).contDiffOn.congr fun x hx => dens_eq hx
  · -- a gap meets the interval
    obtain ⟨k, hkab⟩ := exists_nat_one_div_lt (sub_pos.2 hab)
    obtain ⟨J, hJ, hI⟩ := hd k a b ha hb hkab.le
    have hI' : (Ioo (max a J.1) (min b (J.1 + J.2)) ∩ Ioo J.1 (J.1 + J.2)).Nonempty := by
      rw [← Ioo_inter_Ioo, inter_assoc, inter_self]; exact hI
    refine (hs (k + 1)).not_const hJ hI' c (finite_empty.subset fun z hz => hz.2 ?_)
    rw [← Ioo_inter_Ioo] at hz
    have h01 : z ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hz.1.1.1.le, hz.1.1.2.le.trans hb⟩
    rw [← hc z hz.1.1, dens_eq h01, dens_eq h01, fixed _ J hJ z (Ioo_subset_Icc_self hz.1.2)]
  · -- the measure of the gaps
    set W : ℕ → Set ℝ := fun k => ⋃ J ∈ G k, gap J
    have hW : Monotone W := fun k l hkl => biUnion_subset_biUnion_left fun J hJ => hG hkl hJ
    have hWk (k : ℕ) : volume (W k) ≤ ENNReal.ofReal η := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      have e (J) : volume (gap J) = ENNReal.ofReal J.2 := by rw [gap, Real.volume_Icc]; simp
      simp only [e]
      rw [← ENNReal.ofReal_sum_of_nonneg fun J hJ => ((hs k).inside J hJ).2.1.le]
      exact ENNReal.ofReal_le_ofReal (hs k).width
    have hWU : volume (⋃ k, W k) ≤ ENNReal.ofReal η := by
      rw [hW.measure_iUnion]; exact iSup_le hWk
    have cover : Icc (0 : ℝ) 1 ⊆ {x ∈ Icc (0 : ℝ) 1 | dens U x = 1} ∪ ⋃ k, W k := fun x hx => by
      by_cases h : x ∈ ⋃ k, W k
      · exact .inr h
      · refine .inl ⟨hx, ?_⟩
        have h0 (k : ℕ) : u k x = 0 := (hs k).off x fun J hJ hxJ =>
          h (mem_iUnion.2 ⟨k, mem_biUnion hJ hxJ⟩)
        have := lim x
        simp only [h0] at this
        rw [dens_eq hx, tendsto_nhds_unique this tendsto_const_nhds, add_zero]
    have hfin : volume ({x ∈ Icc (0 : ℝ) 1 | dens U x = 1} ∪ ⋃ k, W k) ≠ ⊤ :=
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2
        ⟨(measure_mono (sep_subset _ _)).trans_lt (by simp : volume (Icc (0 : ℝ) 1) < ⊤),
          hWU.trans_lt ENNReal.ofReal_lt_top⟩)).ne
    have h1 := (measureReal_mono cover hfin).trans (measureReal_union_le _ _)
    have h2 : volume.real (⋃ k, W k) ≤ η := ENNReal.toReal_le_of_le_ofReal hη0.le hWU
    rw [Real.volume_real_Icc_of_le zero_le_one] at h1
    linarith [min_le_left η₀ (1 / 100)]
  · -- the wide gaps
    have key (k : ℕ) : 1 - 3 * (1 / 2 : ℝ) ^ k ≤
        (samples (dens U) (N k)).real (wide (dens U) (N k) (k * √(N k))) := by
      refine wide_limit nice (fun j => (hs j).nice hη1) e0 (fun j x hx => ?_) ?_
      · rw [dens_eq hx, dens_eq hx, add_sub_add_left_eq_sub]; exact near j x
      · filter_upwards [eventually_ge_atTop (k + 1)] with j hj
        have : 1 - 3 * (1 / 2 : ℝ) ^ k + 2 * (1 / 2) ^ j ≤
            (samples (dens (u j)) (N k)).real (wide (dens (u j)) (N k) (k * √(N k))) := by
          induction j, hj using Nat.le_induction with
          | base =>
            have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
            have := hw k
            rw [pow_succ]; linarith
          | succ j hj ih => have := hk j k (by omega) (k * √(N k)); rw [pow_succ]; linarith
        have h0 : (0 : ℝ) < (1 / 2) ^ j := by positivity
        linarith
    have := nice.density.prob_samples
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds key
      fun k => measureReal_le_one
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 3).const_sub 1

end CantorBins.Bumps
