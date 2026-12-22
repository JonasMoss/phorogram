module

public import LineUpper.Interval
public import RateLadder.Sobolev
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! o(n) occupied bins on the line for every density in
H¹(ℝ). Neither the partitions nor the positions of their bins are restricted. -/

open MeasureTheory Set Filter Asymptotics
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {f : ℝ → ℝ} {u v : ℝ}

/-- Probability densities in H¹(ℝ): absolutely continuous on bounded intervals, with f and its
derivative square integrable. No condition on zeros, on monotonicity or on moments. -/
structure LineH1 (f : ℝ → ℝ) : Prop where
  density : SquareDensity f
  ac : ∀ a b, AbsolutelyContinuousOnInterval f a b
  deriv_sq : Integrable fun x => deriv f x ^ 2

theorem ClassicalH1.lineH1 (h : ClassicalH1 f) (hf : SquareDensity f) : LineH1 f :=
  ⟨hf, fun _ _ => h.smooth.contDiffOn.absolutelyContinuousOnInterval,
    (memLp_two_iff_integrable_sq (h.smooth.continuous_deriv le_rfl).aestronglyMeasurable).mp h.deriv_sq⟩

theorem CountBound.outside (hf : SquareDensity f) (n : ℕ) {u v : ℝ} (huv : u ≤ v) :
    CountBound f n (Ico u v)ᶜ (n*(1-∫ x in u..v, f x)) := by
  have h := CountBound.tally hf n (measurableSet_Ico (a := u) (b := v)).compl
  rwa [setIntegral_compl measurableSet_Ico hf.integrable, hf.total, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le huv] at h

/-- For every ε the greatest count has mean at most εn eventually. -/
theorem LineH1.eventually_le (h : LineH1 f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, CountBound f n univ (ε*n) := by
  have h1 : Tendsto (fun R : ℝ => ∫ x in -R..R, f x) atTop (𝓝 1) := by
    rw [← h.density.total]
    exact intervalIntegral_tendsto_integral h.density.integrable tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨R, hR1, hR⟩ := ((h1.eventually (lt_mem_nhds (show 1-ε/2 < 1 by linarith))).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨C, hC, hloc⟩ := local_upper h.density (show -R < R by linarith) (h.ac _ _)
    h.deriv_sq.intervalIntegrable
  have h2 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually_ge_atTop (2*C/ε), eventually_gt_atTop 0] with n hn hn0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have h3 := (hloc n).union (CountBound.outside h.density n (show -R ≤ R by linarith))
  rw [union_compl_self] at h3
  refine h3.mono subset_rfl ?_
  have h4 : C*(n:ℝ)^(2/3:ℝ) ≤ ε/2*n := by
    have h5 : (n:ℝ) = (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(2/3:ℝ) := by rw [← Real.rpow_add hn']; norm_num
    have h6 : C ≤ ε/2*(n:ℝ)^(1/3:ℝ) := by
      rw [div_le_iff₀ hε] at hn; linarith
    calc _ ≤ ε/2*(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(2/3:ℝ) := by gcongr
      _ = _ := by rw [mul_assoc, ← h5]
  have h7 : n*(1-∫ x in -R..R, f x) ≤ n*(ε/2) := by gcongr; linarith
  linarith

/-- **o(n) occupied bins on the line.** For every density in H¹(ℝ) the mean of the greatest
number of occupied bins among fits near the infimum is o(n). -/
theorem LineH1.sublinear (h : LineH1 f) :
    (fun n : ℕ => upperMean (sampleLaw n (tailLaw f)) (greatestCount f)) =o[atTop]
      fun n : ℕ => (n:ℝ) := by
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [h.eventually_le hε] with n hn
  rw [Real.norm_of_nonneg (upperMean_nonneg _ _), Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact hn.greatest

end OracleCount
