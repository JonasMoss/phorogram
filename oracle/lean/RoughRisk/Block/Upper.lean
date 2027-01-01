module

public import RoughRisk.Block.Mix
public import JumpRisk.Oracle.Upper

/-! # The upper bound for rough densities

The block risks, cut off at a constant, have a limit in the mean (`slope_average`,
`slope_cut_limit`). So the total length of the bad blocks is small for a large cut-off level, and
condition (A) bounds the number of bins there. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk JumpRisk

variable {f : ℝ → ℝ} {M κ : ℝ} {T k : ℕ}

/-- The scaled risk of the model at x, with the mean square slope. -/
def slopeRisk (f : ℝ → ℝ) (T k : ℕ) (x : ℝ) : ℝ := modelRisk |slope f x| (f x) (1/k) (T*k)

theorem slopeRisk_nonneg (h : BDens f M) (T k : ℕ) (x : ℝ) : 0 ≤ slopeRisk f T k x :=
  modelRisk_nonneg _ (h.nonneg x) (by positivity) _

theorem slopeRisk_meas (h : BDens f M) (hs : AEStronglyMeasurable (slope f) unitVol) (T k : ℕ) :
    AEStronglyMeasurable (slopeRisk f T k) unitVol :=
  (modelRisk_continuous (1/k) (T*k)).comp_aestronglyMeasurable
    (hs.norm.prodMk h.meas.aestronglyMeasurable)

/-- The mean over the blocks of the block risks, cut off at κ. -/
theorem slope_average (h : BDens f M) (hd : ∀ᵐ x ∂unitVol, SlopeAt f x (slope f x))
    (hT : 0 < T) (hk : 0 < k) (hκ : 0 ≤ κ) :
    Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (blocks T n),
      min (blockRisk f n (blocks T n) (T*k) J) κ)/blocks T n) atTop
        (𝓝 (∫ x, min (slopeRisk f T k x) κ ∂unitVol)) := by
  have h1 : Tendsto (fun n : ℕ => ∫ x, min (blockRisk f n (blocks T n) (T*k)
      ⌊(blocks T n:ℝ)*x⌋₊) κ ∂unitVol) atTop (𝓝 (∫ x, min (slopeRisk f T k x) κ ∂unitVol)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => κ) (fun n => ?_)
      (integrable_const κ) (fun n => ae_of_all _ fun x => ?_) ?_
    · exact (step_measurable (fun J => min (blockRisk f n (blocks T n) (T*k) J) κ)
        _).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (le_min (blockRisk_nonneg _ _ _ _ _) hκ)]
      exact min_le_right _ _
    · filter_upwards [ae_Ioo, hd] with x hx hd
      exact (slope_block h hT hk ⟨hx.1.le, hx.2⟩ hd).min tendsto_const_nhds
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact step_integral (fun J => min (blockRisk f n (blocks T n) (T*k) J) κ) (blocks_pos hT hn)

/-- The limit for T = k = q large. -/
theorem slope_cut_limit (h : BDens f M) (hs : AEStronglyMeasurable (slope f) unitVol)
    (hκ : 0 ≤ κ) :
    Tendsto (fun q : ℕ => (∫ x, min (slopeRisk f q q x) (q*κ) ∂unitVol) / q) atTop
      (𝓝 (∫ x, min (sharpC * roughRate f x) κ ∂unitVol)) := by
  simp_rw [← integral_div]
  refine tendsto_integral_of_dominated_convergence (fun _ => κ) (fun q => ?_)
    (integrable_const κ) (fun q => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact (((slopeRisk_meas h hs q q).aemeasurable.min aemeasurable_const).div_const
      _).aestronglyMeasurable
  · have h1 := slopeRisk_nonneg h q q x
    rw [Real.norm_of_nonneg (div_nonneg (le_min h1 (by positivity)) (Nat.cast_nonneg _))]
    exact div_le_of_le_mul₀ (Nat.cast_nonneg _) hκ ((min_le_right _ _).trans_eq (mul_comm _ _))
  · have h1 := (modelRisk_tendsto (abs_nonneg (slope f x)) (h.nonneg x)).min
      (tendsto_const_nhds (x := κ))
    rw [mul_comm |slope f x|] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    rw [← min_div_div_right hq'.le, mul_div_cancel_left₀ _ hq'.ne']
    rfl

/-- The number of bins with the full bias M/n. -/
theorem full_card (hM : 0 < M) {n : ℕ} (hn : 0 < n) {S : Finset (ℝ × ℝ)} {c : ℝ}
    (hS : ∀ I ∈ S, M/n ≤ bias f I.1 I.2) (hc : rough f S ≤ c) :
    (S.card:ℝ) * M^(1/3:ℝ) ≤ c * (n:ℝ)^(1/3:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (S.card:ℝ) * (M/n)^(1/3:ℝ) ≤ c := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ _ fun I hI => ?_).trans hc
    exact Real.rpow_le_rpow (by positivity) (hS I hI) (by norm_num)
  rwa [Real.div_rpow hM.le hn'.le, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h1

/-- Partitions of [0,1] with the risk of the limit. -/
theorem rough_fits (h : BDens f M) (hA : NoGather f)
    (hd : ∀ᵐ x ∂unitVol, SlopeAt f x (slope f x)) (hs : AEStronglyMeasurable (slope f) unitVol)
    (hi : Integrable (roughRate f) unitVol) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Fits (iidLaw (densLaw f) n) f 0 1
      ((n:ℝ)^(1/3:ℝ)*(roughLimit f + ε)) := by
  have hM := bound_pos h
  have hr (x : ℝ) : 0 ≤ sharpC * roughRate f x := mul_nonneg sharpC_nonneg
    (Real.rpow_nonneg (mul_nonneg (h.nonneg x) (abs_nonneg _)) _)
  have hlim : ∫ x, sharpC * roughRate f x ∂unitVol = roughLimit f := by
    rw [integral_const_mul, roughLimit, intervalIntegral.integral_of_le zero_le_one]; rfl
  have hL : 0 ≤ roughLimit f := hlim ▸ integral_nonneg hr
  obtain ⟨η, hη, hη'⟩ := hA (ε*M^(1/3:ℝ)/(4*M)) (by positivity)
  set A := roughLimit f + ε/2
  have hA0 : 0 < A := by positivity
  let K := 2*M + A/η
  have hK : 0 < K := by positivity
  have hKA : A ≤ η*K := by
    have : η*K = η*(2*M) + A := by simp only [K]; field_simp
    rw [this]; linarith [(by positivity : 0 ≤ η*(2*M))]
  have h1 : ∫ x, min (sharpC * roughRate f x) K ∂unitVol ≤ roughLimit f := by
    rw [← hlim]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => le_min (hr x) hK.le)
      (hi.const_mul _) (ae_of_all _ fun x => min_le_left _ _)
  obtain ⟨q, h2, hq⟩ := (((slope_cut_limit h hs hK.le).eventually_lt_const
    (h1.trans_lt (lt_add_of_pos_right _ (half_pos hε)))).and (eventually_gt_atTop 0)).exists
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h3 := slope_average h hd hq hq (by positivity : 0 ≤ q*K)
  have h4 := (blocks_ratio q).mul h3
  rw [one_div_mul_eq_div] at h4
  filter_upwards [h3.eventually_lt_const ((div_lt_iff₀ hq').mp h2), h4.eventually_lt_const h2,
    eventually_gt_atTop 0] with n h5 h6 hn
  have hN := blocks_pos hq hn
  have hN' : (0:ℝ) < blocks q n := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  obtain ⟨S, hS, s1, s2, s3⟩ := mix_fits h hn (Nat.mul_pos hq hq) hN (κ := q*K) (by
    have : K ≤ q*K := le_mul_of_one_le_left hK.le hq1
    have : 2*M ≤ K := le_add_of_nonneg_right (by positivity)
    linarith)
  have h7 := bad_card f n (blocks q n) (q*q) (by positivity : 0 ≤ q*K)
  set R := ∑ J ∈ Finset.range (blocks q n), min (blockRisk f n (blocks q n) (q*q) J) (q*K)
  -- the bad blocks are short
  have h8 : len S ≤ η := by
    refine s1.trans ?_
    rw [div_lt_iff₀ hN'] at h5
    rw [div_le_iff₀ hN']
    have h9 : ((bad f n (blocks q n) (q*q) (q*K)).card:ℝ) * (q*K) ≤
        (η * blocks q n) * (q*K) := by
      refine h7.trans (h5.le.trans ?_)
      calc _ ≤ (η*K)*q*blocks q n := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h9 (by positivity)
  have h9 := full_card hM hn s2 (hη' S hS h8)
  refine s3.mono ?_
  have h10 : R ≤ (n:ℝ)^(1/3:ℝ) * A := by
    have e : (blocks q n:ℝ)/(n:ℝ)^(1/3:ℝ) * (R/blocks q n) = R/(n:ℝ)^(1/3:ℝ) := by field_simp
    rw [e, div_lt_iff₀ ht, mul_comm] at h6
    exact h6.le
  have hM3 : 0 < M^(1/3:ℝ) := by positivity
  have h11 : 2*M*S.card ≤ (n:ℝ)^(1/3:ℝ) * (ε/2) := by
    have e : ε*M^(1/3:ℝ)/(4*M) * (n:ℝ)^(1/3:ℝ) = (ε/(4*M)*(n:ℝ)^(1/3:ℝ)) * M^(1/3:ℝ) := by ring
    rw [e] at h9
    have h12 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right h9 hM3)
      (by positivity : 0 ≤ 2*M)
    refine h12.trans_eq ?_
    field_simp; ring
  refine (add_le_add h10 h11).trans_eq ?_
  simp only [A]; ring

/-- **The upper bound for the best bins.** -/
theorem roughUpper : RoughUpper := by
  intro f M h hA hd hs hi ε hε
  filter_upwards [rough_fits h hA hd hs hi hε, eventually_gt_atTop 0] with n h2 hn
  obtain ⟨C, c1, c2, c3⟩ := h2
  refine scaled_le hn (le_trans ?_ c3)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  refine integral_mono_of_nonneg (ae_of_all _ fun X => oracleLoss_nonneg f X) c2 ?_
  filter_upwards [c1] with X hC
  have hP : FreePartition (C X) := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
  exact (oracleLoss_le f X hP).trans_eq (h.histLoss_eq hP X)

end OracleCount.RoughRisk
