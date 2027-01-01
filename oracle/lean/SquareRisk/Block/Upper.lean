module

public import SquareRisk.Block.Gather

/-! # The upper bound for densities without a bound

Blocks that meet the flat set, and bad blocks, are cut by Lemma 2. All others take the best mesh
partition, with a risk of at most qK. `square_fits` chooses the constants. `squareUpper` is the upper
bound for the best bins. -/

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Block
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk

variable {f : ℝ → ℝ} {κ θ η ρ G : ℝ} {n N m k : ℕ}

/-- The choice of the blocks. G bounds the mean of the block risks away from the flat set. -/
theorem LDens.choose_fits (h : LDens f) (hn : 0 < n) (hm : 0 < m) (hN : 0 < N) (hθ : 0 < θ)
    (hκ : 0 < κ) (hw : 1/(N:ℝ) ≤ 1/((k:ℝ)+1))
    (hA : ∀ S, Family S → len S ≤ η → rough (sq f) S ≤ ρ)
    (hG : posMean f n N m κ + κ * unitVol.real (rest f θ k) ≤ G)
    (hη : volume.real (cthickening (1/N) (flat f θ k) \ flat f θ k) + G/κ ≤ η) :
    Fits (iidLaw (densLaw f) n) f 0 1 (N*G + 12*(n:ℝ)^(1/3:ℝ)*(θ+ρ) + 3*N) := by
  classical
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  let Z := (Finset.range N).filter fun J => (block N J ∩ flat f θ k).Nonempty
  let B := (Finset.range N \ Z).filter fun J => κ < blockRisk f n N m J
  have hB : B ⊆ Finset.range N \ Z := Finset.filter_subset _ _
  have hU : Z ∪ B ⊆ Finset.range N :=
    Finset.union_subset (Finset.filter_subset _ _) (hB.trans Finset.sdiff_subset)
  have h1 := (h.outside_le (n := n) (m := m) (θ := θ) (k := k) hN hκ.le (Z := Z)
    fun J hJ hJZ => by
      by_contra h2
      obtain ⟨x, hx⟩ := not_disjoint_iff.mp h2
      exact hJZ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hJ, x, hx⟩)).trans hG
  have h0 (J : ℕ) : 0 ≤ min (blockRisk f n N m J) κ := le_min (blockRisk_nonneg _ _ _ _ _) hκ.le
  have h2 : (B.card:ℝ)/N ≤ G/κ := by
    have h3 : (B.card:ℝ) * κ ≤ ∑ J ∈ Finset.range N \ Z, min (blockRisk f n N m J) κ := by
      rw [← nsmul_eq_mul]
      exact (Finset.card_nsmul_le_sum _ _ κ fun J hJ =>
        le_min (Finset.mem_filter.mp hJ).2.le le_rfl).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hB fun J _ _ => h0 J)
    rw [le_div_iff₀ hκ, div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right h3 hN'.le).trans h1
  obtain ⟨S, hS, s1, s2⟩ := h.mix_fits hn hm hN hU
  have h4 := h.gather hS hθ hw (fun J hJ => (Finset.mem_filter.mp hJ).2) s1 hA (by linarith)
  have h5 : ∑ J ∈ Finset.range N \ (Z ∪ B), blockRisk f n N m J ≤ N*G := by
    rw [div_le_iff₀ hN', mul_comm G] at h1
    refine le_trans ?_ h1
    refine (Finset.sum_le_sum fun J hJ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset_sdiff le_rfl Finset.subset_union_left) fun J _ _ => h0 J)
    obtain ⟨a, b⟩ := Finset.mem_sdiff.mp hJ
    rw [Finset.mem_union, not_or] at b
    exact le_min le_rfl (not_lt.mp fun h6 =>
      b.2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨a, b.1⟩, h6⟩))
  refine s2.mono ?_
  gcongr

/-- **Partitions of [0,1] with the risk of the limit.** -/
theorem LDens.square_fits (h : LDens f) (hA : NoGather (sq f))
    (hd : ∀ᵐ x ∂unitVol, 0 < f x → SlopeAt f x (RoughRisk.slope f x))
    (hs : AEStronglyMeasurable (RoughRisk.slope f) unitVol)
    (hi : Integrable (roughRate f) unitVol) (hz : ∀ᵐ x ∂unitVol, f x = 0 → SlopeAt (sq f) x 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Fits (iidLaw (densLaw f) n) f 0 1
      ((n:ℝ)^(1/3:ℝ)*(roughLimit f + ε)) := by
  have hr (x : ℝ) : 0 ≤ sharpC * roughRate f x := mul_nonneg sharpC_nonneg
    (Real.rpow_nonneg (mul_nonneg (h.nonneg x) (abs_nonneg _)) _)
  have hlim : ∫ x, sharpC * roughRate f x ∂unitVol = roughLimit f := by
    rw [integral_const_mul, roughLimit, intervalIntegral.integral_of_le zero_le_one]; rfl
  have hL : 0 ≤ roughLimit f := hlim ▸ integral_nonneg hr
  set L := roughLimit f
  obtain ⟨η, hη, hη'⟩ := hA (ε/96) (by positivity)
  let μ := min (ε/8) 1
  have hμ : 0 < μ := by positivity
  have hμ1 : μ ≤ ε/8 := min_le_left _ _
  have hμ2 : μ ≤ 1 := min_le_right _ _
  let K := 4*(L+1)/η
  have hK : 0 < K := by positivity
  have hKη : (L+μ)/K ≤ η/4 := by
    rw [div_le_iff₀ hK]
    have : η/4*K = L+1 := by simp only [K]; field_simp
    linarith
  have h1 : ∫ x, min (sharpC * roughRate f x) K ∂unitVol ≤ L := by
    rw [← hlim]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => le_min (hr x) hK.le)
      (hi.const_mul _) (ae_of_all _ fun x => min_le_left _ _)
  obtain ⟨q, h2, hq48, hq⟩ := (((h.cut_limit hs hK.le).eventually_lt_const
    (h1.trans_lt (lt_add_of_pos_right _ hμ))).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (48/ε)).and (eventually_gt_atTop 0))).exists
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hqε : 6/(q:ℝ) ≤ ε/8 := by
    rw [div_le_iff₀ hε] at hq48
    rw [div_le_iff₀ hq']; linarith
  obtain ⟨k, hk⟩ := h.flat_zeros hz (θ := ε/96) (by positivity)
    (by positivity : 0 < min (η/4) (ε/(16*K)))
  set D := unitVol.real (rest f (ε/96) k)
  have hD1 : D ≤ η/4 := hk.trans (min_le_left _ _)
  have hD2 : K*D ≤ ε/16 := by
    calc _ ≤ K * (ε/(16*K)) := by gcongr; exact hk.trans (min_le_right _ _)
      _ = _ := by field_simp
  have h3 := h.pos_average hd hq hq (by positivity : 0 ≤ q*K)
  have h4 := (blocks_ratio q).mul h3
  have h5 := (div_le_div_of_nonneg_right (h.pos_le hs (by positivity : 0 ≤ q*K) q q)
    hq'.le).trans_lt h2
  rw [one_div_mul_eq_div] at h4
  have h6 : 1/(q:ℝ) < 2/q := by gcongr; norm_num
  filter_upwards [h3.eventually_lt_const ((div_lt_iff₀ hq').mp h5), h4.eventually_lt_const h5,
    (blocks_ratio q).eventually_lt_const h6, eventually_gt_atTop 0,
    (inv_blocks_tendsto hq).eventually (near_small (h.flat_compact (ε/96) k)
      (by positivity : 0 < η/4)),
    (inv_blocks_tendsto hq).eventually_lt_const (by positivity : 0 < 1/((k:ℝ)+1))]
    with n a1 a2 a3 hn a4 a5
  have hN := blocks_pos hq hn
  have hN' : (0:ℝ) < blocks q n := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  have hD0 : 0 ≤ D := measureReal_nonneg
  refine (h.choose_fits (θ := ε/96) hn (Nat.mul_pos hq hq) hN (by positivity)
    (by positivity : 0 < q*K)
    a5.le hη' le_rfl ?_).mono ?_
  · have h7 : (posMean f n (blocks q n) (q*q) (q*K) + q*K*D)/(q*K) ≤ η/4 + η/4 := by
      rw [add_div, mul_div_cancel_left₀ _ (by positivity : q*K ≠ 0)]
      refine add_le_add (le_trans ?_ hKη) hD1
      rw [div_le_div_iff₀ (by positivity) hK]
      nlinarith
    linarith
  · set t := (n:ℝ)^(1/3:ℝ)
    set P := posMean f n (blocks q n) (q*q) (q*K)
    have b1 : blocks q n * P ≤ t*(L+μ) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ ht] at a2; linarith
    have b2 : (blocks q n:ℝ) ≤ 2/q*t := ((div_lt_iff₀ ht).mp a3).le
    have b3 : blocks q n * (q*K*D) ≤ t*(ε/8) := by
      calc _ ≤ 2/q*t * (q*K*D) := by gcongr
        _ = t*(2*(K*D)) := by field_simp
        _ ≤ _ := by gcongr; linarith
    have b4 : 3*(blocks q n:ℝ) ≤ t*(ε/8) := by
      calc _ ≤ 3*(2/q*t) := by gcongr
        _ = t*(6/q) := by ring
        _ ≤ _ := by gcongr
    have b5 := mul_le_mul_of_nonneg_left hμ1 ht.le
    have b6 : 0 < t*ε := by positivity
    nlinarith

end Block

open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk

/-- **The upper bound for the best bins.** -/
theorem squareUpper : SquareUpper := by
  intro f hf hA hS hz ε hε
  have h := hf.cut
  -- the hypotheses for the density set to 0 outside of (0,1]
  have e1 : RoughRisk.slope (Block.cut f) =ᵐ[unitVol] RoughRisk.slope f :=
    ae_Ioo.mono fun x hx => Block.cut_slope hx
  have e2 : roughRate (Block.cut f) =ᵐ[unitVol] roughRate f := by
    filter_upwards [e1, Block.cut_ae (f := f)] with x h1 h2
    simp only [roughRate, h1, h2]
  have e3 : roughLimit (Block.cut f) = roughLimit f := by
    simp only [roughLimit, intervalIntegral.integral_of_le zero_le_one]
    exact congrArg _ (integral_congr_ae e2)
  have e4 : sq (Block.cut f) = Block.cut (sq f) := by
    funext x
    by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [sq, Block.cut, hx]
  have hA' : NoGather (sq (Block.cut f)) := fun δ hδ => by
    obtain ⟨η, h1, h2⟩ := hA δ hδ
    refine ⟨η, h1, fun S hS hl => le_of_eq_of_le ?_ (h2 S hS hl)⟩
    refine Finset.sum_congr rfl fun I hI => ?_
    obtain ⟨a, b, c⟩ := hS.sub I hI
    rw [e4, Block.cut_bias a b.le c]
  have hd' : ∀ᵐ x ∂unitVol, 0 < Block.cut f x →
      SlopeAt (Block.cut f) x (RoughRisk.slope (Block.cut f) x) := by
    filter_upwards [ae_Ioo, hS.at_pos] with x hx h1 h2
    rw [Block.cut_slope hx, Block.cut_slopeAt hx]
    exact h1 (by rwa [Block.cut_eq ⟨hx.1, hx.2.le⟩] at h2)
  have hz' : ∀ᵐ x ∂unitVol, Block.cut f x = 0 → SlopeAt (sq (Block.cut f)) x 0 := by
    filter_upwards [ae_Ioo, hz] with x hx h1 h2
    rw [e4, Block.cut_slopeAt hx]
    exact h1 (by rwa [Block.cut_eq ⟨hx.1, hx.2.le⟩] at h2)
  filter_upwards [h.square_fits hA' hd' (hS.meas.congr e1.symm) (hS.int.congr e2.symm) hz' hε,
    eventually_gt_atTop 0] with n h2 hn
  obtain ⟨C, c1, c2, c3⟩ := h2
  rw [e3] at c3
  refine scaled_le hn (le_trans ?_ c3)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  rw [← Block.cut_law f]
  refine integral_mono_of_nonneg (ae_of_all _ fun X => oracleLoss_nonneg f X) c2 ?_
  filter_upwards [c1] with X hC
  have hP : FreePartition (C X) := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
  rw [← Block.cut_oracle X]
  exact (oracleLoss_le _ X hP).trans_eq (h.histLoss_eq hP X)

end OracleCount.SquareRisk
