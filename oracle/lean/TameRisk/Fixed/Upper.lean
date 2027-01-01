module

public import TameRisk.Fixed.Average

/-! # A good partition fixed before the data

As in `SquareRisk.Block.Upper`: blocks that meet the flat set, and blocks with a cost above qK, are cut by
`cut_block`. All others take equal bins. -/

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk.Fixed
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk SquareRisk SquareRisk.Block

variable {f : ℝ → ℝ} {κ θ η ρ G : ℝ} {n N M k : ℕ}

/-- The limit c₀ ∫ (f |slope|)^(2/3). -/
def fixedLimit (f : ℝ → ℝ) : ℝ := fixedC * ∫ x in (0:ℝ)..1, roughRate f x

variable (h : LDens f)
include h

/-- The choice of the blocks. G bounds the mean of the block risks away from the flat set. -/
theorem choose_costs (hn : 0 < n) (hN : 0 < N) (hθ : 0 < θ)
    (hκ : 0 < κ) (hw : 1/(N:ℝ) ≤ 1/((k:ℝ)+1))
    (hA : ∀ S, Family S → len S ≤ η → rough (sq f) S ≤ ρ)
    (hG : eqMean f n N M κ + κ * unitVol.real (rest f θ k) ≤ G)
    (hη : volume.real (cthickening (1/N) (flat f θ k) \ flat f θ k) + G/κ ≤ η) :
    Costs f n 0 1 (N*G + 12*(n:ℝ)^(1/3:ℝ)*(θ+ρ) + 3*N) := by
  classical
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  let Z := (Finset.range N).filter fun J => (block N J ∩ flat f θ k).Nonempty
  let B := (Finset.range N \ Z).filter fun J => κ < eqRisk f n N M J
  have hB : B ⊆ Finset.range N \ Z := Finset.filter_subset _ _
  have hU : Z ∪ B ⊆ Finset.range N :=
    Finset.union_subset (Finset.filter_subset _ _) (hB.trans Finset.sdiff_subset)
  have h1 := (outside_le h (n := n) (M := M) (θ := θ) (k := k) hN hκ.le (Z := Z)
    fun J hJ hJZ => by
      by_contra h2
      obtain ⟨x, hx⟩ := not_disjoint_iff.mp h2
      exact hJZ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hJ, x, hx⟩)).trans hG
  have h0 (J : ℕ) : 0 ≤ min (eqRisk f n N M J) κ := le_min (eqRisk_nonneg h _ _ _ _) hκ.le
  have h2 : (B.card:ℝ)/N ≤ G/κ := by
    have h3 : (B.card:ℝ) * κ ≤ ∑ J ∈ Finset.range N \ Z, min (eqRisk f n N M J) κ := by
      rw [← nsmul_eq_mul]
      exact (Finset.card_nsmul_le_sum _ _ κ fun J hJ =>
        le_min (Finset.mem_filter.mp hJ).2.le le_rfl).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hB fun J _ _ => h0 J)
    rw [le_div_iff₀ hκ, div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right h3 hN'.le).trans h1
  obtain ⟨S, hS, s1, s2⟩ := mix_costs h hn hN hU
  have h4 := h.gather hS hθ hw (fun J hJ => (Finset.mem_filter.mp hJ).2) s1 hA (by linarith)
  have h5 : ∑ J ∈ Finset.range N \ (Z ∪ B), eqRisk f n N M J ≤ N*G := by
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
theorem square_costs (hA : NoGather (sq f))
    (hd : ∀ᵐ x ∂unitVol, 0 < f x → SlopeAt f x (RoughRisk.slope f x))
    (hs : AEStronglyMeasurable (RoughRisk.slope f) unitVol)
    (hi : Integrable (roughRate f) unitVol) (hz : ∀ᵐ x ∂unitVol, f x = 0 → SlopeAt (sq f) x 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Costs f n 0 1
      ((n:ℝ)^(1/3:ℝ)*(fixedLimit f + ε)) := by
  have hr (x : ℝ) : 0 ≤ fixedC * roughRate f x := mul_nonneg fixedC_nonneg
    (Real.rpow_nonneg (mul_nonneg (h.nonneg x) (abs_nonneg _)) _)
  have hlim : ∫ x, fixedC * roughRate f x ∂unitVol = fixedLimit f := by
    rw [integral_const_mul, fixedLimit, intervalIntegral.integral_of_le zero_le_one]; rfl
  have hL : 0 ≤ fixedLimit f := hlim ▸ integral_nonneg hr
  set L := fixedLimit f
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
  have h1 : ∫ x, {x | 0 < f x}.indicator (fun x => min (fixedC * roughRate f x) K) x ∂unitVol ≤
      L := by
    rw [← hlim]
    exact integral_mono_of_nonneg (ae_of_all _ fun x =>
        indicator_apply_nonneg fun _ => le_min (hr x) hK.le)
      (hi.const_mul _) (ae_of_all _ fun x =>
        (indicator_le_self' (fun _ _ => le_min (hr x) hK.le) x).trans (min_le_left _ _))
  obtain ⟨q, h2, hq48, hq⟩ := (((cut_limit h hs hK.le).eventually_lt_const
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
  have h3 := pos_average h hd hq (q^2) (by positivity : 0 ≤ q*K)
  have h4 := (blocks_ratio q).mul h3
  have h5 := h2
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
  refine (choose_costs h (M := q^2) (θ := ε/96) hn hN (by positivity)
    (by positivity : 0 < q*K)
    a5.le hη' le_rfl ?_).mono ?_
  · have h7 : (eqMean f n (blocks q n) (q^2) (q*K) + q*K*D)/(q*K) ≤ η/4 + η/4 := by
      rw [add_div, mul_div_cancel_left₀ _ (by positivity : q*K ≠ 0)]
      refine add_le_add (le_trans ?_ hKη) hD1
      rw [div_le_div_iff₀ (by positivity) hK]
      nlinarith
    linarith
  · set t := (n:ℝ)^(1/3:ℝ)
    set P := eqMean f n (blocks q n) (q^2) (q*K)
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

end OracleCount.TameRisk.Fixed
