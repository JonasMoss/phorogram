module

public import Budget.OrderLower
import Mathlib.Tactic

/-! # The lower bound for all partitions at once

Pinned block sums with the price `blockPrice` for each block are at most the priced value of each
partition (`cut_place`) and at least the least priced value (`paste_place`). They concentrate, and
their mean is bounded below by `place_lower`. The result is `place_sure`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk AlmostSure Threshold

variable {f τ : ℝ → ℝ} {A : ℝ} {n : ℕ}

/-- The price of a pinned block. -/
def blockPrice (τ : ℝ → ℝ) (n J : ℕ) : ℝ := lowPrice τ (ends n J) (ends n (J+1))

/-- The pinned block sum with these prices. -/
def placeSum (f τ : ℝ → ℝ) (n : ℕ) (w : Batch) : ℝ :=
  ∑ J ∈ Finset.range (blockNum n), pinBlock f (blockPrice τ n J) n J w

theorem ends_lt (hn : 0 < n) (J : ℕ) : ends n J < ends n (J+1) := by
  have hK : (0:ℝ) < blockNum n := by exact_mod_cast blockNum_pos hn
  unfold ends; push_cast; gcongr; linarith

theorem ends_succ (n J : ℕ) : ends n (J+1) = ends n J + 1/(blockNum n:ℝ) := by
  unfold ends; push_cast; rw [add_div]

theorem pinVal_mono (f : ℝ → ℝ) (n : ℕ) {s t a b : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hab : a < b)
    (w : Batch) : pinVal f n s a b w ≤ pinVal f n t a b w := by
  have : Nonempty {P : Bins // PartOn a b P} := ⟨⟨_, .single hab⟩⟩
  refine le_ciInf fun P => (pinVal_le f n hs w P.2).trans (Finset.sum_le_sum fun e _ => ?_)
  linarith

theorem placeSum_nonneg (hP : PriceFn τ A) (f : ℝ → ℝ) (hn : 0 < n) (w : Batch) :
    0 ≤ placeSum f τ n w :=
  Finset.sum_nonneg fun J _ => pinVal_nonneg _ n (lowPrice_nonneg hP _ _) (ends_lt hn J) w

theorem placeSum_measurable (hP : PriceFn τ A) (h : H1Density f) (hn : 0 < n) :
    Measurable fun X : Fin n → ℝ => placeSum f τ n (draw n X) := by
  refine Finset.measurable_sum _ fun J _ => ?_
  exact ((pinVal_measurable h.dens.cont hn (lowPrice_nonneg hP _ _) (ends_lt hn J)).mono
    (AlmostSure.region_le _ _) le_rfl).comp (measurable_draw n)

/-- Concentration. -/
theorem placeSum_concentrate (hP : PriceFn τ A) (h : H1Density f) : ∃ c : ℕ → ℝ, ∀ ε : ℝ,
    0 < ε → Sure f fun n X => |placeSum f τ n (draw n X) - c n| ≤ ε * (n:ℝ)^(1/3:ℝ) := by
  have hA : 0 ≤ A := (hP.nonneg 0).trans (hP.le 0)
  refine concentrate h (C := 4+A) (Y := fun n J => pinBlock f (blockPrice τ n J) n J) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn J _
    exact pinVal_measurable h.dens.cont hn (lowPrice_nonneg hP _ _) (ends_lt hn J)
  · refine (pinBlock_sure h hA).mono ?_
    filter_upwards [eventually_gt_atTop 0] with n hn X h1 J hJ
    have h2 := pinVal_nonneg (ext f) n (lowPrice_nonneg hP (ends n J) (ends n (J+1)))
      (ends_lt hn J) (draw n X)
    refine le_trans ?_ (h1 J hJ)
    rw [pinBlock, abs_of_nonneg (by exact h2)]
    exact (pinVal_mono _ n (lowPrice_nonneg hP _ _) (lowPrice_max hP _ _) (ends_lt hn J) _).trans
      (le_abs_self _)

/-- Partitions of the blocks together: the sum is at least the least priced value. -/
theorem paste_place (hP : PriceFn τ A) (h : H1Density f) (hn : 0 < n) (X : Fin n → ℝ) {m : ℝ}
    (hm : ∀ B : Bins, FreePartition B → m ≤ n * histLoss f X B +
      ∑ e ∈ B, lowPrice τ (e.1 - 1/(blockNum n:ℝ)) (e.1 + 1/(blockNum n:ℝ))) :
    m ≤ placeSum f τ n (draw n X) := by
  have hK : (0:ℝ) < blockNum n := by exact_mod_cast blockNum_pos hn
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hex (J : ℕ) : ∃ P, PartOn (ends n J) (ends n (J+1)) P ∧
      ∑ e ∈ P, (binCost (ext f) n (draw n X) e + blockPrice τ n J) <
        pinBlock f (blockPrice τ n J) n J (draw n X) + ε / blockNum n := by
    have : Nonempty {P : Bins // PartOn (ends n J) (ends n (J+1)) P} :=
      ⟨⟨_, .single (ends_lt hn J)⟩⟩
    obtain ⟨P, h1⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right
      (pinBlock f (blockPrice τ n J) n J (draw n X)) (div_pos hε hK))
    exact ⟨P.1, P.2, h1⟩
  choose P h1 h2 using hex
  let σ (x : ℝ) : ℝ := lowPrice τ (x - 1/(blockNum n:ℝ)) (x + 1/(blockNum n:ℝ))
  obtain ⟨B, h3, h4⟩ := paste_parts (ends_mono n) (k := blockNum n) (fun J _ => h1 J)
    fun e => binCost (ext f) n (draw n X) e + σ e.1
  have e0 : ends n 0 = 0 := by simp [ends]
  have e1 : ends n (blockNum n) = 1 := div_self hK.ne'
  rw [e0, e1] at h3
  have hB := PartOn.free.mp h3
  rw [Finset.sum_add_distrib, AlmostSure.cost_eq h.dens.cont hn X hB, histLoss_ext] at h4
  have h5 (J : ℕ) : ∑ e ∈ P J, (binCost (ext f) n (draw n X) e + σ e.1) ≤
      pinBlock f (blockPrice τ n J) n J (draw n X) + ε / blockNum n := by
    refine (Finset.sum_le_sum fun e he => ?_).trans (h2 J).le
    obtain ⟨p1, p2, p3⟩ := (h1 J).proper e he
    have h6 : σ e.1 ≤ blockPrice τ n J := by
      rw [ends_succ] at p3
      refine lowPrice_anti hP (ends_lt hn J).le (by linarith) ?_
      rw [ends_succ]; linarith
    linarith
  refine (hm B hB).trans (h4.trans_le ((Finset.sum_le_sum fun J _ => h5 J).trans_eq ?_))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ hK.ne', placeSum]

/-- Cutting for fixed n. -/
theorem cut_place_sum (hP : PriceFn τ A) (h : H1Density f) (hn : 0 < n) {X : Fin n → ℝ}
    {v q : ℝ} (hz : IsBlocks (blockNum n) (ends n) (4*v)) (hv : 0 < v)
    (hR : RegAt (ext f) n v q (draw n X)) {B : Bins} (hB : FreePartition B) :
    placeSum f τ n (draw n X) ≤ n * histLoss f X B + ∑ e ∈ B, τ e.1 +
      (4*blockNum n*q + 3*blockNum n*A +
        4*n*v^2 * ∫ x in Ioc 0 1 ∩ allEdges (blockNum n) (ends n) (2*v), slopeOf f x ^ 2) := by
  have hD := h.dens
  set z := ends n
  set K := blockNum n
  set g := slopeOf f
  have hm : Monotone z := ends_mono n
  set E := allEdges K z (2*v) with hEdef
  have hE : MeasurableSet E := allEdges_measurable K z (2*v)
  have hv4 : 0 < 4*v := by linarith
  have hin {J : ℕ} (hJ : J ≤ K) : Icc (z J - 2*v) (z J + 2*v) ⊆ E :=
    subset_biUnion_of_mem (u := fun J => Icc (z J - 2*v) (z J + 2*v))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hJ)))
  have h1 : ∀ J ∈ Finset.range K, pinBlock f (blockPrice τ n J) n J (draw n X) ≤
      n * (∫ x in z J..z (J+1), (histogram X B x - ext f x)^2) +
        4*n*v^2 * (∫ x in z J..z (J+1), E.indicator (fun x => g x ^ 2) x) +
        blockPrice τ n J * (B.filter fun e => z J ≤ e.1 ∧ e.1 < z (J+1)).card +
          (4*q + 3*A) := by
    intro J hJ
    have hJ := Finset.mem_range.mp hJ
    obtain ⟨P, p1, p2, p3⟩ := pin_cut_block hD hn hv hR hB (hz.mem hv4 hJ.le).1 (hz.mem hv4 hJ).2
      (hz.gap J hJ) hE ((Icc_subset_Icc_left (by linarith)).trans (hin hJ.le))
      ((Icc_subset_Icc_right (by linarith)).trans (hin hJ))
    have ht : 0 ≤ blockPrice τ n J := lowPrice_nonneg hP _ _
    have hA : blockPrice τ n J ≤ A := lowPrice_max hP _ _
    refine (pinVal_le (ext f) n ht _ p1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have p4 : (P.card : ℝ) ≤ (B.filter fun e => z J ≤ e.1 ∧ e.1 < z (J+1)).card + 3 := by
      exact_mod_cast p2
    linarith [mul_le_mul_of_nonneg_right p4 ht]
  refine (Finset.sum_le_sum h1).trans ?_
  have hsub {J : ℕ} (hJ : J < K) : z J ≤ z (J+1) := hm J.le_succ
  have s1 : ∑ J ∈ Finset.range K, ∫ x in z J..z (J+1), (histogram X B x - ext f x)^2 =
      histLoss f X B := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun J hJ => loss_int hD.cont hB X
      (hz.mem hv4 (Nat.le_of_lt hJ)).1 (hsub hJ) (hz.mem hv4 hJ).2, hz.zero, hz.one,
      ← histLoss_ext, histLoss]
  have s2 : ∑ J ∈ Finset.range K, ∫ x in z J..z (J+1), E.indicator (fun x => g x ^ 2) x =
      ∫ x in Ioc 0 1 ∩ E, g x ^ 2 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun J _ => by
      rw [intervalIntegrable_iff]
      exact ((intervalIntegrable_iff.mp (hD.sq _ _)).indicator hE), hz.zero, hz.one,
      intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hE]
  have s3 := weighted_starts hm (K := K) (p := blockPrice τ n) B hP.nonneg
    fun J _ x hx1 hx2 => lowPrice_le hP ⟨hx1, hx2.le⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, s1, s2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-- On the regular event the sum is at most the priced value of each partition plus o(n^{1/3}). -/
theorem cut_place (hP : PriceFn τ A) (h : H1Density f) : ∃ r : ℕ → ℝ,
    Tendsto (fun n : ℕ => r n / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, RegSample f n (draw n X) → ∀ B : Bins, FreePartition B →
      placeSum f τ n (draw n X) ≤ n * histLoss f X B + ∑ e ∈ B, τ e.1 + r n := by
  have hD := h.dens
  let I (n : ℕ) := ∫ x in Ioc 0 1 ∩ allEdges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ)),
    slopeOf f x ^ 2
  refine ⟨fun n => 4 * blockNum n * (n:ℝ)^(1/75:ℝ) + 3 * blockNum n * A +
    4 * (n:ℝ)^(1/3:ℝ) * I n, ?_, ?_⟩
  · have h1 := (((blockNum_mul_tendsto (a := 1/75-1/3) (by norm_num)).const_mul 4).add
      ((blockNum_mul_tendsto (a := -(1/3)) (by norm_num)).const_mul (3*A))).add
      ((allEdges_tendsto hD).const_mul 4)
    simp only [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
    change 4 * (blockNum n * (n:ℝ)^(1/75-1/3:ℝ)) + 3 * A * (blockNum n * (n:ℝ)^(-(1/3):ℝ)) +
      4 * I n = _
    generalize I n = i
    rw [Real.rpow_sub hn', Real.rpow_neg hn'.le]
    field_simp
  filter_upwards [ends_eventually, eventually_gt_atTop 0] with n hz hn X hR B hB
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv : 0 < (n:ℝ)^(-(1/3):ℝ) := by positivity
  have h1 := cut_place_sum hP h hn hz hv (RegAt.ext hv.le hR) hB
  rwa [mul_assoc 4 (n:ℝ), mul_sq_third hn] at h1

theorem inv_blockNum_tendsto : Tendsto (fun n : ℕ => 1/(blockNum n:ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (blockNum n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop))
  exact tendsto_const_nhds.div_atTop h1

/-- **The lower bound for all partitions at once**, when the price depends on the place. -/
theorem place_sure (hP : PriceFn τ A) (h : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    Sure f fun n X => ∀ B, FreePartition B →
      ((∫ x, priceD (ext f) (slopeOf f) (τ x) x ∂unitVol) - ε) * (n:ℝ)^(1/3:ℝ) ≤
        n * histLoss f X B + ∑ e ∈ B, τ e.1 := by
  have hA : 0 ≤ A := (hP.nonneg 0).trans (hP.le 0)
  have := h.prob
  set ι := ∫ x, priceD (ext f) (slopeOf f) (τ x) x ∂unitVol
  obtain ⟨c, hc⟩ := placeSum_concentrate hP h
  obtain ⟨r, hr, hcut⟩ := cut_place hP h
  obtain ⟨D₀, hD0, hD⟩ := one_bin_bdd h
  set D := D₀ + A + 1
  have hD1 : 0 ≤ D := by positivity
  set e := ε/5 with he
  have he0 : 0 < e := by positivity
  let V (n : ℕ) (X : Fin n → ℝ) : ℝ := min (placeSum f τ n (draw n X)) (D*n)
  have hVm (n : ℕ) (hn : 0 < n) : Measurable (V n) :=
    (placeSum_measurable hP h hn).min measurable_const
  have hV0 (n : ℕ) (X : Fin n → ℝ) : 0 ≤ V n X := by
    refine le_min ?_ (by positivity)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : blockNum 0 = 0 := by
        rw [blockNum, Nat.cast_zero, Real.zero_rpow (by norm_num), Nat.floor_zero]
      rw [placeSum, this, Finset.range_zero, Finset.sum_empty]
    · exact placeSum_nonneg hP f hn _
  -- the truncation is not active on the regular event
  have hsum : Sure f fun n X => |placeSum f τ n (draw n X) - c n| ≤ e * (n:ℝ)^(1/3:ℝ) ∧
      |V n X - c n| ≤ e * (n:ℝ)^(1/3:ℝ) ∧ RegSample f n (draw n X) := by
    refine ((hc e he0).and (AlmostSure.reg_sample h)).mono ?_
    filter_upwards [hcut, hr.eventually_le_const one_pos, eventually_gt_atTop 0]
      with n h1 h2 hn X ⟨h3, h4⟩
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
    have hTn : (n:ℝ)^(1/3:ℝ) ≤ n := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show (1/3:ℝ) ≤ 1 by norm_num)
    rw [div_le_iff₀ hT, one_mul] at h2
    have h5 := h1 X h4 _ one_bin_free
    rw [Finset.sum_singleton] at h5
    have h6 := mul_le_mul_of_nonneg_left (hD n hn X) (zero_le_one.trans hn1)
    have h7 := mul_le_mul_of_nonneg_left hn1 hA
    have h8 : placeSum f τ n (draw n X) ≤ D*n := by
      have := hP.le ((0:ℝ),(1:ℝ)).1
      simp only [D, add_mul, one_mul]
      linarith
    refine ⟨h3, ?_, h4⟩
    rwa [show V n X = placeSum f τ n (draw n X) from min_eq_left h8]
  -- the mean
  have hmean := mean_of_sure h hD1 hVm hV0 (fun n _ X => min_le_right _ _) he0
    (hsum.mono (Eventually.of_forall fun n X h1 => h1.2.1))
  have hlow := place_lower (V := V) hP h.dens (κ := fun n => 1/(blockNum n:ℝ))
    (fun n => by positivity) inv_blockNum_tendsto (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [h.law_ext]
      refine ⟨Integrable.of_bound (hVm n hn).aestronglyMeasurable (D*n) (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (hV0 n X)]; exact min_le_right _ _), fun X m hm => ?_⟩
      simp only [histLoss_ext] at hm
      refine le_min (paste_place hP h hn X hm) ?_
      have h5 := hm _ one_bin_free
      rw [Finset.sum_singleton] at h5
      have h6 := mul_le_mul_of_nonneg_left (hD n hn X) (zero_le_one.trans hn1)
      have h7 := mul_le_mul_of_nonneg_left hn1 hA
      have h8 := lowPrice_max hP ((0:ℝ) - 1/(blockNum n:ℝ)) (0 + 1/(blockNum n:ℝ))
      simp only [D, add_mul, one_mul]
      linarith) he0
  rw [h.law_ext, unit_integral] at hlow
  refine hsum.mono ?_
  filter_upwards [hmean, hlow, hcut, hr.eventually_le_const he0, eventually_gt_atTop 0]
    with n h1 h2 h3 h4 hn X ⟨h5, _, h6⟩ B hB
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  rw [div_le_iff₀ hT] at h4
  rw [le_div_iff₀ hT] at h2
  have h7 := h3 X h6 B hB
  have h8 := (abs_le.mp h1).2
  have h9 := (abs_le.mp h5).1
  have h10 : ε * (n:ℝ)^(1/3:ℝ) = 5*(e * (n:ℝ)^(1/3:ℝ)) := by rw [he]; ring
  change (ι - e) * _ ≤ ∫ X, V n X ∂sampleLaw f n at h2
  rw [sub_mul] at h2 ⊢
  linarith

end OracleCount.Budget
