module

public import FrequencyRule.Basic
public import SharpRisk.UpperBound
public import SharpCount.UpsLimitLoss
import Mathlib.Algebra.Order.Chebyshev

/-! # Competitors with short bins

The penalized histogram is compared with two others. The first is the best mesh partition of the
proof of the sharp upper bound: its bins are at most as long as one block, and its risk is close to
the limit. The second has ⌈n^{1/3}⌉ equal bins. This is step 6 of the plan. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n : ℕ}

theorem Short.mono {v w : ℝ} {B : Bins} (h : Short v B) (hv : v ≤ w) : Short w B :=
  ⟨h.1, fun e he => (h.2 e he).trans hv⟩

/-! ### Lengths -/

theorem cbrt_ge_one (hn : 1 ≤ n) : 1 ≤ cbrt n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

theorem cbrt_cube (n : ℕ) : (n:ℝ) = cbrt n ^ 3 := (cube_scale n).2.1

theorem inv_cbrt_le_maxBin {m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h : (m:ℝ) ≤ cbrt n) :
    1 / cbrt n ≤ maxBin n m := by
  have h0 : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : 1 ≤ ratio n m := (one_le_div h0).mpr h
  exact div_le_div_of_nonneg_right (Real.one_le_rpow h1 (by norm_num))
    (zero_le_one.trans (cbrt_ge_one hn))

theorem inv_le_maxBin {m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h : (m:ℝ) ≤ cbrt n) :
    1 / (n:ℝ) ≤ maxBin n m := by
  have h1 := cbrt_ge_one hn
  refine le_trans ?_ (inv_cbrt_le_maxBin hn hm h)
  refine one_div_le_one_div_of_le (by linarith) ?_
  rw [cbrt_cube n]
  exact le_self_pow₀ h1 (by norm_num)

theorem maxBin_le_one {m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h : (m:ℝ) ≤ cbrt n) :
    maxBin n m ≤ 1 := by
  have h0 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h1 := cbrt_ge_one hn
  have h2 : 1 ≤ ratio n m := (one_le_div (by linarith)).mpr h
  rw [maxBin, div_le_one (by linarith)]
  calc ratio n m ^ (1/4:ℝ) ≤ ratio n m ^ (1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)
    _ = cbrt n / m := by rw [Real.rpow_one, ratio]
    _ ≤ cbrt n := div_le_self (by linarith) h0

theorem inv_blocks_le_maxBin {m T₀ : ℕ} (hn : 1 ≤ n) (hT : 0 < T₀)
    (h : (T₀:ℝ)^4 ≤ ratio n m) : 1 / (blocks T₀ n : ℝ) ≤ maxBin n m := by
  have hT' : (0:ℝ) < T₀ := by exact_mod_cast hT
  have h1 : 0 < cbrt n := zero_lt_one.trans_le (cbrt_ge_one hn)
  have h2 : (T₀:ℝ) ≤ ratio n m ^ (1/4:ℝ) := by
    have := Real.rpow_le_rpow (by positivity) h (show (0:ℝ) ≤ 1/4 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hT'.le, show ((4:ℕ):ℝ) * (1/4) = 1 by norm_num,
      Real.rpow_one] at this
  calc 1 / (blocks T₀ n : ℝ) ≤ 1 / (cbrt n / T₀) :=
        one_div_le_one_div_of_le (by positivity) (Nat.le_ceil _)
    _ = T₀ / cbrt n := one_div_div _ _
    _ ≤ _ := div_le_div_of_nonneg_right h2 h1.le

/-! ### Mesh partitions -/

/-- `blocks_patch` with the length of the bins: no bin leaves its block. -/
theorem blocks_short {N m : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) (J : ℕ) :
    ∃ C, Patch (fun _ => True) 0 ((J:ℝ)/N) C ∧
      n * lossOf f X C = ∑ i ∈ Finset.range J, blockOpt f X N m i ∧
      ∀ e ∈ C, e.2 - e.1 ≤ 1/(N:ℝ) := by
  induction J with
  | zero => exact ⟨∅, by simpa using patch_empty 0, by simp [lossOf], by simp⟩
  | succ J ih =>
    obtain ⟨C, hC, hl, hs⟩ := ih
    obtain ⟨C', hC', hl'⟩ := opt_patch f X hN hm J m
    rw [node_first, node_end N J hm] at hC'
    have h1 : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
    refine ⟨C ∪ C', by push_cast; exact hC.append hC' (by positivity) h1, ?_, fun e he => ?_⟩
    · rw [hC.lossOf_append hC', mul_add, hl, hl', Finset.sum_range_succ, blockOpt]
    · rcases Finset.mem_union.mp he with he | he
      · exact hs e he
      · obtain ⟨a, -, b⟩ := hC'.proper e he
        have : ((J:ℝ)+1)/N - (J:ℝ)/N = 1/N := by ring
        linarith

/-- **Short competitors with the limit risk.** T₀ can be taken as large as one likes. -/
theorem short_competitor (h : H1Density f) {η : ℝ} (hη : 0 < η) (T₁ : ℕ) :
    ∃ T₀ : ℕ, T₁ ≤ T₀ ∧ 0 < T₀ ∧ ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
      (∀ n X, 0 ≤ U n X) ∧ (∀ n, Measurable (U n)) ∧
      (∀ n, 1 ≤ n → Integrable (U n) (sampleLaw f n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤ limitRisk f + η) ∧
      ∀ n, 1 ≤ n → ∀ X : Fin n → ℝ, ∃ B, Short (1 / blocks T₀ n) B ∧
        histLoss f X B ≤ U n X := by
  have hD := h.dens
  obtain ⟨q, h1, hq, hq1⟩ := (((mesh_limit hD).eventually_lt_const
    (lt_add_of_pos_right _ hη)).and
      ((eventually_gt_atTop 0).and (eventually_ge_atTop T₁))).exists
  rw [ext_integral] at h1
  have hm : 0 < q*q := Nat.mul_pos hq hq
  let W (n : ℕ) (X : Fin n → ℝ) := ∑ J ∈ Finset.range (blocks q n),
    blockOpt (ext f) X (blocks q n) (q*q) J
  have hW0 (n X) : 0 ≤ W n X := Finset.sum_nonneg fun J _ => blockOpt_nonneg _ _ _ _ _
  have hI (n : ℕ) (hn : 1 ≤ n) : ∀ J ∈ Finset.range (blocks q n),
      Integrable (fun X => blockOpt (ext f) X (blocks q n) (q*q) J) (sampleLaw f n) := by
    intro J hJ
    have := integrable_blockOpt hD hn hm (Finset.mem_range.mp hJ)
    rwa [h.law_ext] at this
  refine ⟨q, hq1, hq, fun n X => W n X / n, fun n X => div_nonneg (hW0 n X) (Nat.cast_nonneg n),
    fun n => ?_, fun n hn => (integrable_finsetSum _ (hI n hn)).div_const _, ?_, fun n hn X => ?_⟩
  · rcases Nat.eq_zero_or_pos (blocks q n) with h0 | h0
    · simp only [W, h0, Finset.range_zero, Finset.sum_empty]; exact measurable_const
    · exact (Finset.measurable_sum _ fun J _ =>
        measurable_blockOpt hD.cont n h0 hm J).div_const _
  · filter_upwards [(blockSum_tendsto hD hq hq).eventually_lt_const h1,
      eventually_ge_atTop 1] with n h2 hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
    rw [h.law_ext] at h2
    rw [integral_div, scaled_eq hn, mul_div_cancel₀ _ hn', integral_finsetSum _ (hI n hn)]
    exact h2.le
  · obtain ⟨C, hC, hl, hs⟩ := blocks_short (ext f) X (blocks_pos hq hn) hm (blocks q n)
    have hN : (blocks q n : ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hq hn).ne'
    rw [div_self hN] at hC
    have hP : FreePartition C := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
    refine ⟨C, ⟨hP, hs⟩, ?_⟩
    rw [← histLoss_ext, hP.histLoss_cont X hD.cont, le_div_iff₀ (by exact_mod_cast hn), mul_comm]
    exact hl.le

/-! ### Equal bins -/

/-- N equal bins. -/
def evenBins (N : ℕ) : Bins := (Finset.range N).image fun i : ℕ => ((i:ℝ)/N, ((i:ℝ)+1)/N)

/-- ⌈n^{1/3}⌉ equal bins. -/
def cbrtBins (n : ℕ) : Bins := evenBins ⌈cbrt n⌉₊

theorem evenBins_short {N : ℕ} (hN : 0 < N) : Short (1/(N:ℝ)) (evenBins N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hle {i j : ℕ} (h : i + 1 ≤ j) : ((i:ℝ)+1)/N ≤ (j:ℝ)/N := by
    gcongr; exact_mod_cast h
  refine ⟨⟨?_, fun _ _ => ⟨trivial, trivial⟩, ?_, fun t ht => ?_⟩, ?_⟩
  · simp only [evenBins, Finset.forall_mem_image, Finset.mem_range]
    exact fun i hi => ⟨by positivity, by gcongr; linarith, block_end_le hi⟩
  · simp only [evenBins, Finset.forall_mem_image, Finset.mem_range]
    intro i _ j _
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inr (Or.inl (hle h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hle h))
  · have h0 : 0 ≤ t*N := mul_nonneg ht.1 hN'.le
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr ((Nat.floor_lt h0).mpr ?_)), ?_, ?_⟩
    · nlinarith [ht.2]
    · exact (div_le_iff₀ hN').mpr (Nat.floor_le h0)
    · exact (lt_div_iff₀ hN').mpr (Nat.lt_floor_add_one _)
  · simp only [evenBins, Finset.forall_mem_image]
    exact fun i _ => by rw [← sub_div, add_sub_cancel_left]

theorem cbrt_ceil_pos (hn : 1 ≤ n) : 0 < ⌈cbrt n⌉₊ :=
  Nat.ceil_pos.mpr (zero_lt_one.trans_le (cbrt_ge_one hn))

theorem cbrtBins_short (hn : 1 ≤ n) : Short (1 / cbrt n) (cbrtBins n) :=
  (evenBins_short (cbrt_ceil_pos hn)).mono
    (one_div_le_one_div_of_le (zero_lt_one.trans_le (cbrt_ge_one hn)) (Nat.le_ceil _))

theorem evenBins_lossOf {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (X : Fin n → ℝ) :
    lossOf f X (evenBins N) = ∑ i ∈ Finset.range N, binLossOf f X ((i:ℝ)/N) (((i:ℝ)+1)/N) := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [lossOf, evenBins, Finset.sum_image]
  intro i _ j _ hij
  have := (Prod.mk.inj hij).1
  rw [div_left_inj₀ hN'] at this
  exact_mod_cast this

/-- The loss of N equal bins: a squared bias and the count errors. -/
theorem evenBins_loss_le (hD : Dens f g) {N : ℕ} (hN : 0 < N) (X : Fin n → ℝ) :
    lossOf f X (evenBins N) ≤ (∫ x in (0:ℝ)..1, g x ^ 2)/N^2 +
      N * ∑ i ∈ Finset.range N, massErr f X ((i:ℝ)/N) (((i:ℝ)+1)/N)^2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hG : ∑ i ∈ Finset.range N, ∫ x in (i:ℝ)/N..((i:ℝ)+1)/N, g x ^ 2 =
      ∫ x in (0:ℝ)..1, g x ^ 2 := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun x => g x ^ 2) (a := fun i : ℕ => (i:ℝ)/N) (n := N) fun i _ => hD.sq _ _
    simpa [div_self hN'.ne'] using this
  rw [evenBins_lossOf hN, ← hG, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := hD.loss_le (X := X) (show (i:ℝ)/N < ((i:ℝ)+1)/N by gcongr; linarith)
  rw [show ((i:ℝ)+1)/N - (i:ℝ)/N = 1/N by ring] at h1
  refine h1.trans_eq ?_
  field_simp

/-- The second moment of the loss of N equal bins. -/
theorem evenBins_second (hD : Dens f g) {F : ℝ} (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F)
    {N : ℕ} (hN : 0 < N) (hn : 0 < n) :
    Measurable (fun X : Fin n → ℝ => lossOf f X (evenBins N)) ∧
    Integrable (fun X => lossOf f X (evenBins N) ^ 2) (iidLaw (densLaw f) n) ∧
    ∫ X, lossOf f X (evenBins N) ^ 2 ∂iidLaw (densLaw f) n ≤
      2*((∫ x in (0:ℝ)..1, g x ^ 2)/N^2)^2 + 288*(N^2*(N+n*F)^2)/n^4 := by
  have := hD.prob
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set G := ∫ x in (0:ℝ)..1, g x ^ 2
  have hcell (i : ℕ) (hi : i ∈ Finset.range N) :
      0 ≤ (i:ℝ)/N ∧ (i:ℝ)/N ≤ ((i:ℝ)+1)/N ∧ ((i:ℝ)+1)/N ≤ 1 :=
    ⟨by positivity, by gcongr; linarith, block_end_le (Finset.mem_range.mp hi)⟩
  let y (i : ℕ) (X : Fin n → ℝ) := massErr f X ((i:ℝ)/N) (((i:ℝ)+1)/N)
  have hy (i : ℕ) (hi : i ∈ Finset.range N) := by
    obtain ⟨c1, c2, c3⟩ := hcell i hi
    exact SharpCount.mass_fourth hD hn c1 c2 c3
  have hm : Measurable (fun X : Fin n → ℝ => lossOf f X (evenBins N)) := by
    simp only [evenBins_lossOf hN]
    refine Finset.measurable_sum _ fun i _ => ?_
    simp only [binLossOf_bias hD.cont _ (show (i:ℝ)/N < ((i:ℝ)+1)/N by gcongr; linarith)]
    exact (((measurable_massErr_left f n _ _).pow_const 2).div_const _).const_add _
  have h0 (X : Fin n → ℝ) : 0 ≤ lossOf f X (evenBins N) := by
    rw [evenBins_lossOf hN]
    exact Finset.sum_nonneg fun i hi => SharpRisk.binLossOf_nonneg (hcell i hi).2.1
  let R (X : Fin n → ℝ) := 2*(G/N^2)^2 + 2*N^3 * ∑ i ∈ Finset.range N, y i X ^ 4
  have hRi' : Integrable (fun X => 2*(N:ℝ)^3 * ∑ i ∈ Finset.range N, y i X ^ 4)
      (iidLaw (densLaw f) n) := (integrable_finsetSum _ fun i hi => (hy i hi).1).const_mul _
  have hRi : Integrable R (iidLaw (densLaw f) n) := (integrable_const _).add hRi'
  have hle (X : Fin n → ℝ) : lossOf f X (evenBins N) ^ 2 ≤ R X := by
    have h1 := evenBins_loss_le hD hN X
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun i => y i X ^ 2)
    simp only [Finset.card_range, ← pow_mul] at h2
    have h3 := pow_le_pow_left₀ (h0 X) h1 2
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*(N:ℝ)^2 by positivity)
    have h5 (a b : ℝ) : (a+b)^2 ≤ 2*a^2 + 2*b^2 := by nlinarith [sq_nonneg (a-b)]
    refine (h3.trans (h5 _ _)).trans ?_
    simp only [R]
    refine add_le_add le_rfl ((le_of_eq ?_).trans (h4.trans_eq ?_))
    · simp only [y]; ring
    · ring
  have hi : Integrable (fun X => lossOf f X (evenBins N) ^ 2) (iidLaw (densLaw f) n) :=
    hRi.mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle X)
  refine ⟨hm, hi, (integral_mono hi hRi hle).trans ?_⟩
  simp only [R]
  rw [integral_add (integrable_const _) hRi', integral_const_mul (2*(N:ℝ)^3),
    integral_finsetSum _ fun i hi => (hy i hi).1]
  simp only [integral_const, probReal_univ, one_smul]
  refine add_le_add le_rfl ?_
  have h1 : ∑ i ∈ Finset.range N, ∫ X, y i X ^ 4 ∂iidLaw (densLaw f) n ≤
      N * (144*(1+n*(F/N))^2/n^4) := by
    refine (Finset.sum_le_sum (g := fun _ => 144*(1+n*(F/N))^2/(n:ℝ)^4) fun i hi =>
      (hy i hi).2.trans ?_).trans_eq ?_
    · obtain ⟨c1, c2, c3⟩ := hcell i hi
      have hp0 := sub_nonneg.mpr (hD.mono c2)
      have hp : prim f (((i:ℝ)+1)/N) - prim f ((i:ℝ)/N) ≤ F/N := by
        rw [prim_sub hD.cont]
        refine (intervalIntegral.integral_mono_on c2 (hD.cont.intervalIntegrable _ _)
          intervalIntegrable_const fun x hx => hF x ⟨c1.trans hx.1, hx.2.trans c3⟩).trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      gcongr
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp
  ring

/-- **Equal bins.** The loss of ⌈n^{1/3}⌉ equal bins has second moment of order n^{-4/3}. -/
theorem cbrtBins_loss (h : H1Density f) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    Measurable (fun X : Fin n → ℝ => histLoss f X (cbrtBins n)) ∧
    Integrable (fun X => histLoss f X (cbrtBins n) ^ 2) (sampleLaw f n) ∧
    ∫ X, histLoss f X (cbrtBins n) ^ 2 ∂sampleLaw f n ≤ C / cbrt n ^ 4 := by
  have hD := h.dens
  obtain ⟨F₀, hF₀⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hD.cont.continuousOn
  let F := max F₀ 0
  have hF0 : 0 ≤ F := le_max_right _ _
  have hF : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ F := fun x hx =>
    (hF₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  set G := ∫ x in (0:ℝ)..1, (Ioc (0:ℝ) 1).indicator (deriv f) x ^ 2 with hG
  refine ⟨2*G^2 + 1152*(2+F)^2, by positivity, fun n hn => ?_⟩
  have hN := cbrt_ceil_pos hn
  have hT := cbrt_ge_one hn
  have hT0 : 0 < cbrt n := by linarith
  have e (X : Fin n → ℝ) : histLoss f X (cbrtBins n) = lossOf (ext f) X (evenBins ⌈cbrt n⌉₊) := by
    rw [← histLoss_ext, cbrtBins, (evenBins_short hN).1.histLoss_cont X hD.cont]
  obtain ⟨h1, h2, h3⟩ := evenBins_second hD hF hN hn
  rw [h.law_ext] at h2 h3
  simp only [e]
  refine ⟨h1, h2, h3.trans ?_⟩
  rw [← hG]
  have n1 : cbrt n ≤ ⌈cbrt n⌉₊ := Nat.le_ceil _
  have n2 : (⌈cbrt n⌉₊:ℝ) ≤ 2*cbrt n := by linarith [Nat.ceil_lt_add_one hT0.le]
  set N : ℝ := ((⌈cbrt n⌉₊ : ℕ) : ℝ)
  have hN0 : 0 < N := by linarith
  have hTT : cbrt n ≤ cbrt n ^ 3 := le_self_pow₀ hT (by norm_num)
  rw [cbrt_cube n]
  set T := cbrt n
  calc 2*(G/N^2)^2 + 288*(N^2*(N+T^3*F)^2)/(T^3)^4
      ≤ 2*(G^2/T^4) + 288*((2*T)^2*(2*T^3+T^3*F)^2)/(T^3)^4 := by
        rw [div_pow, ← pow_mul]
        gcongr
        linarith
    _ = _ := by field_simp; ring

end OracleCount.FrequencyRule
