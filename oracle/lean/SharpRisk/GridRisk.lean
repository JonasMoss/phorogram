module

public import SharpRisk.GridStep
public import SharpRisk.Main
public import GeneralPilot.Rule

/-! # Every grid much finer than n^{-1/3} has the sharp risk

The best histogram with knots in {0, 1/G, …, 1} has the risk of the unrestricted oracle to first
order, as soon as G/n^{1/3} → ∞. The grid need not be related to the blocks. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot
variable {f g : ℝ → ℝ} {n N m G : ℕ} {ε : ℝ}

/-- Sum of the squared count errors between the nodes of block J and their rounded versions. -/
def roundErr (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (G N m J : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m+1), massErr f X (down G (node N m J i)) (node N m J i) ^ 2

/-- **One block.** -/
theorem round_block (hD : Dens f g) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) (hG : 0 < G)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hGm : (N:ℝ)*m ≤ ε*G) {J : ℕ} :
    opt (roundCost f X G N m J) m ≤ (1+3*ε) * blockOpt f X N m J +
      m * (2*n/((G:ℝ)*N) * (∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2) +
        8*n*N*m/ε * roundErr f X G N m J) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hS : 0 ≤ roundErr f X G N m J := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : ((J:ℝ)-1)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
  have hI : 0 ≤ ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hle fun _ => sq_nonneg _
  have hD0 : 0 < 1/((N:ℝ)*m) := by positivity
  have hh : 1/(G:ℝ) ≤ ε*(1/((N:ℝ)*m)) := by
    rw [mul_one_div, div_le_div_iff₀ hG' (by positivity)]; linarith
  have hhN : 1/(G:ℝ) ≤ 1/N := by
    refine one_div_le_one_div_of_le hN' ?_
    nlinarith
  refine opt_affine (by positivity) fun i j hij hj => ?_
  have hmem (i : ℕ) (hi : i ≤ m) : massErr f X (down G (node N m J i)) (node N m J i) ^ 2 ≤
      roundErr f X G N m J :=
    Finset.single_le_sum (f := fun i => massErr f X (down G (node N m J i)) (node N m J i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range_succ_iff.mpr hi)
  have h1 : (1:ℝ) ≤ (j:ℝ)-i := by
    have : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    linarith
  have hlen : 1/((N:ℝ)*m) ≤ node N m J j - node N m J i := by
    rw [node_sub]; exact div_le_div_of_nonneg_right h1 (by positivity)
  have hs := round_bin (X := X) hD hε hε1 (down_le hG (node_nonneg N m J i))
    (down_le hG (node_nonneg N m J j)) (down_gt hG _) (down_gt hG _) hD0 hlen hh
  set l := node N m J i
  set r := node N m J j
  have hr : r ≤ ((J:ℝ)+1)/N := node_le_last hm hj N J
  have hl : (J:ℝ)/N ≤ l := node_ge_first N m J i
  have hl' : ((J:ℝ)-1)/N ≤ down G l := by
    have := down_gt hG l
    rw [sub_div]; linarith
  have hrl : r - down G l ≤ 2/N := by
    have e : ((J:ℝ)+1)/N - ((J:ℝ)-1)/N = 2/N := by ring
    linarith
  have hlr : down G l ≤ r := (down_le hG (node_nonneg N m J i)).trans (by linarith)
  have hint : (∫ x in down G l..r, g x ^ 2) ≤ ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2 :=
    intervalIntegral.integral_mono_interval hl' hlr hr
      (Eventually.of_forall fun _ => sq_nonneg _) (hD.sq _ _)
  have hint0 : 0 ≤ ∫ x in down G l..r, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hlr fun _ => sq_nonneg _
  have h2 : 1/(G:ℝ)*(r - down G l)*(∫ x in down G l..r, g x ^ 2) ≤
      1/(G:ℝ)*(2/N)*(∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2) := by gcongr
  have h3 : 4/(ε*(1/((N:ℝ)*m))) * (massErr f X (down G l) l ^ 2 + massErr f X (down G r) r ^ 2) ≤
      4/(ε*(1/((N:ℝ)*m))) * (2 * roundErr f X G N m J) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [hmem i (hij.le.trans hj), hmem j hj]
  have h4 := mul_le_mul_of_nonneg_left (hs.trans (add_le_add (add_le_add le_rfl h2) h3)) hn'
  rw [roundCost, blockCost]
  refine h4.trans_eq ?_
  field_simp
  ring

/-- The mean of the rounding errors in one block. -/
theorem roundErr_mean (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) (hG : 0 < G) {J : ℕ} (hJ : J < N) :
    Integrable (fun X => roundErr f X G N m J) (iidLaw (densLaw f) n) ∧
      (∫ X, roundErr f X G N m J ∂iidLaw (densLaw f) n) ≤
        ((m:ℝ)+1) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/((G:ℝ)*n)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hS : 0 ≤ 2 + ∫ x in (0:ℝ)..1, g x ^ 2 := by
    have := intervalIntegral.integral_nonneg_of_forall (μ := volume) (zero_le_one (α := ℝ))
      fun x => sq_nonneg (g x)
    linarith
  have h (i : ℕ) (hi : i ∈ Finset.range (m+1)) := hD.mass_var hn (down_nonneg G (node N m J i))
    (down_le hG (node_nonneg N m J i)) (node_le_one hJ hm (Finset.mem_range_succ_iff.mp hi))
  refine ⟨integrable_finsetSum _ fun i hi => (h i hi).1, ?_⟩
  unfold roundErr
  rw [integral_finsetSum _ fun i hi => (h i hi).1]
  refine (Finset.sum_le_card_nsmul _ _ ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/((G:ℝ)*n))
    fun i hi => ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul]; push_cast; rfl)
  refine (h i hi).2.trans ?_
  rw [← div_div]
  refine div_le_div_of_nonneg_right ?_ hn'.le
  refine (dens_mass_le hD (down_nonneg G _) (down_le hG (node_nonneg N m J i))
    (node_le_one hJ hm (Finset.mem_range_succ_iff.mp hi))).trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (down_gt hG _) hS

/-- Neighbouring windows cover each point twice. -/
theorem window_sum (hD : Dens f g) (hN : 0 < N) :
    ∑ J ∈ Finset.range N, (∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2) ≤
      2 * ∫ x in (-1:ℝ)..1, g x ^ 2 := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0:ℝ) < N := by linarith
  have hs (J : ℕ) : (∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2) =
      (∫ x in ((J:ℝ)-1)/N..(((J+1:ℕ):ℝ)-1)/N, g x ^ 2) +
        ∫ x in (J:ℝ)/N..((J+1:ℕ):ℝ)/N, g x ^ 2 := by
    push_cast
    rw [add_sub_cancel_right, intervalIntegral.integral_add_adjacent_intervals (hD.sq _ _)
      (hD.sq _ _)]
  simp only [hs, Finset.sum_add_distrib]
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun J : ℕ => ((J:ℝ)-1)/N)
      fun _ _ => hD.sq _ _,
    intervalIntegral.sum_integral_adjacent_intervals (a := fun J : ℕ => (J:ℝ)/N)
      fun _ _ => hD.sq _ _]
  have hb (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      (∫ x in a..b, g x ^ 2) ≤ ∫ x in (-1:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_mono_interval ha hab hb
      (Eventually.of_forall fun _ => sq_nonneg _) (hD.sq _ _)
  have h1 := hb (((0:ℕ):ℝ)/N) ((N:ℝ)/N) (by simp) (by gcongr) (div_self h0.ne').le
  have h2 := hb ((((0:ℕ):ℝ)-1)/N) (((N:ℝ)-1)/N) (by rw [le_div_iff₀ h0]; push_cast; linarith)
    (by gcongr) (by rw [div_le_one h0]; linarith)
  linarith

/-! ### Measurability -/

theorem measurable_gridLoss (hf : ContinuousOn f (Icc 0 1)) (n G : ℕ) :
    Measurable fun X : Fin n → ℝ => gridLoss f X G :=
  Measurable.iInf fun C => measurable_histLoss_fixed hf C.val

theorem gridLoss_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (G : ℕ) : 0 ≤ gridLoss f X G :=
  Real.iInf_nonneg fun _ => histLoss_nonneg _ _ _

theorem integrable_gridLoss (hD : Dens f g) (hn : 0 < n) (hG : 0 < G) :
    Integrable (fun X => gridLoss f X G) (iidLaw (densLaw f) n) := by
  refine (integrable_binLossOf hD hn le_rfl zero_lt_one le_rfl).mono'
    (measurable_gridLoss hD.cont.continuousOn n G).aestronglyMeasurable
    (Eventually.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (gridLoss_nonneg _ _ _)]
  have h := unit_partition hG
  refine (gridLoss_le f X h).trans_eq ?_
  rw [h.histLoss_cont X hD.cont]
  simp [lossOf]

/-- **The risk on a grid against the risk on the blocks**, with an explicit error. -/
theorem grid_mean (hD : Dens f g) (hn : 0 < n) (hN : 0 < N) (hm : 0 < m) (hG : 0 < G)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hGm : (N:ℝ)*m ≤ ε*G) :
    n * ∫ X, gridLoss f X G ∂iidLaw (densLaw f) n ≤
      (1+3*ε) * (∑ J ∈ Finset.range N, ∫ X, blockOpt f X N m J ∂iidLaw (densLaw f) n) +
      m * (4*n/((G:ℝ)*N) * (∫ x in (-1:ℝ)..1, g x ^ 2) +
        8*(N:ℝ)^2*m*(m+1)/(ε*G) * (2 + ∫ x in (0:ℝ)..1, g x ^ 2)) := by
  have := hD.prob
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hNG : N*m ≤ G := by
    have : (N:ℝ)*m ≤ G := by nlinarith
    exact_mod_cast this
  let W (J : ℕ) : ℝ := ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2
  have hb (J : ℕ) (hJ : J ∈ Finset.range N) :
      Integrable (fun X => blockOpt f X N m J) (iidLaw (densLaw f) n) :=
    integrable_blockOpt hD hn hm (Finset.mem_range.mp hJ)
  have he (J : ℕ) (hJ : J ∈ Finset.range N) := roundErr_mean (G := G) (m := m) hD hn hm hG
    (Finset.mem_range.mp hJ)
  have hterm (J : ℕ) (hJ : J ∈ Finset.range N) : Integrable (fun X =>
      (1+3*ε) * blockOpt f X N m J + m * (2*n/((G:ℝ)*N) * W J +
        8*n*N*m/ε * roundErr f X G N m J)) (iidLaw (densLaw f) n) :=
    ((hb J hJ).const_mul _).add (((integrable_const _).add ((he J hJ).1.const_mul _)).const_mul _)
  rw [← integral_const_mul]
  refine (integral_mono ((integrable_gridLoss hD hn hG).const_mul _) (integrable_finsetSum _ hterm)
    fun X => (gridLoss_le_blocks hD X hN hm hG hNG).trans (Finset.sum_le_sum fun J _ =>
      round_block hD X hN hm hG hε hε1 hGm)).trans ?_
  rw [integral_finsetSum _ hterm]
  have hval (J : ℕ) (hJ : J ∈ Finset.range N) : (∫ X, ((1+3*ε) * blockOpt f X N m J +
      m * (2*n/((G:ℝ)*N) * W J + 8*n*N*m/ε * roundErr f X G N m J)) ∂iidLaw (densLaw f) n) ≤
      (1+3*ε) * (∫ X, blockOpt f X N m J ∂iidLaw (densLaw f) n) + m * (2*n/((G:ℝ)*N) * W J +
        8*n*N*m/ε * (((m:ℝ)+1) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/((G:ℝ)*n)))) := by
    have hi2 : Integrable (fun X => 2*n/((G:ℝ)*N) * W J + 8*n*N*m/ε * roundErr f X G N m J)
        (iidLaw (densLaw f) n) := (integrable_const _).add ((he J hJ).1.const_mul _)
    rw [integral_add ((hb J hJ).const_mul _) (hi2.const_mul _), integral_const_mul,
      integral_const_mul, integral_add (integrable_const _) ((he J hJ).1.const_mul _),
      integral_const, integral_const_mul, probReal_univ, one_smul]
    have := (he J hJ).2
    gcongr
  refine (Finset.sum_le_sum hval).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hw := window_sum hD hN
  have h1 : 2*n/((G:ℝ)*N) * ∑ J ∈ Finset.range N, W J ≤
      4*n/((G:ℝ)*N) * ∫ x in (-1:ℝ)..1, g x ^ 2 := by
    calc _ ≤ 2*n/((G:ℝ)*N) * (2 * ∫ x in (-1:ℝ)..1, g x ^ 2) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  have h2 : (N:ℝ) * (8*n*N*m/ε * (((m:ℝ)+1) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/((G:ℝ)*n)))) =
      8*(N:ℝ)^2*m*(m+1)/(ε*G) * (2 + ∫ x in (0:ℝ)..1, g x ^ 2) := by
    field_simp
  rw [h2]
  gcongr

/-! ### The limit -/

/-- The error of `grid_mean` is small for a fixed mesh. -/
theorem grid_err {G : ℕ → ℕ} (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    (T m : ℕ) (hT : 0 < T) (ε a b : ℝ) :
    Tendsto (fun n : ℕ => m * (4*n/((G n:ℝ)*blocks T n) * a +
      8*(blocks T n:ℝ)^2*m*(m+1)/(ε*G n) * b) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
  have hT' : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have h1 := blocks_ratio T
  have h2 := h1.inv₀ (by positivity)
  have h3 := hG.inv_tendsto_atTop
  have h4 := (((h2.mul h3).const_mul (4*a)).add (((h1.pow 2).mul h3).const_mul
    (8*m*(m+1)/ε*b))).const_mul (m:ℝ)
  simp only [mul_zero, add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hG.eventually_gt_atTop 0] with n hn hg
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (blocks T n:ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hT hn).ne'
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  have hG0 : (G n:ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_div] at hg; exact lt_irrefl _ hg
  have hc : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  simp only [Pi.inv_apply]
  set t := (n:ℝ)^(1/3:ℝ)
  rw [hc]
  rcases eq_or_ne ε 0 with rfl | hε
  · simp; field_simp
  · field_simp

theorem dens_grid_upper (hD : Dens f g) {G : ℕ → ℕ}
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, gridLoss f X (G n) ∂iidLaw (densLaw f) n ≤
      sharpC * (∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ)) + δ := by
  set ℓ := sharpC * ∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ)
  obtain ⟨q, h1, hq⟩ := (((mesh_limit hD).eventually_lt_const
    (show ℓ < ℓ + δ/3 by linarith)).and (eventually_gt_atTop 0)).exists
  have hc : Tendsto (fun ε : ℝ => (1+3*ε)*(ℓ+δ/3)) (𝓝[>] 0) (𝓝 (ℓ+δ/3)) := by
    have : Tendsto (fun ε : ℝ => (1+3*ε)*(ℓ+δ/3)) (𝓝 0) (𝓝 ((1+3*0)*(ℓ+δ/3))) :=
      Continuous.tendsto (by fun_prop) 0
    simpa using this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, he, hε1, hε⟩ := ((hc.eventually_lt_const
    (show ℓ + δ/3 < ℓ + 2*δ/3 by linarith)).and
    ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1/3))).and self_mem_nhdsWithin)).exists
  have hε0 : 0 < ε := hε
  have hm : 0 < q*q := Nat.mul_pos hq hq
  have hfine : ∀ᶠ n : ℕ in atTop, (blocks q n:ℝ)*((q*q:ℕ):ℝ) ≤ ε*G n := by
    have h := ((blocks_ratio q).mul hG.inv_tendsto_atTop).mul_const ((q*q:ℕ):ℝ)
    rw [mul_zero, zero_mul] at h
    filter_upwards [h.eventually_lt_const hε0, eventually_gt_atTop 0,
      hG.eventually_gt_atTop 0] with n h1 hn hg
    have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by
      have : (0:ℝ) < n := by exact_mod_cast hn
      positivity
    have hG0 : (0:ℝ) < G n := by
      by_contra h0
      exact absurd hg (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp h0) ht.le))
    simp only [Pi.inv_apply] at h1
    have e : (blocks q n:ℝ) / (n:ℝ)^(1/3:ℝ) * ((G n:ℝ)/(n:ℝ)^(1/3:ℝ))⁻¹ * ((q*q:ℕ):ℝ) =
        (blocks q n:ℝ) * ((q*q:ℕ):ℝ) / G n := by field_simp
    rw [e, div_lt_iff₀ hG0] at h1
    exact h1.le
  filter_upwards [(blockSum_tendsto hD hq hq).eventually_lt_const h1, eventually_gt_atTop 0, hfine,
    (grid_err hG q (q*q) hq ε (∫ x in (-1:ℝ)..1, g x ^ 2)
      (2 + ∫ x in (0:ℝ)..1, g x ^ 2)).eventually_lt_const (show 0 < δ/3 by linarith)]
    with n h2 hn h3 h4
  have hN := blocks_pos hq hn
  have hG0 : 0 < G n := by
    rcases Nat.eq_zero_or_pos (G n) with h | h
    · rw [h, Nat.cast_zero, mul_zero] at h3
      have : (0:ℝ) < (blocks q n:ℝ)*((q*q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hN hm
      linarith
    · exact h
  have ht : (0:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  have h5 := div_le_div_of_nonneg_right (grid_mean hD hn hN hm hG0 hε0 hε1 h3) ht
  rw [scaled_eq hn]
  rw [add_div, mul_div_assoc (1+3*ε)] at h5
  have h6 : (1+3*ε) * ((∑ J ∈ Finset.range (blocks q n),
      ∫ X, blockOpt f X (blocks q n) (q*q) J ∂iidLaw (densLaw f) n) / (n:ℝ)^(1/3:ℝ)) ≤
      (1+3*ε)*(ℓ+δ/3) := mul_le_mul_of_nonneg_left h2.le (by linarith)
  linarith

theorem gridLoss_ext (f : ℝ → ℝ) (X : Fin n → ℝ) (G : ℕ) :
    gridLoss (ext f) X G = gridLoss f X G :=
  congrArg iInf (funext fun C => histLoss_ext f X C.val)

theorem h1_integrable_gridLoss (h : H1Density f) (hn : 0 < n) (hG : 0 < G) :
    Integrable (fun X => gridLoss f X G) (sampleLaw f n) := by
  have := integrable_gridLoss h.dens hn hG
  rw [h.law_ext] at this
  simpa only [gridLoss_ext] using this

/-- **Every grid with G/n^{1/3} → ∞ has the sharp risk of the unrestricted oracle.** -/
theorem grid_sharp_risk (h : H1Density f) {G : ℕ → ℕ}
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, gridLoss f X (G n) ∂sampleLaw f n) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  obtain ⟨C, -, hC⟩ := oracle_risk h
  have hG0 : ∀ᶠ n in atTop, 0 < G n := by
    filter_upwards [hG.eventually_gt_atTop 0] with n hg
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, Nat.cast_zero, zero_div] at hg; exact lt_irrefl _ hg
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [(oracle_tendsto h).eventually_const_lt ha, hG0, eventually_gt_atTop 0]
      with n h1 h2 hn
    refine h1.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact integral_mono (hC n hn).1 (h1_integrable_gridLoss h hn h2)
      fun X => oracleLoss_le_grid f X h2
  · obtain ⟨δ, hδ, hlt⟩ : ∃ δ, 0 < δ ∧
        sharpC * (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) + δ < a :=
      ⟨_, half_pos (sub_pos.mpr ha), by linarith⟩
    have h1 := dens_grid_upper h.dens hG hδ
    simp only [ext_integral, h.law_ext, gridLoss_ext] at h1
    exact h1.mono fun n hn => hn.trans_lt hlt

end OracleCount.SharpRisk
