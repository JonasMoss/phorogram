import FloorTame.Light
import Survey.TameTree

/-! # The tree with a floor on the mass

Take the tree of Theorem 12 (`Good.place_tree`) with the price 1/n in place of log n / n, and drop its intervals with a mass below
2K log n / n. The dropped intervals cost at most a multiple of peak(f, log n / n), by `light_sum`. So the price and the
bias of the far and the near intervals need no new proof. -/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace OracleCount.PrunedTree.FloorTame
open TameRisk (L2Dens MonoPieces)
open SquareRisk.Lower (cut)
open TameRate (M Places)
open Good

variable {f : ℝ → ℝ} {n j k : ℕ} {K : ℝ}

/-- The cost of a tree with a constant price: ∫(f-f_T)² + (1/n) ∑ P(I)/|I|. -/
def flatCost (f : ℝ → ℝ) (n : ℕ) (T : Finset (ℕ × ℕ)) : ℝ := bias f T + 1/(n:ℝ) * ∑ i ∈ T, 2^i.1 * mass f i

/-- Mₙ tends to 0. -/
theorem M_zero (h : L2Dens f) : Tendsto (M f) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => (n:ℝ)^(-(2/3):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => ∫ x in Set.Ioc (0:ℝ) 1, TameRate.low f n x) atTop (𝓝 (∫ _ in Set.Ioc (0:ℝ) 1, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => f x ^ 2)
      (fun n => (TameRate.low_meas h.meas n).aestronglyMeasurable) h.int_two (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (TameRate.low_nonneg h.nonneg n x)]; exact min_le_left _ _
    · refine squeeze_zero (fun n => TameRate.low_nonneg h.nonneg n x) (fun n => min_le_right _ _) ?_
      simpa using hp.mul_const (TameRisk.rate f x)
  rw [integral_zero] at h1
  refine h1.congr fun n => ?_
  rw [M, intervalIntegral.integral_of_le zero_le_one]

theorem log_div_zero : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

/-- A number of observations m with log m / m about 1/n. -/
theorem other_count (hn : 3 ≤ n) (h3 : Real.log n / n ≤ 1/3) :
    ∃ m : ℕ, 3 ≤ m ∧ Real.log m / m ≤ 1/n ∧ 1/(3*n) ≤ Real.log m / m ∧ Real.log m ≤ 2*Real.log n := by
  have hL := Survey.one_le_log hn
  set L := Real.log n
  have hn0 : (0:ℝ) < n := by positivity
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := Nat.le_ceil (2*n*L)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ 2*n*L by positivity)
  set m := ⌈2*n*L⌉₊
  have h4 : (n:ℝ) ≤ m := by nlinarith
  have h5 : (m:ℝ) ≤ 3*n*L := by nlinarith
  have hm0 : (0:ℝ) < m := by linarith
  rw [div_le_iff₀ hn0] at h3
  have h6 : Real.log m ≤ 2*L := by
    have : (m:ℝ) ≤ n^2 := by nlinarith
    have := Real.log_le_log hm0 this
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h7 : L ≤ Real.log m := Real.log_le_log hn0 h4
  refine ⟨m, by exact_mod_cast hn3.trans h4, ?_, ?_, h6⟩
  · rw [div_le_div_iff₀ hm0 hn0]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) hm0]; nlinarith

theorem mass_half (h : L2Dens f) (hk : k < 2^(j+1)) : mass f (j+1,k) ≤ mass f (j,k/2) := by
  have hk2 : k/2 < 2^j := by rw [pow_succ] at hk; omega
  have h0 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x := fun x _ => h.nonneg x
  rw [mass_split h.int_one hk2]
  have a1 := Good.mass_nonneg h0 (show 2*(k/2) < 2^(j+1) by rw [pow_succ]; omega)
  have a2 := Good.mass_nonneg h0 (show 2*(k/2)+1 < 2^(j+1) by rw [pow_succ]; omega)
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · have : k = 2*(k/2) := by omega
    rw [← this]; rw [← this] at a2; linarith
  · have : k = 2*(k/2)+1 := by omega
    rw [← this]; linarith

/-- **Dropping the intervals with little mass.** -/
theorem prune (h : L2Dens f) (hp : MonoPieces f) (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (m : ℕ) T, 1/(3*(n:ℝ)) ≤ Real.log m/m → IsTree m T → cost f m T < 1/9 → ∃ S, IsTree n S ∧
      (∀ i ∈ S, 2*K*Real.log n/n ≤ mass f i) ∧ flatCost f n S ≤ 3*cost f m T + C*peak f (Real.log n/n) := by
  classical
  obtain ⟨C1, hC1, hl⟩ := light_sum h hp
  obtain ⟨C2, hC2, hk⟩ := peak_mul h (2*K)
  refine ⟨C1*C2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3, (log_div_zero.const_mul (2*K)).eventually_le_const (show 2*K*0 < 1 by norm_num)]
    with n hn hmu m T hm2 hT hs
  have hn0 : (0:ℝ) < n := by positivity
  have hL : 0 < Real.log n := by linarith [Survey.one_le_log hn]
  set s := Real.log m / m with hsd
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hm2
  have hmass (i) (hi : i ∈ T) : 0 ≤ mass f i := Good.mass_nonneg (fun x _ => h.nonneg x) (j := i.1) (k := i.2) (hT i hi).1.1
  have hpr (i : ℕ × ℕ) : price f m i = s*(2^i.1*mass f i) + s^2*2^i.1 := Good.price_eq f m i.1 i.2
  have hb : 0 ≤ bias f T := IsTree.bias_nonneg hT h.two h.mass
  have hp0 (i) (hi : i ∈ T) : 0 ≤ price f m i := by
    rw [hpr]; have := hmass i hi; positivity
  -- no interval is short
  have hlen (i) (hi : i ∈ T) : 2^i.1 ≤ n^2 := by
    by_contra! hc2
    have a1 : price f m i ≤ cost f m T := by
      have := single_le_sum hp0 hi
      rw [cost]; linarith
    have a2 : (1/(3*(n:ℝ)))^2 * n^2 ≤ s^2*2^i.1 := by
      have : (n:ℝ)^2 ≤ 2^i.1 := by exact_mod_cast hc2.le
      gcongr
    have a3 : (1/(3*(n:ℝ)))^2 * n^2 = 1/9 := by field_simp; norm_num
    have a4 : 0 ≤ s*(2^i.1*mass f i) := by have := hmass i hi; positivity
    rw [hpr] at a1
    linarith
  set μ := 2*K*Real.log n/n with hμ
  have hμ0 : 0 < μ := by positivity
  have hμe : μ = 2*K*(Real.log n/n) := mul_div_assoc _ _ _
  refine ⟨{i ∈ T | μ ≤ mass f i}, fun i hi => ?_, fun i hi => (mem_filter.mp hi).2, ?_⟩
  · obtain ⟨hi, h1⟩ := mem_filter.mp hi
    refine ⟨⟨(hT i hi).1.1, hlen i hi⟩, fun h0 => mem_filter.mpr ⟨(hT i hi).2 h0, h1.trans ?_⟩⟩
    obtain ⟨j, k⟩ := i
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact mass_half h (hT _ hi).1.1
  · have e1 := sum_filter_add_sum_filter_not T (fun i => μ ≤ mass f i) fun i => coef f i ^ 2
    have e2 := hl μ hμ0 (by rw [hμe]; exact hmu) {i ∈ T | ¬ μ ≤ mass f i} fun i hi => by
      obtain ⟨hi, h1⟩ := mem_filter.mp hi
      exact ⟨(hT i hi).1.1, (not_le.mp h1).le⟩
    have e3 := hk (Real.log n/n) (by positivity) μ hμ0.le hμe.le
    have e4 : 1/(n:ℝ) * ∑ i ∈ T with μ ≤ mass f i, 2^i.1*mass f i ≤ 3*∑ i ∈ T, price f m i := by
      have b1 : ∑ i ∈ T with μ ≤ mass f i, 2^i.1*mass f i ≤ ∑ i ∈ T, 2^i.1*mass f i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => by have := hmass i hi; positivity
      calc _ ≤ 1/(n:ℝ) * ∑ i ∈ T, 2^i.1*mass f i := by gcongr
        _ = ∑ i ∈ T, 1/(n:ℝ)*(2^i.1*mass f i) := mul_sum _ _ _
        _ ≤ ∑ i ∈ T, 3*price f m i := sum_le_sum fun i hi => by
            have b2 : 0 ≤ 2^i.1*mass f i := by have := hmass i hi; positivity
            have b3 : 1/(n:ℝ) ≤ 3*s := by
              calc 1/(n:ℝ) = 3*(1/(3*n)) := by field_simp
                _ ≤ _ := by gcongr
            have b4 : 0 ≤ s^2*2^i.1 := by positivity
            rw [hpr]
            nlinarith [mul_le_mul_of_nonneg_right b3 b2]
        _ = _ := (mul_sum _ _ _).symm
    have e5 : C1*peak f μ ≤ C1*(C2*peak f (Real.log n/n)) := by gcongr
    rw [flatCost, cost]
    have e6 : bias f {i ∈ T | μ ≤ mass f i} = bias f T + ∑ i ∈ T with ¬ μ ≤ mass f i, coef f i ^ 2 := by
      simp only [bias]; linarith
    rw [e6]
    linarith

/-- **The tree with a floor**, for a density with finitely many special places and finitely many monotone pieces. -/
theorem floor_tree (h : L2Dens f) {E : Finset ℝ} (hP : Places (cut f) E) (hp : MonoPieces f) (hM : 0 < M f 1)
    (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ T, IsTree n T ∧ (∀ i ∈ T, 2*K*Real.log n/n ≤ mass f i) ∧
      flatCost f n T ≤ C*(M f n + peak f (Real.log n/n)) := by
  have hS := TameRisk.Infinite.cut_sDens h
  obtain ⟨C0, hC0, ht⟩ := place_tree (Survey.cut_l2 h) hS hP
  obtain ⟨C1, hC1, hpr⟩ := prune h hp hK
  have hinv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0:ℝ) < n := Nat.cast_pos.mpr hn
    change (0:ℝ) < 1/n
    positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, C0*(1/M f 1 + 1)*M f n < 1/9 := by
    have := (M_zero h).const_mul (C0*(1/M f 1 + 1))
    rw [mul_zero] at this
    exact this.eventually_lt_const (by norm_num)
  refine ⟨3*(C0*(1/M f 1 + 1)) + C1, by positivity, ?_⟩
  filter_upwards [hinv.eventually ht, hsmall, eventually_ge_atTop 3, hpr,
    log_div_zero.eventually_le_const (show (0:ℝ) < 1/3 by norm_num)] with n ht hs hn hpr h3
  have hn0 : (0:ℝ) < n := by positivity
  have hL : 0 < Real.log n := by linarith [Survey.one_le_log hn]
  obtain ⟨m, hm3, hm1, hm2, -⟩ := other_count hn h3
  obtain ⟨T, hT, hc⟩ := ht m n hm3 (by omega) hm1 le_rfl
  rw [Survey.cost_cut hT, TameRate.M_cut] at hc
  have hMn : 0 ≤ M f n := by rw [← TameRate.M_cut]; exact TameRate.low_int_nonneg hS n zero_le_one
  have h5 : (1/(n:ℝ))^(2/3:ℝ) ≤ 1/M f 1 * M f n := by
    have := TameRate.M_ge hS (by omega : 0 < n)
    rw [TameRate.M_cut, TameRate.M_cut] at this
    rw [one_div, Real.inv_rpow hn0.le, ← Real.rpow_neg hn0.le, one_div, ← div_eq_inv_mul, le_div_iff₀ hM]; exact this
  have hc : cost f m T ≤ C0*(1/M f 1 + 1)*M f n := by
    calc _ ≤ C0*(1/M f 1 * M f n + M f n) := hc.trans (by gcongr)
      _ = _ := by ring
  obtain ⟨S, hS1, hS2, hS3⟩ := hpr m T hm2 hT (hc.trans_lt hs)
  refine ⟨S, hS1, hS2, hS3.trans ?_⟩
  have hq : 0 ≤ peak f (Real.log n/n) := (peak_pos h (by positivity) (by linarith)).le
  have h7 : 0 ≤ C1*M f n := by positivity
  have h8 : 0 ≤ 3*(C0*(1/M f 1 + 1))*peak f (Real.log n/n) := by positivity
  nlinarith

end OracleCount.PrunedTree.FloorTame
