module

public import WeakTrend.Weights
public import WeakTrend.Abel
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic

/-! # The mean of the sum of the cubed gaps

The path of n observations in n cells has zeros 0 = z₀ < z₁ < … = n. `cubes n` is the weight of
∑ (z_{i+1} - z_i)³. Divided by W(n) n³ it tends to 1/5 (`cubes_tendsto`). The proof uses the exact
law of the gaps (`tot_cons`), and compares u(k) with C(2k,k)/4^k. -/

open Finset Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

theorem rat_bdd : ∃ V, 0 < V ∧ ∀ k, rat k ≤ V := by
  obtain ⟨V, hV⟩ := rat_tendsto.bddAbove_range
  exact ⟨V, (rat_pos 0).trans_le (hV ⟨0, rfl⟩), fun k => hV ⟨k, rfl⟩⟩

/-- Averages with the weights cen(i) cen(r-i) of a sequence with limit 0. -/
theorem cen_avg {b : ℕ → ℝ} {B : ℝ} (h0 : ∀ i, 0 ≤ b i) (hB : ∀ i, b i ≤ B)
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun r => ∑ i ∈ range (r+1), cen i * cen (r-i) * b i) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (h0 0).trans (hB 0)
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨K, hK⟩ := (hb.eventually_le_const (half_pos hε)).exists_forall_of_atTop
  have h1 : Tendsto (fun r => B * ∑ i ∈ range K, cen (r-i)) atTop (𝓝 (B * ∑ i ∈ range K, (0:ℝ))) :=
    (tendsto_finsetSum _ fun i _ => cen_tendsto.comp (tendsto_sub_atTop_nat i)).const_mul _
  simp only [sum_const_zero, mul_zero] at h1
  obtain ⟨N, hN⟩ := (h1.eventually_lt_const (half_pos hε)).exists_forall_of_atTop
  refine ⟨max N K, fun r hr => ?_⟩
  have h2 : 0 ≤ ∑ i ∈ range (r+1), cen i * cen (r-i) * b i := sum_nonneg fun i _ =>
    mul_nonneg (mul_pos (cen_pos _) (cen_pos _)).le (h0 i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]
  have hrK : K ≤ r := (le_max_right _ _).trans hr.le
  calc _ ≤ ∑ i ∈ range (r+1), (ε/2 * (cen i * cen (r-i)) + if i < K then B * cen (r-i) else 0) := by
        refine sum_le_sum fun i _ => ?_
        have c1 := cen_pos i
        have c2 := cen_pos (r-i)
        split_ifs with h
        · have h3 : cen i * cen (r-i) * b i ≤ 1 * cen (r-i) * B := by
            gcongr
            · exact h0 i
            · exact cen_le i
            · exact hB i
          have : 0 ≤ ε/2 * (cen i * cen (r-i)) := by positivity
          linarith
        · have := mul_le_mul_of_nonneg_left (hK i (not_lt.mp h)) (mul_pos c1 c2).le
          linarith
    _ = ε/2 + B * ∑ i ∈ range K, cen (r-i) := by
        rw [sum_add_distrib, ← mul_sum, cen_conv, mul_one, ← sum_filter, mul_sum]
        congr 1
        refine sum_congr ?_ fun _ _ => rfl
        ext i; simp only [mem_filter, mem_range]; omega
    _ < ε := by linarith [hN r ((le_max_left _ _).trans hr.le)]

/-- The convolution of u with itself. -/
def conv (r : ℕ) : ℝ := ∑ i ∈ range (r+1), u i * u (r-i)

theorem conv_tendsto : Tendsto conv atTop (𝓝 (1/2)) := by
  obtain ⟨V, hV0, hV⟩ := rat_bdd
  set v : ℝ := 1/√2
  have hv : v * v = 1/2 := by
    simp only [v]; rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hv0 : 0 ≤ v := by positivity
  let b (i : ℕ) : ℝ := |rat i - v|
  have hb : Tendsto b atTop (𝓝 0) := by
    have := (rat_tendsto.sub_const v).abs
    rwa [sub_self, abs_zero] at this
  have hbB (i) : b i ≤ V + v := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (rat_pos i), abs_of_nonneg hv0]; linarith [hV i]
  have h1 := cen_avg (fun i => abs_nonneg _) hbB hb
  have h2 := h1.const_mul (V + v)
  rw [mul_zero] at h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) h2
  have e : conv r - 1/2 = ∑ i ∈ range (r+1), cen i * cen (r-i) *
      ((rat i - v) * rat (r-i) + v * (rat (r-i) - v)) := by
    rw [← hv, ← mul_one (v*v), ← cen_conv r, mul_sum, conv, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [u_rat, u_rat]; ring
  rw [e, Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsym : ∑ i ∈ range (r+1), cen i * cen (r-i) * b (r-i) =
      ∑ i ∈ range (r+1), cen i * cen (r-i) * b i := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show r+1-1-i = r-i by omega, show r-(r-i) = i by omega]; ring
  calc _ ≤ ∑ i ∈ range (r+1), (V * (cen i * cen (r-i) * b i) + v * (cen i * cen (r-i) * b (r-i))) := by
        refine sum_le_sum fun i _ => ?_
        have c := mul_pos (cen_pos i) (cen_pos (r-i))
        rw [abs_mul, abs_of_pos c]
        have h3 : |(rat i - v) * rat (r-i) + v * (rat (r-i) - v)| ≤ b i * V + v * b (r-i) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (rat_pos _), abs_of_nonneg hv0]
          gcongr
          exact hV _
        calc _ ≤ cen i * cen (r-i) * (b i * V + v * b (r-i)) := by gcongr
          _ = _ := by ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsym]; ring

theorem conv_nonneg (r : ℕ) : 0 ≤ conv r := sum_nonneg fun _ _ => (mul_pos (u_pos _) (u_pos _)).le

/-- The weight of the sum of the cubed gaps between the zeros. -/
def cubes (n : ℕ) : ℝ := ∑ L ∈ Icc 1 n, ∑ i ∈ range (n-L+1), W i * (W L / L) * W (n-i-L) * (L:ℝ)^3

theorem cubes_eq (n : ℕ) : cubes n = exp n * ∑ L ∈ range (n+1), (L:ℝ)^2 * u L * conv (n-L) := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_add]
  rw [mul_sum, cubes]
  refine sum_congr (by ext l; simp only [mem_Icc, mem_Ico]; omega) fun L hL => ?_
  have hL' := mem_Icc.mp hL
  have h0 : (0:ℝ) < L := by exact_mod_cast hL'.1
  rw [conv, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have e : exp n = exp i * exp L * exp ((n-i-L : ℕ):ℝ) := by
    rw [← exp_add, ← exp_add]; congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
  rw [W_u i, W_u L, W_u (n-i-L), e, show n-L-i = n-i-L by omega]
  field_simp

/-- **One fifth.** -/
theorem cubes_tendsto : Tendsto (fun n : ℕ => cubes n / (W n * (n:ℝ)^3)) atTop (𝓝 (1/5)) := by
  obtain ⟨V, hV0, hV⟩ := rat_bdd
  set v : ℝ := 1/√2
  have hv0 : 0 < v := by positivity
  obtain ⟨C, hC⟩ := conv_tendsto.bddAbove_range
  have hC' (k) : conv k ≤ C := hC ⟨k, rfl⟩
  have hC0 : 0 ≤ C := (conv_nonneg 0).trans (hC' 0)
  let p (L : ℕ) : ℝ := (L:ℝ)^2 * cen L
  have hp0 (L) : 0 ≤ p L := mul_nonneg (sq_nonneg _) (cen_pos L).le
  let Q (n : ℕ) : ℝ := u n * (n:ℝ)^3
  have hQ {n : ℕ} (hn : 0 < n) : 0 < Q n := mul_pos (u_pos n) (by positivity)
  -- the sum of p
  have hP : Tendsto (fun n : ℕ => (∑ L ∈ range (n+1), p L) / Q n) atTop (𝓝 (2/5*√2)) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => (2/5*(1+(n:ℝ)⁻¹)^2 - 8/15*((n:ℝ)⁻¹+(n:ℝ)⁻¹^2) + 2/15*(n:ℝ)⁻¹^2) *
        (1 + 1/2*(n:ℝ)⁻¹) * (rat n)⁻¹) atTop (𝓝 ((2/5*(1+0)^2 - 8/15*(0+0^2) + 2/15*0^2) *
        (1 + 1/2*0) * v⁻¹)) := by
      refine Tendsto.mul (Tendsto.mul ?_ ?_) (rat_tendsto.inv₀ hv0.ne')
      · exact ((((h1.const_add 1).pow 2).const_mul _).sub ((h1.add (h1.pow 2)).const_mul _)).add
          ((h1.pow 2).const_mul _)
      · exact (h1.const_mul _).const_add 1
    have e : (2/5*(1+0)^2 - 8/15*(0+0^2) + 2/15*0^2) * (1 + 1/2*0) * v⁻¹ = 2/5*√2 := by
      simp [v]
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (0:ℝ) < n := by exact_mod_cast hn
    simp only [p, Q]
    rw [cen_sum, u_rat]
    have := cen_pos n
    have := rat_pos n
    field_simp
  -- errors
  let β (L : ℕ) : ℝ := |rat L - v|
  have hβ : Tendsto β atTop (𝓝 0) := by
    have := (rat_tendsto.sub_const v).abs
    rwa [sub_self, abs_zero] at this
  let γ (r : ℕ) : ℝ := |conv r - 1/2|
  have hγ : Tendsto γ atTop (𝓝 0) := by
    have := (conv_tendsto.sub_const (1/2)).abs
    rwa [sub_self, abs_zero] at this
  have hγB (r) : γ r ≤ C + 1/2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (conv_nonneg r), abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; linarith [hC' r]
  have hβB (r) : β r ≤ V + v := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (rat_pos r), abs_of_pos hv0]; linarith [hV r]
  have hR : Tendsto (fun n : ℕ => (n:ℝ)^2 / Q n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 3/√(n:ℝ)) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
    refine squeeze_zero' (Eventually.of_forall fun n => by
      have := u_pos n; simp only [Q]; positivity) ?_ h1
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (0:ℝ) < n := by exact_mod_cast hn
    have h2 := u_lower hn
    have h3 := Real.sqrt_pos.mpr h
    rw [div_le_div_iff₀ (hQ hn) h3]
    rw [div_le_iff₀ (by positivity)] at h2
    simp only [Q]
    have h4 : √(n:ℝ) * √(n:ℝ) = n := Real.mul_self_sqrt h.le
    calc (n:ℝ)^2 * √(n:ℝ) ≤ (n:ℝ)^2 * √(n:ℝ) * (u n * (3 * √(n:ℝ))) :=
          le_mul_of_one_le_right (by positivity) h2
      _ = 3 * (u n * (n:ℝ)^3) := by linear_combination (3 * (n:ℝ)^2 * u n) * h4
  -- a weighted average of a sequence with limit 0
  have small {K n : ℕ} (s : Finset ℕ) (hs : s ⊆ range (n+1)) (hc : s.card ≤ K) (B : ℝ) (hB : 0 ≤ B) :
      ∑ L ∈ s, p L * B ≤ K * B * (n:ℝ)^2 := by
    calc _ ≤ ∑ L ∈ s, (n:ℝ)^2 * B := by
          refine sum_le_sum fun L hL => ?_
          have h1 : (L:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp (hs hL))
          have : p L ≤ (n:ℝ)^2 * 1 := by
            simp only [p]
            exact mul_le_mul (by gcongr) (cen_le L) (cen_pos L).le (sq_nonneg _)
          rw [mul_one] at this
          gcongr
      _ = s.card * ((n:ℝ)^2 * B) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ K * ((n:ℝ)^2 * B) := by gcongr
      _ = _ := by ring
  have avg (g : ℕ → ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hg0 : ∀ n L, 0 ≤ g n L) (hg : ∀ n L, g n L ≤ B)
      (hlim : ∀ ε > 0, ∃ K : ℕ, ∀ n, ((range (n+1)).filter fun L => ¬ g n L ≤ ε).card ≤ K) :
      Tendsto (fun n : ℕ => (∑ L ∈ range (n+1), p L * g n L) / Q n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop']
    intro ε hε
    set D := 2/5*√2 + 1
    have hD : 0 < D := by positivity
    obtain ⟨K, hK⟩ := hlim (ε/(2*D)) (by positivity)
    have h1 := hR.const_mul (K*B)
    rw [mul_zero] at h1
    obtain ⟨N, hN⟩ := ((h1.eventually_lt_const (half_pos hε)).and
      ((hP.eventually_lt_const (lt_add_one _)).and (eventually_gt_atTop 0))).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨a1, a2, a3⟩ := hN n hn.le
    have hq := hQ a3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sum_nonneg fun L _ =>
      mul_nonneg (hp0 L) (hg0 n L)) hq.le)]
    have h2 : ∑ L ∈ range (n+1), p L * g n L ≤ ε/(2*D) * ∑ L ∈ range (n+1), p L + K*B*(n:ℝ)^2 := by
      calc _ ≤ ∑ L ∈ range (n+1), (ε/(2*D) * p L + if ¬ g n L ≤ ε/(2*D) then p L * B else 0) := by
            refine sum_le_sum fun L _ => ?_
            split_ifs with h
            · have := mul_le_mul_of_nonneg_left h (hp0 L); linarith
            · have := mul_le_mul_of_nonneg_left (hg n L) (hp0 L)
              have : 0 ≤ ε/(2*D) * p L := mul_nonneg (by positivity) (hp0 L)
              linarith
        _ ≤ _ := by
            rw [sum_add_distrib, ← mul_sum, ← sum_filter]
            gcongr
            exact small _ (filter_subset _ _) (hK n) B hB
    calc _ ≤ (ε/(2*D) * ∑ L ∈ range (n+1), p L + K*B*(n:ℝ)^2) / Q n := by gcongr
      _ = ε/(2*D) * ((∑ L ∈ range (n+1), p L)/Q n) + K*B*((n:ℝ)^2/Q n) := by ring
      _ < ε/(2*D) * D + ε/2 := by
          refine add_lt_add ?_ a1
          exact mul_lt_mul_of_pos_left a2 (by positivity)
      _ = ε := by field_simp; ring
  have a1 := avg (fun _ L => β L) (V+v) (by positivity) (fun _ _ => abs_nonneg _) (fun _ L => hβB L)
    fun ε hε => by
      obtain ⟨K, hK⟩ := (hβ.eventually_le_const hε).exists_forall_of_atTop
      refine ⟨K, fun n => ?_⟩
      refine (card_le_card (t := range K) fun L hL => ?_).trans_eq (card_range K)
      have h := (mem_filter.mp hL).2
      by_contra h'
      exact h (hK L (by simpa using h'))
  have a2 := avg (fun n L => γ (n-L)) (C+1/2) (by positivity) (fun _ _ => abs_nonneg _)
    (fun n L => hγB (n-L)) fun ε hε => by
      obtain ⟨K, hK⟩ := (hγ.eventually_le_const hε).exists_forall_of_atTop
      refine ⟨K, fun n => ?_⟩
      refine (card_le_card_of_injOn (fun L => n-L) (t := range K) (fun L hL => ?_) ?_).trans_eq
        (card_range K)
      · have h := (mem_filter.mp hL).2
        simp only [coe_range, Set.mem_Iio]
        by_contra h'
        exact h (hK (n-L) (by simpa using h'))
      · intro L hL L' hL' e
        have h1 := mem_range.mp (mem_filter.mp hL).1
        have h2 := mem_range.mp (mem_filter.mp hL').1
        simp only at e; omega
  -- all together
  have hmain : Tendsto (fun n : ℕ => (∑ L ∈ range (n+1), (L:ℝ)^2 * u L * conv (n-L)) / Q n) atTop
      (𝓝 (v/2 * (2/5*√2))) := by
    have h1 := hP.const_mul (v/2)
    have h2 := (a1.const_mul C).add (a2.const_mul v)
    simp only [mul_zero, add_zero] at h2
    have h3 : Tendsto (fun n : ℕ => (∑ L ∈ range (n+1), (L:ℝ)^2 * u L * conv (n-L)) / Q n -
        v/2 * ((∑ L ∈ range (n+1), p L) / Q n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hq := hQ hn
      have e : (∑ L ∈ range (n+1), (L:ℝ)^2 * u L * conv (n-L)) / Q n -
          v/2 * ((∑ L ∈ range (n+1), p L) / Q n) =
          (∑ L ∈ range (n+1), p L * ((rat L - v) * conv (n-L) + v * (conv (n-L) - 1/2))) / Q n := by
        rw [← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib]
        congr 1
        exact sum_congr rfl fun L _ => by rw [u_rat]; simp only [p]; ring
      rw [e, norm_div, Real.norm_of_nonneg hq.le, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
      gcongr
      refine (norm_sum_le _ _).trans ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun L _ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hp0 L), Real.norm_eq_abs]
      have h4 : |(rat L - v) * conv (n-L) + v * (conv (n-L) - 1/2)| ≤ β L * C + v * γ (n-L) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (conv_nonneg _), abs_of_pos hv0]
        gcongr
        exact hC' _
      calc _ ≤ p L * (β L * C + v * γ (n-L)) := mul_le_mul_of_nonneg_left h4 (hp0 L)
        _ = _ := by ring
    have := h3.add h1
    simpa using this
  have e : v/2 * (2/5*√2) = 1/5 := by
    simp only [v]
    have : √(2:ℝ) ≠ 0 := by positivity
    field_simp
  rw [e] at hmain
  refine hmain.congr fun n => ?_
  rw [cubes_eq, W_u n]
  simp only [Q]
  have := exp_pos (n:ℝ)
  rw [show u n * exp n * (n:ℝ)^3 = exp n * (u n * (n:ℝ)^3) by ring, mul_div_mul_left _ _ this.ne']

end OracleCount.WeakTrend
