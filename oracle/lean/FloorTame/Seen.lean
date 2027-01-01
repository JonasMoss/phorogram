import FloorTame.Main
import FlatPrice.Grow

/-! # What the floor on the mass can cost, for a tame density

Let s = log n / n. `peak f s` is the most of ∫f² that a set A of mass s can hold. By `peak_cost` it is at most
6 cost(T) + 2s for every density f and every tree T, with the price of the pruned tree. Let g have the averages of f on the
leaves of T. Then f² ≤ 2(f-g)² + 2gf, and a leaf that is not [0,1] has at most twice the height of the interval of which
it is a half. So s g ≤ s + 2 ∑ price, and ∫_A gf ≤ s sup g.

For tame f there is a tree with cost at most C (log n)^(2/3) Mₙ. So `peak f s` is no more than that, `peak_log`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.PrunedTree.FloorTame
open TameRisk (L2Dens)
open SquareRisk.Lower (cut)
open TameRate (M Places)
open GeneralPilot (unitVol)

variable {f : ℝ → ℝ} {n : ℕ} {T : Finset (ℕ × ℕ)} {q : ℕ × ℕ}

theorem price_nonneg (h : L2Dens f) (hT : IsTree n T) {i : ℕ × ℕ} (hi : i ∈ T) : 0 ≤ price f n i := by
  have h1 := mass_nonneg (fun x _ => h.nonneg x) (hT i hi).1.1
  have h2 := Real.log_natCast_nonneg n
  unfold price; positivity

/-- The height at a leaf. -/
theorem leaf_height (h : L2Dens f) (hT : IsTree n T) (hq : q ∈ leaves T) :
    Real.log n/n * (2^q.1 * mass f q) ≤ Real.log n/n + 2 * ∑ i ∈ T, price f n i := by
  have hs : 0 ≤ Real.log n/n := div_nonneg (Real.log_natCast_nonneg n) n.cast_nonneg
  have h0 : 0 ≤ ∑ i ∈ T, price f n i := Finset.sum_nonneg fun i hi => price_nonneg h hT hi
  rcases Flat.leaf_up hq with rfl | ⟨hi, hq2⟩
  · rw [mass_top h.mass]; simpa using h0
  set i := Flat.up q
  have h1 := mass_adds h.int_one i (hT i hi).1.1
  have h2 := mass_nonneg (fun x _ => h.nonneg x) (Inside.low (hT i hi).1.1)
  have h3 := mass_nonneg (fun x _ => h.nonneg x) (Inside.high (hT i hi).1.1)
  have h4 : mass f q ≤ mass f i := by rcases hq2 with e | e <;> rw [e] <;> linarith
  have h5 : (2:ℝ)^q.1 = 2 * 2^i.1 := by rcases hq2 with e | e <;> rw [e] <;> exact pow_succ' _ _
  have h6 := Finset.single_le_sum (fun i hi => price_nonneg h hT hi) hi
  have h7 : 0 ≤ (Real.log n/n)^2 * 2^i.1 := by positivity
  rw [show i = (i.1, i.2) from rfl, Good.price_eq] at h6
  calc _ ≤ Real.log n/n * (2 * 2^i.1 * mass f i) := by rw [h5]; gcongr
    _ = 2*(Real.log n/n * (2^i.1 * mass f i)) := by ring
    _ ≤ _ := by linarith

/-- **For every density and every tree**: a set of mass log n / n holds at most 6 cost(T) + 2 log n / n of ∫f². -/
theorem peak_cost (h : L2Dens f) (hn : 2 ≤ n) (hT : IsTree n T) :
    peak f (Real.log n/n) ≤ 6*cost f n T + 2*(Real.log n/n) := by
  have hs := (Good.rate_facts hn).2.1
  set s := Real.log n/n
  set P := ∑ i ∈ T, price f n i with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i hi => price_nonneg h hT hi
  have hb := hT.bias_nonneg h.two h.mass
  set g := step T (mass f) with hg
  have hgH (x : ℝ) : g x ≤ (s + 2*P)/s := by
    rw [hg, step]
    calc _ ≤ ∑ i ∈ leaves T, (s + 2*P)/s * (Ico (bin i).1 (bin i).2).indicator (fun _ => (1:ℝ)) x := by
          refine Finset.sum_le_sum fun i hi => ?_
          by_cases hx : x ∈ Ico (bin i).1 (bin i).2
          · rw [indicator_of_mem hx, indicator_of_mem hx, mul_one, le_div_iff₀' hs]; exact leaf_height h hT hi
          · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
      _ = (s + 2*P)/s * (Ico 0 1).indicator (fun _ => 1) x := by rw [← Finset.mul_sum, hT.cover]
      _ ≤ (s + 2*P)/s * 1 := by
          gcongr; exact indicator_le_self' (fun _ _ => zero_le_one) x
      _ = _ := mul_one _
  have hg2 : MemLp g 2 unitVol := memLp_finsetSum _ fun i _ =>
    (memLp_const _).indicator measurableSet_Ico.nullMeasurableSet
  have hi1 : IntegrableOn (fun x => (g x - f x)^2) (Ioc 0 1) := (hg2.sub h.two).integrable_sq
  refine peak_le hs.le fun A hA hm h1 => ?_
  have i1 := (hi1.mono_set hA).const_mul 2
  have i2 := (h.int_one.mono_set hA).const_mul (2*((s + 2*P)/s))
  have a1 : ∫ x in A, (g x - f x)^2 ≤ bias f T := by
    rw [← hT.bias_eq h.two h.mass, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set hi1 (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ hA)
  have a2 : (s + 2*P)/s * ∫ x in A, f x ≤ s + 2*P := by
    calc _ ≤ (s + 2*P)/s * s := by gcongr
      _ = _ := div_mul_cancel₀ _ hs.ne'
  calc ∫ x in A, f x ^ 2 ≤ ∫ x in A, (2*(g x - f x)^2 + 2*((s + 2*P)/s) * f x) := by
        refine setIntegral_mono_on (h.int_two.mono_set hA) (i1.add i2) hm fun x _ => ?_
        have b1 := mul_le_mul_of_nonneg_right (hgH x) (h.nonneg x)
        nlinarith [sq_nonneg (f x - g x), sq_nonneg (g x)]
    _ = 2*(∫ x in A, (g x - f x)^2) + 2*((s + 2*P)/s) * ∫ x in A, f x := by
        rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
    _ ≤ 2*bias f T + 2*(s + 2*P) := by rw [mul_assoc 2]; linarith
    _ ≤ _ := by rw [cost]; linarith

/-- **For a tame density** the floor costs at most a factor (log n)^(2/3) against the best bins. -/
theorem peak_log (h : L2Dens f) {E : Finset ℝ} (hP : Places (cut f) E) (hM : 0 < M f 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, peak f (Real.log n/n) ≤ C * Real.log n^(2/3:ℝ) * M f n := by
  have hS := TameRisk.Infinite.cut_sDens h
  obtain ⟨K, hK, hb⟩ := Good.place_tree (Survey.cut_l2 h) hS hP
  have hst : Tendsto (fun n : ℕ => Real.log n/n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨log_div_zero, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (Good.rate_facts hn).2.1
  refine ⟨6*(K*(1/M f 1 + 2)) + 2/M f 1, by positivity, ?_⟩
  filter_upwards [hst.eventually hb, Survey.few_tendsto.eventually_ge_atTop 1, eventually_ge_atTop 3] with n hc hm hn
  have hl := Survey.one_le_log hn
  have hl0 : 0 < Real.log n := by linarith
  have hn0 : (0:ℝ) < n := by positivity
  set m := ⌊(n:ℝ)/Real.log n⌋₊
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (0:ℝ) < m := by linarith
  have h1 : (m:ℝ) * Real.log n ≤ n := (le_div_iff₀ hl0).mp (Nat.floor_le (by positivity))
  have h2 : (n:ℝ)/m ≤ 2 * Real.log n := by
    have h3 := Nat.lt_floor_add_one ((n:ℝ)/Real.log n)
    rw [div_lt_iff₀ hl0] at h3
    rw [div_le_iff₀ hm']
    change (n:ℝ) < (m+1)*Real.log n at h3
    nlinarith
  have hmn : m ≤ n := by
    have : (m:ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  obtain ⟨T, hT, hcost⟩ := hc n m hn hm le_rfl (by rw [div_le_div_iff₀ hn0 hm']; linarith)
  rw [Survey.cost_cut hT, TameRate.M_cut] at hcost
  have hMn : 0 ≤ M f n := by rw [← TameRate.M_cut]; exact TameRate.low_int_nonneg hS n zero_le_one
  set l := Real.log n^(2/3:ℝ) with hL
  have h6 : M f m ≤ 2*(l*M f n) := by
    refine (TameRate.M_le h hm hmn).trans ?_
    have a2 : (2:ℝ)^(2/3:ℝ) ≤ 2 := by
      calc _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc _ ≤ (2*Real.log n)^(2/3:ℝ)*M f n := by gcongr
      _ = 2^(2/3:ℝ)*l*M f n := by rw [Real.mul_rpow (by norm_num) hl0.le]
      _ ≤ 2*l*M f n := by gcongr
      _ = _ := mul_assoc _ _ _
  have h7 : (Real.log n/n)^(2/3:ℝ) ≤ 1/M f 1*(l*M f n) := by
    have a1 := TameRate.M_ge hS (by omega : 0 < n)
    rw [TameRate.M_cut, TameRate.M_cut] at a1
    rw [Real.div_rpow hl0.le hn0.le, div_eq_mul_inv, ← Real.rpow_neg hn0.le, one_div, ← div_eq_inv_mul,
      le_div_iff₀ hM, mul_assoc]
    gcongr
  have h8 : Real.log n/n ≤ (Real.log n/n)^(2/3:ℝ) := by
    obtain ⟨-, a1, a2, -⟩ := Good.rate_facts (show 2 ≤ n by omega)
    nth_rewrite 1 [← Real.rpow_one (Real.log n/n)]
    exact Real.rpow_le_rpow_of_exponent_ge a1 a2 (by norm_num)
  calc _ ≤ 6*cost f n T + 2*(Real.log n/n) := peak_cost h (by omega) hT
    _ ≤ 6*(K*(1/M f 1*(l*M f n) + 2*(l*M f n))) + 2*(1/M f 1*(l*M f n)) := by
        have := hcost.trans (show _ ≤ K*(1/M f 1*(l*M f n) + 2*(l*M f n)) by gcongr)
        linarith
    _ = _ := by ring

end OracleCount.PrunedTree.FloorTame
