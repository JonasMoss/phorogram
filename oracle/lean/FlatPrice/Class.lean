import FlatPrice.Main
import PrunedTree.ClassTree

/-! # A good tree with heavy intervals, for every density of a smoothness class

Take the tree of `Good.class_tree` and drop its intervals with mass below μ = 2K log n / n. What is left is a tree. Its
bias grows by the sum of b_I² over the intervals that are dropped. `light_level` bounds this sum on one level. Let
δ = 1/2 - b, and let I be of level j with mass at most μ. There are three bounds for the sum over these I.

* |b_I| ≤ 2^(j/2) μ, and there are at most 2^j intervals: the sum is at most (2^j μ)².
* By the same bound and ∑ |b_I|^p ≤ (D 2^(-jδ))^p it is at most (2^(j/2) μ)^(2-p) (D 2^(-jδ))^p.
* Without the mass it is at most (D 2^(-jδ))².

Use the first for 2^j ≤ μ^(-1/(1+α)), the third for 2^j ≥ μ^(-1/(1-b)), and the second between. The second is monotone in
j, and at the two ends it is μ^(2α/(1+α)) and μ^((1-2b)/(1-b)). The first of these is smaller than μ^(2α/(2α+1)). So each
level has at most D² μ^r, where r is the exponent of the class, and there are at most 5 log n levels. -/

open MeasureTheory Finset Filter
noncomputable section
namespace OracleCount.PrunedTree.Flat
open ClassRisk Good

variable {f : ℝ → ℝ} {α b p L D μ x K : ℝ} {n j k : ℕ}

/-- The exponent on the coarse levels. -/
theorem rate_coarse (hα : 0 < α) (hx : x ≤ 1/(1+α)) : Good.rate α b ≤ 2 - 2*x := by
  have h1 : 2*α/(2*α+1) ≤ 2*α/(1+α) := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have h2 : 2*α/(1+α) = 2 - 2*(1/(1+α)) := by field_simp; ring
  exact (min_le_left _ _).trans (by linarith)

/-- The exponent on the middle levels: a linear function of the level is at least its value at one of the ends. -/
theorem rate_middle (hα : 0 < α) (hp : 0 < p) (hb : b = 1/p - α) (hb1 : b < 1/2) (h1 : 1/(1+α) ≤ x) (h2 : x ≤ 1/(1-b)) :
    Good.rate α b ≤ x*(1/2-b)*p + (1-x/2)*(2-p) := by
  have hb2 : 0 < 1-b := by linarith
  have e : p*b = 1 - p*α := by rw [hb]; field_simp
  rcases le_total 0 (1-p*(1-b)) with hc | hc
  · have h3 := mul_le_mul_of_nonneg_right h2 hc
    have h4 : (1-2*b)/(1-b) = 2 - p - 1/(1-b)*(1-p*(1-b)) := by field_simp; ring
    exact (min_le_right _ _).trans (by rw [h4]; linarith)
  · have h3 := mul_le_mul_of_nonpos_right h1 hc
    have h4 : 2*α/(1+α) = 2 - p - 1/(1+α)*(1-p*(1-b)) := by
      rw [show 1-p*(1-b) = 2-p*(1+α) by linarith]; field_simp; ring
    have h5 : 2*α/(2*α+1) ≤ 2*α/(1+α) := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    exact (min_le_left _ _).trans (h5.trans (by rw [h4]; linarith))

/-- The exponent on the fine levels. -/
theorem rate_fine (hb1 : b < 1/2) (hx : 1/(1-b) ≤ x) : Good.rate α b ≤ x*(1/2-b)*2 := by
  have h1 := mul_le_mul_of_nonneg_right hx (show 0 ≤ 1-2*b by linarith)
  exact (min_le_right _ _).trans (by rw [div_eq_mul_one_div, mul_comm]; linarith)

/-- A coefficient is at most the mass over the root of the length. -/
theorem coef_le_mass (h0 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x) (hf : IntegrableOn f (Set.Ioc 0 1)) (hk : k < 2^j) :
    |coef f (j,k)| ≤ √(2^j) * mass f (j,k) := by
  have a1 := Good.mass_nonneg h0 (show 2*k < 2^(j+1) by rw [pow_succ]; omega)
  have a2 := Good.mass_nonneg h0 (show 2*k+1 < 2^(j+1) by rw [pow_succ]; omega)
  rw [coef, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mass_split hf hk]
  gcongr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The light intervals of one level.** -/
theorem light_level (hα : 0 < α) (hp : 0 < p) (hp2 : p ≤ 2) (hb : b = 1/p - α) (hb1 : b < 1/2) (hD : 1 ≤ D)
    (h : Small f p (1/2-b) D 0) (h0 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x) (hf : IntegrableOn f (Set.Ioc 0 1))
    (hμ : 0 < μ) (hμ1 : μ < 1) {R : Finset ℕ} (hR : R ⊆ range (2^j)) (hl : ∀ k ∈ R, mass f (j,k) ≤ μ) :
    ∑ k ∈ R, coef f (j,k)^2 ≤ D^2 * μ^(Good.rate α b) := by
  obtain ⟨κ, -, hκ⟩ := Good.scale hμ hμ1
  have hD0 : 0 < D := by linarith
  set x := j*κ with hx
  have e1 : (2:ℝ)^j = μ^(-x) := Good.scale_nat hκ j
  have e2 : √(2^j) * μ = μ^(1-x/2) := by
    rw [e1, Real.sqrt_eq_rpow, ← Real.rpow_mul hμ.le]
    nth_rewrite 2 [← Real.rpow_one μ]
    rw [← Real.rpow_add hμ]; congr 1; ring
  have e3 : D * (2:ℝ)^(-(j*(1/2-b))) = D * μ^(x*(1/2-b)) := by rw [hκ]; congr 2; rw [hx]; ring
  have hA (k) (hk : k ∈ R) : |coef f (j,k)| ≤ μ^(1-x/2) := by
    rw [← e2]
    exact (coef_le_mass h0 hf (mem_range.mp (hR hk))).trans (by gcongr; exact hl k hk)
  have hD2 : μ^(Good.rate α b) ≤ D^2 * μ^(Good.rate α b) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD)
  have mono {y : ℝ} (hy : Good.rate α b ≤ y) : μ^y ≤ μ^(Good.rate α b) := Real.rpow_le_rpow_of_exponent_ge hμ hμ1.le hy
  rcases le_total x (1/(1+α)) with h1 | h1
  · refine le_trans ?_ hD2
    calc _ ≤ ∑ _k ∈ R, (μ^(1-x/2))^2 := sum_le_sum fun k hk => by rw [← sq_abs]; gcongr; exact hA k hk
      _ = (#R:ℝ) * (μ^(1-x/2))^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2^j * (μ^(1-x/2))^2 := by
          gcongr
          have := card_le_card hR
          rw [card_range] at this; exact_mod_cast this
      _ = μ^(2-2*x) := by
          rw [e1, ← Real.rpow_mul_natCast hμ.le, ← Real.rpow_add hμ]; congr 1; push_cast; ring
      _ ≤ _ := mono (rate_coarse hα h1)
  set E := D * μ^(x*(1/2-b)) with hE
  have hE0 : 0 < E := by positivity
  have hS : ∑ k ∈ R, |coef f (j,k)|^p ≤ E^p := by
    have := h j
    rw [pow_zero, mul_one, e3] at this
    exact (sum_le_sum_of_subset_of_nonneg hR fun _ _ _ => by positivity).trans this
  have hB {A : ℝ} (hA0 : 0 < A) (hA : ∀ k ∈ R, |coef f (j,k)| ≤ A) : ∑ k ∈ R, coef f (j,k)^2 ≤ E^p * A^(2-p) := by
    calc _ ≤ ∑ k ∈ R, |coef f (j,k)|^p * A^(2-p) := sum_le_sum fun k hk => by
          have := rpow_le_mul (abs_nonneg _) (hA k hk) hp hp2
          rwa [Real.rpow_two, sq_abs] at this
      _ = (∑ k ∈ R, |coef f (j,k)|^p) * A^(2-p) := (sum_mul _ _ _).symm
      _ ≤ _ := by gcongr
  rcases le_total x (1/(1-b)) with h2 | h2
  · refine (hB (by positivity) hA).trans ?_
    rw [hE, Real.mul_rpow hD0.le (by positivity), ← Real.rpow_mul hμ.le, ← Real.rpow_mul hμ.le, mul_assoc,
      ← Real.rpow_add hμ]
    have h3 : D^p ≤ D^2 := by rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hD hp2
    exact mul_le_mul h3 (mono (rate_middle hα hp hb hb1 h1 h2)) (by positivity) (by positivity)
  · refine (hB hE0 fun k hk => ?_).trans ?_
    · refine (Real.rpow_le_rpow_iff (abs_nonneg _) hE0.le hp).mp (le_trans ?_ hS)
      exact single_le_sum (f := fun k => |coef f (j,k)|^p) (fun _ _ => by positivity) hk
    · rw [← Real.rpow_add hE0, show p + (2-p) = 2 by ring, Real.rpow_two, hE, mul_pow, ← Real.rpow_mul_natCast hμ.le]
      exact mul_le_mul_of_nonneg_left (mono (by push_cast; exact rate_fine hb1 h2)) (by positivity)

/-- **Over the class** every density has a tree whose intervals have mass at least 2K log n / n, and its cost with the
constant price has the exponent of the class. The constants depend only on α, p, L and K. -/
theorem class_flat (hα : 0 < α) (hp : 0 < p) (hp2 : p ≤ 2) (hL : 0 < L) (hb : b = 1/p - α) (hb0 : 0 < b)
    (hb1 : b < 1/2) (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ f, InClass α p L f →
      ∃ T, IsTree n T ∧ Massive K f n T ∧
        bias f T + ∑ i ∈ T, noise f n i ≤ C * Real.log n ^ k * (n:ℝ)^(-Good.rate α b) := by
  obtain ⟨C, hC, k, ht⟩ := class_tree hα hp hp2 hL hb hb0 hb1
  obtain ⟨D, hD, hs⟩ := class_small hα hp hL hb hb1
  refine ⟨C + 10*D^2*K, by positivity, k+2, ?_⟩
  have hz : Tendsto (fun n : ℕ => 2*K*(Real.log n/n)) atTop (nhds (2*K*0)) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul (2*K)
  filter_upwards [eventually_ge_atTop 3, hz.eventually_lt_const (show 2*K*0 < 1 by norm_num)] with n hn hμ1 f hf
  have hn0 : (0:ℝ) < n := by positivity
  have hl : 1 ≤ Real.log n := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.le_log_iff_exp_le hn0]; linarith [Real.exp_one_lt_d9]
  set l := Real.log n
  set μ := 2*K*(l/n) with hμ
  have hμ0 : 0 < μ := by positivity
  obtain ⟨T, hT, hc⟩ := ht n hn f hf
  have hint := class_int hf
  have hm (i) (hi : i ∈ T) : 0 ≤ mass f i := Good.mass_nonneg hf.nonneg (j := i.1) (k := i.2) (hT i hi).1.1
  have hmm (i : ℕ × ℕ) : 2*(K*l) ≤ n*mass f i ↔ μ ≤ mass f i := by
    rw [hμ, ← mul_div_assoc, div_le_iff₀' hn0, mul_assoc]
  refine ⟨{i ∈ T | μ ≤ mass f i}, fun i hi => ?_, fun i hi => (hmm i).mpr (mem_filter.mp hi).2, ?_⟩
  · obtain ⟨hi, h1⟩ := mem_filter.mp hi
    refine ⟨(hT i hi).1, fun h3 => mem_filter.mpr ⟨(hT i hi).2 h3, h1.trans ?_⟩⟩
    have hp3 := (hT _ ((hT i hi).2 h3)).1.1
    have a1 := Good.mass_nonneg hf.nonneg (Inside.low hp3)
    have a2 := Good.mass_nonneg hf.nonneg (Inside.high hp3)
    have a3 : mass f (i.1-1, i.2/2) = mass f (low (i.1-1, i.2/2)) + mass f (high (i.1-1, i.2/2)) := mass_split hint hp3
    rcases parent h3 with e | e
    · calc mass f i = mass f (low (i.1-1, i.2/2)) := congrArg _ e
        _ ≤ _ := by rw [a3]; exact le_add_of_nonneg_right a2
    · calc mass f i = mass f (high (i.1-1, i.2/2)) := congrArg _ e
        _ ≤ _ := by rw [a3]; exact le_add_of_nonneg_left a1
  -- the intervals that are dropped
  set J := Nat.log 2 (n^2) + 1 with hJ
  have hlight : ∑ i ∈ T with ¬ μ ≤ mass f i, coef f i^2 ≤ 5*l*(D^2*μ^(Good.rate α b)) := by
    classical
    calc _ = ∑ j ∈ range J, ∑ i ∈ T with ¬ μ ≤ mass f i ∧ i.1 = j, coef f i^2 := by
          rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := range J) fun i hi => ?_]
          · simp only [filter_filter]
          · have := (hT i (mem_filter.mp hi).1).1.2
            exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) this))
      _ ≤ ∑ j ∈ range J, D^2*μ^(Good.rate α b) := by
          refine sum_le_sum fun j _ => ?_
          have h1 := light_level hα hp hp2 hb hb1 hD (hs f hf) hf.nonneg hint hμ0 hμ1 (j := j)
            (R := {k ∈ range (2^j) | mass f (j,k) ≤ μ}) (filter_subset _ _) fun k hk => (mem_filter.mp hk).2
          refine le_trans ?_ h1
          rw [← sum_image (s := {k ∈ range (2^j) | mass f (j,k) ≤ μ}) (g := Prod.mk j) (f := fun i => coef f i^2)
            fun a _ b _ hab => (Prod.mk.inj hab).2]
          refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => sq_nonneg _
          obtain ⟨hiT, h2, h3⟩ := mem_filter.mp hi
          obtain ⟨a, c⟩ := i
          obtain rfl : a = j := h3
          exact mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_range.mpr (hT _ hiT).1.1, (not_le.mp h2).le⟩, rfl⟩
      _ = J*(D^2*μ^(Good.rate α b)) := by simp
      _ ≤ _ := by gcongr; exact levels_le (by omega)
  have hr0 := rate_nonneg hα hb0 hb1
  have hr1 := rate_le_one (α := α) hb0 hb1
  have hpow : μ^(Good.rate α b) ≤ 2*K*l*(n:ℝ)^(-Good.rate α b) := by
    rw [hμ, ← mul_div_assoc, Real.div_rpow (by positivity) hn0.le, Real.rpow_neg hn0.le, div_eq_mul_inv]
    gcongr
    nth_rewrite 2 [← Real.rpow_one (2*K*l)]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) hr1
  have hnoise : ∑ i ∈ T with μ ≤ mass f i, noise f n i ≤ ∑ i ∈ T, price f n i := by
    have a1 (i) (hi : i ∈ T) : noise f n i ≤ price f n i := by
      have h2 := hm i hi
      have h3 : mass f i/n ≤ mass f i*l/n := by gcongr; exact le_mul_of_one_le_right h2 hl
      have h4 : 0 ≤ l^2/(n:ℝ)^2 := by positivity
      rw [noise, price, mul_div_assoc]
      gcongr; linarith
    have a2 (i) (hi : i ∈ T) : 0 ≤ noise f n i := by have := hm i hi; unfold noise; positivity
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => a2 i hi).trans (sum_le_sum a1)
  have e1 := sum_filter_add_sum_filter_not T (fun i => μ ≤ mass f i) fun i => coef f i^2
  have e2 : bias f {i ∈ T | μ ≤ mass f i} = bias f T + ∑ i ∈ T with ¬ μ ≤ mass f i, coef f i^2 := by
    simp only [bias]; linarith
  have hN : 0 < (n:ℝ)^(-Good.rate α b) := by positivity
  have hl0 : 0 < l := by linarith
  calc _ ≤ cost f n T + 5*l*(D^2*μ^(Good.rate α b)) := by rw [e2, cost]; linarith
    _ ≤ C*l^k*(n:ℝ)^(-Good.rate α b) + 5*l*(D^2*(2*K*l*(n:ℝ)^(-Good.rate α b))) := by gcongr; exact hc
    _ = (C*l^k + 10*D^2*K*l^2)*(n:ℝ)^(-Good.rate α b) := by ring
    _ ≤ (C*l^(k+2) + 10*D^2*K*l^(k+2))*(n:ℝ)^(-Good.rate α b) := by gcongr <;> omega
    _ = _ := by ring

end OracleCount.PrunedTree.Flat
