module

public import RegularSecond.Select.Risk
public import RegularSecond.Upper.Core

/-! # The lower tail of the loss for all numbers of bins up to Bn

Squares of Poisson counts are bounded below, so `node_tail` has a Gaussian tail for each number of
bins, and a union bound over all of them suffices. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise
open Upper

variable {f f' : ℝ → ℝ}

theorem quadPart_loss (hf : UnitDensity f f') {n m : ℕ} (hm : 0 < m) (X : Fin n → ℝ) :
    -quadPart 0 lossWeights f m X ≤ m / n ^ 2 *
      coreShort (dlaw f) n (Finset.range m) (fun j : ℕ => cell (1 / m) 0 j) (fun _ => 1)
        (draw n X) := by
  have hh : (0:ℝ) < 1 / m := by positivity
  rw [quadPart, lagTotal_loss]
  simp only [zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, sub_zero,
    one_mul, ← mul_neg, coreShort]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [short, ← count_eq hh, xi, show (dlaw f).real (cell (1 / m) 0 j) = pr f m j from
    hf.law_real (measurableSet_cell _ _ _)]
  nlinarith [mul_nonneg (n.cast_nonneg : (0:ℝ) ≤ n) (sq_nonneg (pr f m j))]

/-- One number of bins. -/
theorem loss_tail_one (hf : UnitDensity f f') : ∃ K : ℝ, 1 ≤ K ∧ ∃ F : ℝ, 1 ≤ F ∧
    ∀ {n m : ℕ}, 0 < n → 0 < m → ∀ t : ℝ, 0 ≤ t →
    sampleLaw f n {X | m / n ^ 2 * t < -quadPart 0 lossWeights f m X} ≤
      ENNReal.ofReal (K * √n * exp (-(t ^ 2 / (2 * (6 * F * n ^ 2 / m + 2 * n))))) := by
  obtain ⟨F, hF, hb⟩ := hf.bounded
  have hp : IsProbabilityMeasure (dlaw f) := hf.isProbability
  obtain ⟨K, hK, h⟩ := node_tail (dlaw f)
  refine ⟨K, hK, F, hF, fun {n m} hn hm t ht => ?_⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : (0:ℝ) < 1 / m := by positivity
  have hpr (j : ℕ) : (dlaw f).real (cell (1 / m) 0 j) = pr f m j :=
    hf.law_real (measurableSet_cell _ _ _)
  have hs : ∑ j ∈ Finset.range m, (1:ℝ) ^ 2 * (6 * (n * (dlaw f).real (cell (1 / m) 0 (j:ℕ))) ^ 2 +
      2 * (n * (dlaw f).real (cell (1 / m) 0 (j:ℕ)))) ≤ 6 * F * n ^ 2 / m + 2 * n := by
    have h1 : ∀ j ∈ Finset.range m, (1:ℝ) ^ 2 * (6 * (n * (dlaw f).real (cell (1 / m) 0 (j:ℕ))) ^ 2 +
        2 * (n * (dlaw f).real (cell (1 / m) 0 (j:ℕ)))) ≤
        (6 * F * n ^ 2 / m + 2 * n) * pr f m j := fun j _ => by
      rw [hpr]
      have a1 := hf.pr_nonneg m j
      have a2 := mul_le_mul_of_nonneg_right (hf.pr_le hm hb j) a1
      calc _ = 6 * n ^ 2 * (pr f m j * pr f m j) + 2 * n * pr f m j := by ring
        _ ≤ 6 * n ^ 2 * (F / m * pr f m j) + 2 * n * pr f m j := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, hf.sum_pr hm, mul_one]
  have hq := h (ι := ℕ) (J := Finset.range m) (C := fun j : ℕ => cell (1 / m) 0 j) (O := ∅)
    (w := fun _ => 1) hn (fun j => measurableSet_cell _ _ _) .empty
    (fun i _ j _ hij => ucell_disjoint hm hij) (fun _ => zero_le_one) (by positivity) hs ht
  have := hf.isProbability_sample n
  have h2 : sampleLaw f n {X | m / n ^ 2 * t < -quadPart 0 lossWeights f m X} ≤ sampleLaw f n
      {x : Fin n → ℝ | t ≤ coreShort (dlaw f) n (Finset.range m) (fun j : ℕ => cell (1 / m) 0 j)
        (fun _ => 1) (draw n x) ∨ 3 ≤ countIn ∅ (draw n x)} := by
    refine measure_mono fun X hX => .inl ?_
    exact (lt_of_mul_lt_mul_left (hX.out.trans_le (quadPart_loss hf hm X)) (by positivity)).le
  refine h2.trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (hq.2.trans_eq ?_)
  simp

theorem lossTail (hf : UnitDensity f f') : LossTail f := by
  intro c hc B hB
  obtain ⟨K, hK, F, hF, h⟩ := loss_tail_one hf
  set D := 6 * F + 2 * B
  have hD : 0 < D := by positivity
  refine ⟨√(6 * D) + K * B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < log n := log_pos (by exact_mod_cast hn2)
  have hsub : {X : Fin n → ℝ | ∃ m : ℕ, c * (n:ℝ) ^ (1 / 3 : ℝ) ≤ m ∧ (m:ℝ) ≤ B * n ∧
      (√(6 * D) + K * B) * √(m * log n) / n < -quadPart 0 lossWeights f m X} ⊆
      ⋃ m ∈ Finset.Icc 1 ⌊B * n⌋₊,
        {X | m / n ^ 2 * √(6 * D * n ^ 2 / m * log n) < -quadPart 0 lossWeights f m X} := by
    rintro X ⟨m, h1, h2, h3⟩
    have hm' : (0:ℝ) < m := (by positivity : (0:ℝ) < c * (n:ℝ) ^ (1 / 3 : ℝ)).trans_le h1
    have hm : 0 < m := by exact_mod_cast hm'
    refine mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm, Nat.le_floor h2⟩, lt_of_le_of_lt ?_ h3⟩
    have e : m / n ^ 2 * √(6 * D * n ^ 2 / m * log n) = √(6 * D) * √(m * log n) / n := by
      rw [show 6 * D * n ^ 2 / m * log n = (6 * D) * (m * log n) * (n / m) ^ 2 by field_simp,
        sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_sq (by positivity)]
      field_simp
    rw [e]
    gcongr
    linarith [mul_pos (zero_lt_one.trans_le hK) hB]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have h4 : ∀ m ∈ Finset.Icc 1 ⌊B * n⌋₊, sampleLaw f n
      {X | m / n ^ 2 * √(6 * D * n ^ 2 / m * log n) < -quadPart 0 lossWeights f m X} ≤
      ENNReal.ofReal (K / (n:ℝ) ^ 2) := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    have h2 : (m:ℝ) ≤ B * n := (Nat.le_floor_iff (by positivity)).mp h2
    have hm' : (0:ℝ) < m := by exact_mod_cast h1
    refine (h hn h1 _ (sqrt_nonneg _)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [sq_sqrt (by positivity)]
    have h5 : 6 * F * n ^ 2 / m + 2 * n ≤ D * n ^ 2 / m := by
      rw [div_add' _ _ _ hm'.ne']
      gcongr
      simp only [D]
      nlinarith
    have h6 : 3 * log n ≤ 6 * D * n ^ 2 / m * log n / (2 * (6 * F * n ^ 2 / m + 2 * n)) := by
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ 3 * log n * (2 * (D * n ^ 2 / m)) := by gcongr
        _ = _ := by ring
    have h7 : exp (-(6 * D * n ^ 2 / m * log n / (2 * (6 * F * n ^ 2 / m + 2 * n)))) ≤
        ((n:ℝ) ^ 3)⁻¹ := by
      refine (exp_le_exp.mpr (neg_le_neg h6)).trans_eq ?_
      rw [exp_neg, show 3 * log n = log ((n:ℝ) ^ 3) by rw [log_pow]; norm_num, exp_log (by positivity)]
    have h8 : √(n:ℝ) ≤ n := by rw [sqrt_le_left hn'.le]; nlinarith
    calc _ ≤ K * n * ((n:ℝ) ^ 3)⁻¹ := by gcongr
      _ = _ := by field_simp
  refine (Finset.sum_le_sum h4).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ B * n * (K / (n:ℝ) ^ 2) := by gcongr; exact Nat.floor_le (by positivity)
    _ = K * B / n := by field_simp
    _ ≤ _ := by gcongr; linarith [sqrt_nonneg (6 * D)]

end OracleCount.RegularSecond.Noise
