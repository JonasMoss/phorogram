module

public import TameBins.EdgeRowVar
public import TameBins.EdgePole
public import TameBins.NormalGrid
import Mathlib.Tactic

/-!
# The sum over the cells next to the tip

`tip_sum`: the cells between the tip of the row and the first good one have few bins, `o(√n)` in `L²`.
The cell at distance `k` from the tip has at most the mass `C (1 + λ) 2^(k/8)`, with `λ` at the tip
of the order of `log² n`, and at most the mass `n`. It occurs in the sum with a probability of the
order of `exp (-c √k)`. So its share of `n` tends to 0 for each `k`, and the sum converges by a
common bound. `count_sq` is the second moment of the number of observations beyond the tip, and
`tip_bound` is the sum of both.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge.Err
open OracleCount (Batch draw poissonSample countIn measurable_countIn countIn_law)
open OracleCount.CLT (countField countField_le countIn_field)
open Cells (clear clear_eq bad_meas rate_summable term_sq double_sum sum_dist)

variable {f : ℝ → ℝ} {I : Set ℝ} {n N : ℕ} {y : ℕ → ℝ} {S : ℕ → Set Batch} {M : ℕ → Batch → ℝ}
  {B C c δ : ℝ} {i j : ℕ}

/-! ### The cells -/

/-- The bins of the cells between `y i` and the first good one. -/
def tipSum (S : ℕ → Set Batch) (M : ℕ → Batch → ℝ) (N i : ℕ) (w : Batch) : ℝ :=
  ∑ j ∈ Finset.range N, (clear S i j).indicator (fun w => M j w + 1) w

/-- A bound for the mass of the cell at distance `k`, if `λ ≤ L` at the tip. -/
def cellMass (C L : ℝ) (n k : ℕ) : ℝ := min (1 + n) (1 + C * (1 + L) * 2 ^ ((k : ℝ) / 8))

theorem cellMass_pos (hC : 0 ≤ C) {L : ℝ} (hL : 0 ≤ L) (n k : ℕ) : 0 ≤ cellMass C L n k :=
  le_min (by positivity) (by positivity)

/-- The sum of the bounds, as a part of `n`. -/
theorem cellMass_sum (hC : 0 < C) (hc : 0 < c) {L : ℕ → ℝ} (h0 : ∀ n, 0 ≤ L n)
    (hL : Tendsto (fun n => L n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∑' k, cellMass C (L n) n k * Cells.rate c k / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  rw [show (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) by simp]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => 2 * Cells.rate c k)
    ((rate_summable hc).mul_left 2) (fun k => ?_) ?_
  · have h2 : Tendsto (fun n : ℕ => (1 / (n : ℝ) + C * (1 / n + L n / n) * 2 ^ ((k : ℝ) / 8)) *
        Cells.rate c k) atTop (𝓝 0) := by
      simpa using ((h1.add (((h1.add hL).const_mul C).mul_const (2 ^ ((k : ℝ) / 8)))).mul_const
        (Cells.rate c k))
    refine squeeze_zero (fun n => ?_) (fun n => ?_) h2
    · have := cellMass_pos hC.le (h0 n) n k
      have : 0 ≤ Cells.rate c k := (Real.exp_pos _).le
      positivity
    · have : 0 ≤ Cells.rate c k := (Real.exp_pos _).le
      calc _ ≤ (1 + C * (1 + L n) * 2 ^ ((k : ℝ) / 8)) * Cells.rate c k / n := by
            gcongr; exact min_le_right _ _
        _ = _ := by ring
  · filter_upwards [eventually_ge_atTop 1] with n hn k
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : 0 ≤ Cells.rate c k := (Real.exp_pos _).le
    have h4 := cellMass_pos hC.le (h0 n) n k
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
    calc _ ≤ (1 + n) * Cells.rate c k := by gcongr; exact min_le_left _ _
      _ ≤ _ := by nlinarith

/-- **The cells next to the tip have few bins.** -/
theorem tip_sum (hC : 0 < C) (hc : 0 < c) {L : ℕ → ℝ} (h0 : ∀ n, 0 ≤ L n)
    (hL : Tendsto (fun n => L n / n) atTop (𝓝 0)) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop,
    ∀ (f : ℝ → ℝ) (I : Set ℝ) (N : ℕ) (y : ℕ → ℝ) (S : ℕ → Set Batch) (M : ℕ → Batch → ℝ) (i : ℕ),
      Density f → Row f n I C c N y S M →
      (i = 0 ∧ lam f n (y 0) ≤ L n ∨ i = N ∧ lam f n (y N) ≤ L n) →
        MemLp (tipSum S M N i) 2 (poissonSample (law f) n) ∧
          ∫ w, tipSum S M N i w ^ 2 ∂poissonSample (law f) n ≤ δ * n := by
  set A : ℝ := (4 * (C + 1)) ^ (2 / 3 : ℝ) * C ^ (1 / 3 : ℝ)
  set Q : ℝ := ∑' k, Cells.rate (c / 2) k
  have hA : 0 < A := by positivity
  have hr (k) : 0 < Cells.rate c k := Real.exp_pos _
  have hr2 (k) : Cells.rate c k = Cells.rate (c / 2) k ^ 2 := by
    rw [Cells.rate, Cells.rate, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hlim := (cellMass_sum hC hc h0 hL).const_mul (4 * Q ^ 2 * (A * 2))
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_le_const hδ, eventually_gt_atTop 0] with n hsum hn
    f I N y S M i hf hR hi
  have := hf.prob
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hiN : i ≤ N := by rcases hi with h | h <;> omega
  have hpos : ∀ j ≤ N, 0 < y j := by
    intro j
    induction j with
    | zero => exact fun _ => hR.pos
    | succ j ih => intro hj; linarith [ih (by omega), hR.step j hj]
  have hy (j) (hj : j < N) : y j < y (j + 1) := by linarith [hpos j hj.le, hR.step j hj]
  set a : ℕ → ℝ := fun j => 1 + (mass f n (y (j + 1)) - mass f n (y j))
  have ha (j) (hj : j < N) : 1 ≤ a j := by
    have := mass_mono hf n (hy j hj).le
    simp only [a]; linarith
  have ha2 (j) (hj : j < N) : a j ≤ cellMass C (L n) n (Cells.dist i j) := by
    refine le_min ?_ ?_
    · have h1 : (n : ℝ) * (law f).real (Icc (y j) (y (j + 1))) ≤ n * 1 := by
        gcongr; exact measureReal_le_one
      rw [mass_real hf n (hy j hj).le] at h1
      simp only [a]; linarith
    · have hg := hR.grows j hj
      simp only [a]
      rcases hi with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rw [show Cells.dist 0 j = j by unfold Cells.dist; omega]
        have : C * (1 + lam f n (y 0)) * 2 ^ ((j : ℝ) / 8) ≤ C * (1 + L n) * 2 ^ ((j : ℝ) / 8) := by
          gcongr
        linarith [hg.1]
      · rw [show Cells.dist i j = i - 1 - j by unfold Cells.dist; omega]
        have : C * (1 + lam f n (y i)) * 2 ^ (((i - 1 - j : ℕ) : ℝ) / 8) ≤
            C * (1 + L n) * 2 ^ (((i - 1 - j : ℕ) : ℝ) / 8) := by gcongr
        linarith [hg.2]
  have hZ (j) (hj : j < N) := term_sq (i := i) hC
    (fun k hk => countField_le _ _ (hR.event k hk)) hR.run (hR.size j hj).nonneg (hR.size j hj).memLp
    (ha j hj) (hR.size j hj).cube hiN hj
  refine ⟨memLp_finsetSum _ fun j hj => (hZ j (Finset.mem_range.1 hj)).1, ?_⟩
  have h1 := double_sum (P := poissonSample (law f) n) (q := Cells.rate (c / 2))
    (fun k => Real.exp_pos _) (rate_summable (by positivity)) (N := N)
    (a := fun j => A * a j * Cells.rate c (Cells.dist i j))
    (fun j hj => by have := ha j hj; have := hr (Cells.dist i j); positivity)
    (Z := fun i j => (clear S i j).indicator fun w => M j w + 1) {i}
    (fun k hk j hj => by rw [Finset.mem_singleton.1 hk]; exact (hZ j hj).1)
    fun k hk j hj => by
      rw [Finset.mem_singleton.1 hk]
      refine (hZ j hj).2.trans (le_of_eq ?_)
      rw [← hr2]; ring
  rw [Finset.sum_singleton] at h1
  have hs : Summable fun k => cellMass C (L n) n k * Cells.rate c k := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (cellMass_pos hC.le (h0 n) n k) (hr k).le)
      (fun k => ?_) ((rate_summable hc).mul_left (1 + (n : ℝ)))
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hr k).le
  have h2 := (sum_dist (fun k => mul_nonneg (cellMass_pos hC.le (h0 n) n k) (hr k).le) hs
    (Finset.range N) i).1
  have h3 : ∑ j ∈ Finset.range N, A * a j * Cells.rate c (Cells.dist i j) ≤
      A * (2 * ∑' k, cellMass C (L n) n k * Cells.rate c k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hA.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [mul_assoc]
    have := ha2 j (Finset.mem_range.1 hj)
    have := (hr (Cells.dist i j)).le
    gcongr
  rw [tsum_div_const] at hsum
  refine h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_)
  rw [← mul_div_assoc, div_le_iff₀ hn'] at hsum
  change 4 * Q ^ 2 * _ ≤ _
  linarith

/-! ### The observations beyond the tip -/

theorem count_sq (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A)
    {R : ℝ} (hR : n * μ.real A ≤ R) : MemLp (fun w => (countIn A w : ℝ)) 2 (poissonSample μ n) ∧
      ∫ w, (countIn A w : ℝ) ^ 2 ∂poissonSample μ n ≤ R + R ^ 2 := by
  set r : ℝ≥0 := (n : ℝ≥0) * (μ A).toNNReal
  have hr : (r : ℝ) ≤ R := by
    simpa [r, Measure.real, ENNReal.coe_toNNReal_eq_toReal] using hR
  obtain ⟨i1, i2, e1, e2⟩ := OracleCount.poisson_centered r
  have hsq : (fun k : ℕ => (k : ℝ) ^ 2) = fun k : ℕ => ((k : ℝ) - r) ^ 2 + 2 * r * ((k : ℝ) - r) +
      (r : ℝ) ^ 2 := by funext k; ring
  have i3 : Integrable (fun k : ℕ => ((k : ℝ) - r) ^ 2 + 2 * r * ((k : ℝ) - r)) (poissonMeasure r) :=
    i2.add (i1.const_mul _)
  have i4 : Integrable (fun k : ℕ => (k : ℝ) ^ 2) (poissonMeasure r) := by
    rw [hsq]; exact i3.add (integrable_const _)
  have e3 : ∫ k : ℕ, (k : ℝ) ^ 2 ∂poissonMeasure r = r + (r : ℝ) ^ 2 := by
    rw [hsq, integral_add i3 (integrable_const _), integral_add i2 (i1.const_mul _),
      integral_const_mul, e1, e2]
    simp
  have hm := measurable_countIn hA
  rw [← countIn_law μ n hA] at i4 e3
  constructor
  · refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    exact (integrable_map_measure (by fun_prop) hm.aemeasurable).1 i4
  · rw [integral_map hm.aemeasurable (by fun_prop)] at e3
    rw [e3]
    have : (0 : ℝ) ≤ r := r.2
    gcongr

/-- `λ` is at most four times the mass of the next shell. -/
theorem lam_le_shell (hf : Density f) (hs : Slow f I) {q : ℝ} (hq : 0 < q) (hI : Icc q (2 * q) ⊆ I)
    (n : ℕ) : lam f n q ≤ 4 * (mass f n (2 * q) - mass f n q) := by
  have h1 := Divide.le_mass (n := n) hf (show q ≤ 2 * q by linarith) (φ := fun _ => n * f q / 4)
    intervalIntegrable_const fun x hx => by
      have hx0 := hq.trans_le hx.1
      have h2 := hs.rise q (hI ⟨le_rfl, by linarith⟩) x (hI hx) hq hx.1
      have h3 : x ^ (9 / 8 : ℝ) ≤ 4 * q ^ (9 / 8 : ℝ) := by
        calc _ ≤ (2 * q) ^ (9 / 8 : ℝ) := Real.rpow_le_rpow hx0.le hx.2 (by norm_num)
          _ = 2 ^ (9 / 8 : ℝ) * q ^ (9 / 8 : ℝ) := Real.mul_rpow (by norm_num) hq.le
          _ ≤ 2 ^ (2 : ℝ) * q ^ (9 / 8 : ℝ) := by
            gcongr
            · norm_num
            · norm_num
          _ = _ := by norm_num
      have h4 : 0 < q ^ (9 / 8 : ℝ) := by positivity
      have h5 : f q ≤ 4 * f x := by
        refine le_of_mul_le_mul_right ?_ h4
        calc _ ≤ _ := h2
          _ ≤ f x * (4 * q ^ (9 / 8 : ℝ)) := by gcongr; exact hf.nonneg _
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  unfold lam
  linarith

/-! ### Both together -/

/-- The part of the arm beyond the tip. -/
def beyond (i : ℤ) : Kind → Set ℝ
  | .pole => Icc 0 (2 ^ i)
  | .tail => Ici (2 ^ i)

/-- The number of the place of the row at the tip. -/
def tipAt (N : ℕ) : Kind → ℕ
  | .pole => 0
  | .tail => N

theorem beyond_meas (i : ℤ) (k : Kind) : MeasurableSet (beyond i k) := by
  cases k <;> simp only [beyond] <;> measurability

/-- The size of the tip. -/
def tipSize (B : ℝ) (n : ℕ) : ℝ := 4 * (B * Real.log n) ^ 2 + 16

theorem tipSize_lim (B : ℝ) : Tendsto (fun n => tipSize B n / n) atTop (𝓝 0) ∧
    Tendsto (fun n => (tipSize B n + tipSize B n ^ 2) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hl (k : ℕ) : Tendsto (fun n : ℕ => Real.log n ^ k / n) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n => tipSize B n / n) atTop (𝓝 0) := by
    have := ((hl 2).const_mul (4 * B ^ 2)).add (h1.const_mul 16)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    unfold tipSize; ring
  refine ⟨h2, ?_⟩
  have := h2.add ((((hl 4).const_mul (16 * B ^ 4)).add ((hl 2).const_mul (128 * B ^ 2))).add
    (h1.const_mul 256))
  simp only [mul_zero, add_zero] at this
  refine this.congr fun n => ?_
  unfold tipSize; ring

/-- The mass beyond the tip and `λ` at the tip. -/
theorem tip_size {k : Kind} {J i : ℤ} (hf : Density f) (hS : Slow f (k.arm J)) (hT : Tip B f n i J k) :
    beyond i k ⊆ k.arm J ∧ n * (law f).real (beyond i k) ≤ tipSize B n ∧
      lam f n (2 ^ i) ≤ tipSize B n := by
  have hq : (0 : ℝ) < 2 ^ i := by positivity
  have hsq := sq_nonneg (B * Real.log n)
  cases k with
  | pole =>
    obtain ⟨h1, -, h3⟩ := hT
    have hJ : (2 : ℝ) ^ i ≤ 2 ^ J := zpow_le_zpow_right₀ one_le_two h1.le
    have h4 := Pole.lam_le_mass hf hS hq hJ n
    have h5 := lam_nonneg hf n hq.le
    refine ⟨Icc_subset_Icc_right hJ, ?_, ?_⟩
    · change n * (law f).real (Icc 0 (2 ^ i)) ≤ _
      rw [mass_real hf n hq.le, show mass f n 0 = 0 by simp [mass]]
      unfold tipSize; linarith
    · unfold tipSize; linarith
  | tail =>
    obtain ⟨h1, h3⟩ := hT
    have hJ : (2 : ℝ) ^ J ≤ 2 ^ i := zpow_le_zpow_right₀ one_le_two h1.le
    have hna : NullSingletonClass (law f) := by unfold law; infer_instance
    have := hf.prob
    have h2 : (law f).real (Ici (2 ^ i)) = (law f).real (Ioi (2 ^ i)) :=
      measureReal_congr Ioi_ae_eq_Ici.symm
    refine ⟨Ici_subset_Ici.2 hJ, ?_, ?_⟩
    · change n * (law f).real (Ici (2 ^ i)) ≤ _
      rw [h2]; unfold tipSize; linarith
    · have h4 := lam_le_shell hf hS hq (fun x hx => hJ.trans hx.1) n
      rw [← mass_real hf n (by linarith)] at h4
      have h5 : (n : ℝ) * (law f).real (Icc (2 ^ i) (2 * 2 ^ i)) ≤ n * (law f).real (Ici (2 ^ i)) := by
        exact mul_le_mul_of_nonneg_left (measureReal_mono Icc_subset_Ici_self) n.cast_nonneg
      rw [h2] at h5
      unfold tipSize; linarith

/-- **All that is lost at the tip**, in the Poisson model. -/
theorem tip_bound (B : ℝ) (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop,
    ∀ (f : ℝ → ℝ) (k : Kind) (J i : ℤ) (N : ℕ) (y : ℕ → ℝ) (S : ℕ → Set Batch) (M : ℕ → Batch → ℝ),
      Density f → Slow f (k.arm J) → Tip B f n i J k → y (tipAt N k) = 2 ^ i →
      Row f n (k.arm J) C c N y S M → ∀ W : Batch → ℝ,
        (W = fun w => 2 * (countIn (beyond i k) w : ℝ) + 4 * tipSum S M N (tipAt N k) w) →
        Measurable[countField (k.arm J)] W ∧ (∀ w, 0 ≤ W w) ∧
          Integrable (fun w => W w ^ 2) (poissonSample (law f) n) ∧
          ∫ w, W w ^ 2 ∂poissonSample (law f) n ≤ δ * n := by
  obtain ⟨l1, l2⟩ := tipSize_lim B
  have h0 (n : ℕ) : 0 ≤ tipSize B n := by unfold tipSize; positivity
  filter_upwards [tip_sum hC hc h0 l1 (δ := δ / 64) (by positivity),
    l2.eventually_le_const (show 0 < δ / 16 by positivity), eventually_gt_atTop 0]
    with n h1 h2 hn f k J i N y S M hf hS hT hy hR W hW
  have := hf.prob
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn'] at h2
  obtain ⟨t1, t2, t3⟩ := tip_size hf hS hT
  have hN : tipAt N k ≤ N := by cases k <;> simp [tipAt]
  obtain ⟨s1, s2⟩ := h1 f _ N y S M (tipAt N k) hf hR (by
    cases k with
    | pole => exact .inl ⟨rfl, by rw [show y 0 = 2 ^ i from hy]; exact t3⟩
    | tail => exact .inr ⟨rfl, by rw [show y N = 2 ^ i from hy]; exact t3⟩)
  obtain ⟨c1, c2⟩ := count_sq (law f) n (beyond_meas i k) t2
  have hmc : Measurable[countField (k.arm J)] (fun w => (countIn (beyond i k) w : ℝ)) :=
    (measurable_from_top (f := fun m : ℕ => (m : ℝ))).comp (countIn_field (beyond_meas i k) t1)
  have hms : Measurable[countField (k.arm J)] (tipSum S M N (tipAt N k)) := by
    refine @Finset.measurable_fun_sum _ _ _ _ _ _ (_) _ _ fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    refine @Measurable.indicator _ _ (_) _ _ _ _ ?_ ?_
    · exact @Measurable.add_const _ _ _ _ _ (_) _ (hR.size j hj).meas 1
    · have key (a b : ℕ) (hb : b ≤ N) :
          MeasurableSet[countField (k.arm J)] {w | ∀ k ∈ Finset.Ico a b, w ∉ S k} := by
        have : {w | ∀ k ∈ Finset.Ico a b, w ∉ S k} = ⋂ k ∈ Finset.Ico a b, (S k)ᶜ := by
          ext w; simp
        rw [this]
        exact @Finset.measurableSet_biInter _ _ (_) _ _ fun k hk =>
          (hR.event k (by have := (Finset.mem_Ico.1 hk).2; omega)).compl
      rw [clear_eq]
      exact (key _ _ hj.le).inter (key _ _ hN)
  have hs0 (w) : 0 ≤ tipSum S M N (tipAt N k) w := Finset.sum_nonneg fun j hj =>
    indicator_nonneg (fun w _ => by
      linarith [(hR.size j (Finset.mem_range.1 hj)).nonneg w]) w
  subst hW
  have i1 := c1.integrable_sq.const_mul 8
  have i2 := s1.integrable_sq.const_mul 32
  have hle (w) : (2 * (countIn (beyond i k) w : ℝ) + 4 * tipSum S M N (tipAt N k) w) ^ 2 ≤
      8 * (countIn (beyond i k) w : ℝ) ^ 2 + 32 * tipSum S M N (tipAt N k) w ^ 2 := by
    nlinarith [sq_nonneg (2 * (countIn (beyond i k) w : ℝ) - 4 * tipSum S M N (tipAt N k) w)]
  have i3 := ((c1.const_mul 2).add (s1.const_mul 4)).integrable_sq
  refine ⟨@Measurable.add _ _ _ _ _ (_) _ _ (@Measurable.const_mul _ _ _ _ _ (_) _ hmc 2)
    (@Measurable.const_mul _ _ _ _ _ (_) _ hms 4), fun w => ?_, i3, ?_⟩
  · have := hs0 w
    positivity
  · calc _ ≤ ∫ w, (8 * (countIn (beyond i k) w : ℝ) ^ 2 + 32 * tipSum S M N (tipAt N k) w ^ 2)
          ∂poissonSample (law f) n := integral_mono i3 (i1.add i2) hle
      _ = 8 * ∫ w, (countIn (beyond i k) w : ℝ) ^ 2 ∂poissonSample (law f) n +
          32 * ∫ w, tipSum S M N (tipAt N k) w ^ 2 ∂poissonSample (law f) n := by
        rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
      _ ≤ _ := by linarith

end TameBins.Edge.Err
