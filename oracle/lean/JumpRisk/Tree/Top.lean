module

public import JumpRisk.Tree.Line

/-! # The bound on the heights from the sample

`top K X` is two more than the largest height, rounded up, of the regular histogram with K bins.
Suppose that all empirical masses are within 1/K of the true ones. Then the bound is at least the
least integer bound M of the density, for large K, and at most M + 3. By Chebyshev's inequality
this fails with probability at most K³/n. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
variable {g f : ℝ → ℝ} {M K n i : ℕ}

/-- The indicator of the bin (i/K, (i+1)/K]. -/
def bin (K i : ℕ) : ℝ → ℝ := u0 (i / K) (1 / K)

/-- **The bound on the heights.** -/
def top (K : ℕ) (X : Fin n → ℝ) : ℕ :=
  2 + (Finset.range K).sup fun i => ⌈(K:ℝ) * emp X (bin K i)⌉₊

/-- The empirical masses of the bins are within 1/K of the true ones. -/
def Near (g : ℝ → ℝ) (K : ℕ) (X : Fin n → ℝ) : Prop :=
  ∀ i < K, |emp X (bin K i) - ∫ x, bin K i x ∂densLaw g| ≤ 1 / K

theorem measurable_top (K : ℕ) : Measurable (top (n := n) K) := by
  have h : ∀ i, Measurable fun X : Fin n → ℝ => ⌈(K:ℝ) * emp X (bin K i)⌉₊ := fun i =>
    Nat.measurable_ceil.comp ((measurable_emp (φ := fun _ => bin K i) measurable_id
      (u0_meas.comp measurable_snd)).const_mul _)
  unfold top
  refine measurable_const.add ?_
  induction Finset.range K using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => simp only [Finset.sup_insert]; exact (h i).sup ih

theorem top_le (X : Fin n → ℝ) : top K X ≤ K + 2 := by
  have : ((Finset.range K).sup fun i => ⌈(K:ℝ) * emp X (bin K i)⌉₊) ≤ K :=
    Finset.sup_le fun i _ => Nat.ceil_le.mpr (by
      have h1 := (abs_le.mp (abs_emp_le zero_le_one (u0_bdd (a := i/K) (w := 1/K)) X)).2
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h1)
  unfold top; omega

theorem Box.bin_mass (h : Box M g) (K i : ℕ) :
    ∫ x, bin K i x ∂densLaw g = ∫ x in (i / K : ℝ)..(i / K + 1 / K), g x := by
  have := h.law_indicator (a := i / K) (w := 1 / K) (by positivity) fun _ => 1
  simp only [mul_one] at this
  exact this

theorem Box.integrable (h : Box M g) (a b : ℝ) : IntervalIntegrable g volume a b := by
  simpa using h.intervalIntegrable (continuous_const (y := (1:ℝ))) a b

theorem top_upper (h : Box M g) (hK : 0 < K) {X : Fin n → ℝ} (hX : Near g K X) :
    top K X ≤ M + 3 := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have : ((Finset.range K).sup fun i => ⌈(K:ℝ) * emp X (bin K i)⌉₊) ≤ M + 1 := by
    refine Finset.sup_le fun i hi => Nat.ceil_le.mpr ?_
    have h1 := (abs_le.mp (hX i (Finset.mem_range.mp hi))).2
    have h2 : ∫ x, bin K i x ∂densLaw g ≤ M / K := by
      rw [h.bin_mass]
      refine (intervalIntegral.integral_mono_on (g := fun _ => (M:ℝ))
        (le_add_of_nonneg_right (by positivity)) (h.integrable _ _) intervalIntegrable_const
        fun x _ => h.le x).trans_eq ?_
      simp; ring
    have h3 := mul_le_mul_of_nonneg_left (by linarith : emp X (bin K i) ≤ M / K + 1 / K) hK'.le
    refine h3.trans_eq ?_
    push_cast; field_simp
  unfold top; omega

theorem top_lower (hK : 0 < K) (hi : i < K)
    (hp : (M:ℝ) - 1 ≤ K * ∫ x, bin K i x ∂densLaw g) {X : Fin n → ℝ} (hX : Near g K X) :
    M ≤ top K X := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have h1 := (abs_le.mp (hX i hi)).1
  have h2 := Finset.le_sup (f := fun i => ⌈(K:ℝ) * emp X (bin K i)⌉₊) (Finset.mem_range.mpr hi)
  have h3 := mul_le_mul_of_nonneg_left
    (by linarith : (∫ x, bin K i x ∂densLaw g) - 1 / K ≤ emp X (bin K i)) hK'.le
  have h4 := Nat.le_ceil ((K:ℝ) * emp X (bin K i))
  have h5 : (K:ℝ) * (1 / K) = 1 := by field_simp
  have h6 : (M:ℝ) ≤ ((2 + ⌈(K:ℝ) * emp X (bin K i)⌉₊ : ℕ) : ℝ) := by
    push_cast
    rw [mul_sub, h5] at h3
    linarith
  exact (Nat.cast_le.mp h6).trans (Nat.add_le_add_left h2 2)

/-- Some bin has mean height at least M - 1, for all large K. -/
theorem bin_exists (h : Box M g) (hg : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → g x = f x) {x r : ℝ}
    (hx : x ∈ Ioc (0:ℝ) 1) (hr : 0 < r)
    (hf : ∀ y ∈ Ioc (0:ℝ) 1, |y - x| < r → (M:ℝ) - 1 < f y) :
    ∀ᶠ K : ℕ in atTop, ∃ i < K, (M:ℝ) - 1 ≤ K * ∫ x, bin K i x ∂densLaw g := by
  filter_upwards [eventually_gt_atTop 0, tendsto_one_div_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hr)] with K hK hKr
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hc : 0 < ⌈(K:ℝ) * x⌉₊ := Nat.ceil_pos.mpr (mul_pos hK' hx.1)
  obtain ⟨i, hi⟩ : ∃ i, ⌈(K:ℝ) * x⌉₊ = i + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc).symm⟩
  have h1 : (i:ℝ) < K * x := Nat.lt_ceil.mp (by omega)
  have h2 : (K:ℝ) * x ≤ i + 1 := by exact_mod_cast hi ▸ Nat.le_ceil ((K:ℝ) * x)
  have hiK : i < K := by
    have : (i:ℝ) < K := h1.trans_le (mul_le_of_le_one_right hK'.le hx.2)
    exact_mod_cast this
  have hiK' : (i:ℝ) + 1 ≤ K := by exact_mod_cast hiK
  have a1 : (i:ℝ) / K < x := by rw [div_lt_iff₀ hK']; linarith
  have a2 : x ≤ i / K + 1 / K := by rw [← add_div, le_div_iff₀ hK']; linarith
  have a3 : (i:ℝ) / K + 1 / K ≤ 1 := by rw [← add_div, div_le_one hK']; exact hiK'
  have a4 : 0 ≤ (i:ℝ) / K := by positivity
  refine ⟨i, hiK, ?_⟩
  rw [h.bin_mass]
  have h3 : ∫ _ in (i / K : ℝ)..(i / K + 1 / K), ((M:ℝ) - 1) ≤
      ∫ x in (i / K : ℝ)..(i / K + 1 / K), g x := by
    refine intervalIntegral.integral_mono_ae_restrict (le_add_of_nonneg_right (by positivity))
      intervalIntegrable_const (h.integrable _ _) ?_
    have h4 : ∀ᵐ y, y ≠ (i / K : ℝ) := Measure.ae_ne volume _
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [hg, h4] with y hy hy4 hyI
    have hy0 : (i:ℝ) / K < y := lt_of_le_of_ne hyI.1 (Ne.symm hy4)
    have hy1 : y ∈ Ioc (0:ℝ) 1 := ⟨a4.trans_lt hy0, hyI.2.trans a3⟩
    rw [hy hy1]
    exact (hf y hy1 (abs_lt.mpr ⟨by linarith [hyI.2], by linarith [hyI.2]⟩)).le
  have h5 := mul_le_mul_of_nonneg_left h3 hK'.le
  refine le_trans (le_of_eq ?_) h5
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- What replaces the probability that the masses are not near: the sum of the squared errors. -/
def off (g : ℝ → ℝ) (K : ℕ) (X : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.range K, (K:ℝ) ^ 2 * (emp X (bin K i) - ∫ x, bin K i x ∂densLaw g) ^ 2

theorem off_nonneg (X : Fin n → ℝ) : 0 ≤ off g K X :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem one_le_off (hK : 0 < K) {X : Fin n → ℝ} (hX : ¬ Near g K X) : 1 ≤ off g K X := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  unfold Near at hX
  push Not at hX
  obtain ⟨i, hi, h⟩ := hX
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => (K:ℝ) ^ 2 *
    (emp X (bin K i) - ∫ x, bin K i x ∂densLaw g) ^ 2) (fun _ _ => by positivity)
    (Finset.mem_range.mpr hi))
  have h1 := pow_le_pow_left₀ (by positivity) h.le 2
  rw [sq_abs] at h1
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))
  field_simp

theorem off_mean (h : Box M g) (hn : 0 < n) (K : ℕ) :
    Integrable (off g K) (GeneralPilot.sampleLaw g n) ∧
    ∫ X, off g K X ∂GeneralPilot.sampleLaw g n ≤ K ^ 3 / n := by
  have := h.prob
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hi : ∀ i, Integrable (fun X : Fin n → ℝ => (K:ℝ) ^ 2 *
      (emp X (bin K i) - ∫ x, bin K i x ∂densLaw g) ^ 2) (GeneralPilot.sampleLaw g n) := fun i => by
    have h1 : MemLp (fun X : Fin n → ℝ => emp X (bin K i)) 2 (GeneralPilot.sampleLaw g n) :=
      .of_bound (measurable_emp (φ := fun _ => bin K i) measurable_id
        (u0_meas.comp measurable_snd)).aestronglyMeasurable 1
        (ae_of_all _ (abs_emp_le zero_le_one u0_bdd))
    exact (h1.sub (memLp_const _)).integrable_sq.const_mul _
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  unfold off
  rw [integral_finsetSum _ fun i _ => hi i]
  have h2 : ∀ i ∈ Finset.range K, ∫ X, (K:ℝ) ^ 2 *
      (emp X (bin K i) - ∫ x, bin K i x ∂densLaw g) ^ 2 ∂GeneralPilot.sampleLaw g n ≤
        K ^ 2 * (1 / n) := fun i _ => by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 := emp_var (ι := Fin n) (P := densLaw g) (u0_meas (a := i/K) (w := 1/K)) u0_bdd
    rw [Fintype.card_fin] at h3
    refine h3.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h4 : ∀ x, u0 (i/K) (1/K) x ^ 2 ≤ 1 := fun x => by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (u0_bdd x)
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const 1)
      (ae_of_all _ h4)).trans_eq (by simp)
  refine (Finset.sum_le_sum h2).trans_eq ?_
  simp; ring

end OracleCount.JumpRisk
