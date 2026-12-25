module

public import TameBins.SparseProbFrame
import Mathlib.Tactic

/-!
# The sparse law, probability: numbers of observations in fixed sets

P1 of the note: the mean of a product over the observations is a power, so the number of
observations in a set has exponential bounds, also if another set is empty. One of many disjoint
sets is empty with a high probability, by the second moment.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Prob
open OracleCount

variable {n : ℕ} {ν : Measure ℝ} {Y : ℝ} {A I : Set ℝ}

theorem num_le (Y : ℝ) (Z : Fin n → ℝ) (I : Set ℝ) :
    num (pts Y Z) I ≤ tally Z (I ∩ Ioo 0 Y) := by
  classical
  have h : pts Y Z ∩ I ⊆ ((inside Z (I ∩ Ioo 0 Y)).image Z : Set ℝ) := by
    rintro _ ⟨⟨⟨i, rfl⟩, h1⟩, h2⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (mem_inside.2 ⟨h2, h1⟩))
  refine (ncard_le_ncard h (Finset.finite_toSet _)).trans ?_
  rw [ncard_coe_finset]
  exact Finset.card_image_le

theorem tally_le (Z : Fin n → ℝ) (I : Set ℝ) : tally Z I ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

theorem tally_mono (Z : Fin n → ℝ) (h : A ⊆ I) : tally Z A ≤ tally Z I :=
  Finset.card_le_card fun _ hi => mem_inside.2 (h (mem_inside.1 hi))

theorem tally_eq_zero {Z : Fin n → ℝ} : tally Z A = 0 ↔ ∀ i, Z i ∉ A := by
  rw [tally, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact forall_congr' fun i => not_congr mem_inside

theorem measurable_tally (hI : MeasurableSet I) :
    Measurable fun Z : Fin n → ℝ => (tally Z I : ℝ) := by
  simp_rw [tally_hits]; exact measurable_hits hI

theorem Spread.real (h : Spread ν n Y) (hI : MeasurableSet I) :
    n * ν.real (I ∩ Ioo 0 Y) = volume.real (I ∩ Ioo 0 Y) := by
  have := congrArg ENNReal.toReal (h (I ∩ Ioo 0 Y) inter_subset_right (hI.inter measurableSet_Ioo))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this

/-- The part of an interval in `(0, Y)` is not longer than the interval. -/
theorem Spread.le (h : Spread ν n Y) (hI : MeasurableSet I) {a b : ℝ} (hab : a ≤ b)
    (hs : I ⊆ Icc a b) : n * ν.real (I ∩ Ioo 0 Y) ≤ b - a := by
  rw [h.real hI, ← Real.volume_real_Icc_of_le hab]
  exact measureReal_mono (inter_subset_left.trans hs) (by simp)

variable [IsProbabilityMeasure ν]

/-- **P1.** The number of observations in `I`, if there is none in `A`. -/
theorem chernoff (hA : MeasurableSet A) (hI : MeasurableSet I) (hAI : Disjoint A I) {θ : ℝ}
    (hθ : 1 ≤ θ) (m : ℝ) :
    (sampleLaw n ν).real {Z | tally Z A = 0 ∧ m ≤ tally Z I} ≤
      θ ^ (-m) * Real.exp (-(n * ν.real A) + (θ - 1) * (n * ν.real I)) := by
  classical
  have hθ0 : 0 < θ := by linarith
  let g : ℝ → ℝ := fun x => 1 - A.indicator (fun _ => (1 : ℝ)) x +
    (θ - 1) * I.indicator (fun _ => (1 : ℝ)) x
  have g0 : ∀ x ∈ A, g x = 0 := fun x hx => by
    have : x ∉ I := Set.disjoint_left.1 hAI hx
    simp [g, hx, this]
  have g1 : ∀ x ∈ I, g x = θ := fun x hx => by
    have : x ∉ A := Set.disjoint_right.1 hAI hx
    simp [g, hx, this]
  have g2 : ∀ x, x ∉ A → x ∉ I → g x = 1 := fun x h1 h2 => by simp [g, h1, h2]
  have gn : ∀ x, 0 ≤ g x := fun x => by
    by_cases h1 : x ∈ A
    · rw [g0 x h1]
    · by_cases h2 : x ∈ I
      · rw [g1 x h2]; exact hθ0.le
      · rw [g2 x h1 h2]; exact zero_le_one
  have iA : Integrable (A.indicator fun _ => (1 : ℝ)) ν := (integrable_const 1).indicator hA
  have iI : Integrable (I.indicator fun _ => (1 : ℝ)) ν := (integrable_const 1).indicator hI
  have gi : Integrable g ν := ((integrable_const 1).sub iA).add (iI.const_mul _)
  have gm : ∫ x, g x ∂ν = 1 - ν.real A + (θ - 1) * ν.real I := by
    have e : ∫ x, g x ∂ν = ∫ x, (1 - A.indicator (fun _ => (1 : ℝ)) x) ∂ν +
        ∫ x, (θ - 1) * I.indicator (fun _ => (1 : ℝ)) x ∂ν :=
      integral_add ((integrable_const 1).sub iA) (iI.const_mul _)
    have e' : ∫ x, (1 - A.indicator (fun _ => (1 : ℝ)) x) ∂ν =
        ∫ _, (1 : ℝ) ∂ν - ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂ν :=
      integral_sub (integrable_const 1) iA
    rw [e, e', integral_const_mul, integral_indicator hA, integral_indicator hI]
    simp
  have hprod : {Z : Fin n → ℝ | tally Z A = 0 ∧ m ≤ tally Z I} ⊆
      {Z | θ ^ m ≤ ∏ i, g (Z i)} := by
    rintro Z ⟨h1, h2⟩
    change θ ^ m ≤ ∏ i, g (Z i)
    have h1' := tally_eq_zero.1 h1
    have e : ∏ i, g (Z i) = θ ^ tally Z I := by
      rw [tally, ← Finset.prod_const, ← Finset.prod_filter_mul_prod_filter_not _ (fun i => Z i ∈ I)]
      rw [Finset.prod_congr rfl fun i hi => g1 _ (Finset.mem_filter.1 hi).2,
        Finset.prod_congr (s₂ := Finset.univ.filter fun i => Z i ∉ I) rfl fun i hi =>
          g2 _ (h1' i) (Finset.mem_filter.1 hi).2]
      rw [Finset.prod_const_one, mul_one]
      rfl
    rw [e, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hθ h2
  have hint : Integrable (fun Z : Fin n → ℝ => ∏ i, g (Z i)) (sampleLaw n ν) :=
    Integrable.fintype_prod fun _ => gi
  have h := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw n ν)
    (ae_of_all _ fun Z : Fin n → ℝ => Finset.prod_nonneg fun i _ => gn (Z i)) hint (θ ^ m)
  rw [integral_fintype_prod_eq_pow g, gm, Fintype.card_fin] at h
  have h2 : (1 - ν.real A + (θ - 1) * ν.real I) ^ n ≤
      Real.exp (-(n * ν.real A) + (θ - 1) * (n * ν.real I)) := by
    have h3 := Real.add_one_le_exp (-ν.real A + (θ - 1) * ν.real I)
    have h4 : 0 ≤ 1 - ν.real A + (θ - 1) * ν.real I := by
      rw [← gm]; exact integral_nonneg gn
    refine (pow_le_pow_left₀ h4 (by linarith) n).trans_eq ?_
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have h5 := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := sampleLaw n ν) hprod)
    (Real.rpow_nonneg hθ0.le m)).trans (h.trans h2)
  rw [Real.rpow_neg hθ0.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hθ0 m), mul_comm]
  exact h5

/-- An empty set. -/
theorem empty_le (hA : MeasurableSet A) :
    (sampleLaw n ν).real {Z | tally Z A = 0} ≤ Real.exp (-(n * ν.real A)) := by
  have h := chernoff (n := n) (ν := ν) hA MeasurableSet.empty (Set.disjoint_empty A) le_rfl 0
  simpa using h

/-- The number of observations in one set. -/
theorem many_le (hI : MeasurableSet I) {θ : ℝ} (hθ : 1 ≤ θ) (m : ℝ) :
    (sampleLaw n ν).real {Z | m ≤ tally Z I} ≤
      θ ^ (-m) * Real.exp ((θ - 1) * (n * ν.real I)) := by
  have h := chernoff (n := n) (ν := ν) MeasurableSet.empty hI (Set.empty_disjoint I) hθ m
  simpa [tally_eq_zero] using h

/-! ### One of many sets is empty -/

/-- One if `A` is empty, otherwise zero. -/
def void (A : Set ℝ) (Z : Fin n → ℝ) : ℝ := ∏ i, Aᶜ.indicator (fun _ => (1 : ℝ)) (Z i)

theorem void_mul (A B : Set ℝ) (Z : Fin n → ℝ) : void A Z * void B Z = void (A ∪ B) Z := by
  rw [void, void, void, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h1 : Z i ∈ A <;> by_cases h2 : Z i ∈ B <;> simp [h1, h2]

theorem void_eq_zero {Z : Fin n → ℝ} (h : tally Z A ≠ 0) : void A Z = 0 := by
  rw [Ne, tally_eq_zero] at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem void_mean (hA : MeasurableSet A) : Integrable (void (n := n) A) (sampleLaw n ν) ∧
    ∫ Z, void A Z ∂sampleLaw n ν = (1 - ν.real A) ^ n := by
  have hi : Integrable (Aᶜ.indicator fun _ => (1 : ℝ)) ν := (integrable_const 1).indicator hA.compl
  refine ⟨Integrable.fintype_prod fun _ => hi, ?_⟩
  unfold void
  rw [integral_fintype_prod_eq_pow (Aᶜ.indicator fun _ => (1 : ℝ)),
    integral_indicator hA.compl, Fintype.card_fin]
  simp [probReal_compl_eq_one_sub hA]

/-- If `M` disjoint sets have the mass `g`, one of them is empty with a high probability. -/
theorem none_empty {M : ℕ} (hM : 0 < M) {S : Fin M → Set ℝ} (hS : ∀ i, MeasurableSet (S i))
    (hd : Pairwise fun i j => Disjoint (S i) (S j)) {g : ℝ} (hg : g ≤ 1 / 2)
    (hm : ∀ i, ν.real (S i) = g) :
    (sampleLaw n ν).real {Z | ∀ i, tally Z (S i) ≠ 0} ≤ (M * (1 - g) ^ n)⁻¹ := by
  classical
  set p := (1 - g) ^ n
  have hp : 0 < p := pow_pos (by linarith) n
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let W : (Fin n → ℝ) → ℝ := fun Z => (∑ i, void (S i) Z - M * p) ^ 2
  have e : W = fun Z => ∑ i, ∑ j, void (S i ∪ S j) Z - 2 * (M * p) * ∑ i, void (S i) Z +
      (M * p) ^ 2 := by
    funext Z
    simp only [W, ← void_mul]
    rw [← Finset.sum_mul_sum]; ring
  have i1 : Integrable (fun Z : Fin n → ℝ => ∑ i, ∑ j, void (S i ∪ S j) Z) (sampleLaw n ν) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (void_mean ((hS i).union (hS j))).1
  have i2 : Integrable (fun Z : Fin n → ℝ => ∑ i, void (S i) Z) (sampleLaw n ν) :=
    integrable_finsetSum _ fun i _ => (void_mean (hS i)).1
  have hW : Integrable W (sampleLaw n ν) := by
    rw [e]; exact (i1.sub (i2.const_mul _)).add (integrable_const _)
  have m2 : ∫ Z : Fin n → ℝ, ∑ i, void (S i) Z ∂sampleLaw n ν = M * p := by
    rw [integral_finsetSum _ fun i _ => (void_mean (hS i)).1]
    simp only [(void_mean (hS _)).2, hm]
    simp [p]
  have m1 : ∫ Z : Fin n → ℝ, ∑ i, ∑ j, void (S i ∪ S j) Z ∂sampleLaw n ν ≤ M * p + (M * p) ^ 2 := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (void_mean ((hS i).union (hS j))).1]
    have : ∀ i j, ∫ Z : Fin n → ℝ, void (S i ∪ S j) Z ∂sampleLaw n ν ≤
        (if i = j then p else 0) + p ^ 2 := fun i j => by
      rw [(void_mean ((hS i).union (hS j))).2]
      split_ifs with h
      · subst h; rw [union_self, hm]; nlinarith [sq_nonneg p]
      · rw [measureReal_union (hd h) (hS j), hm, hm, zero_add, ← pow_mul, mul_comm n 2, pow_mul]
        exact pow_le_pow_left₀ (by linarith) (by nlinarith [sq_nonneg g]) n
    refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
      (b := ∑ i : Fin M, ∑ j : Fin M, ((if i = j then p else 0) + p ^ 2)) ?_
    · rw [integral_finsetSum _ fun j _ => (void_mean ((hS i).union (hS j))).1]
      exact Finset.sum_le_sum fun j _ => this i j
    · simp [Finset.sum_add_distrib]; ring
  have m3 : ∫ Z, W Z ∂sampleLaw n ν ≤ M * p := by
    have e1 : ∫ Z, W Z ∂sampleLaw n ν = ∫ Z : Fin n → ℝ, (∑ i, ∑ j, void (S i ∪ S j) Z -
        2 * (M * p) * ∑ i, void (S i) Z) ∂sampleLaw n ν + ∫ _, (M * p) ^ 2 ∂sampleLaw n ν := by
      rw [e]; exact integral_add (i1.sub (i2.const_mul _)) (integrable_const _)
    have e2 : ∫ Z : Fin n → ℝ, (∑ i, ∑ j, void (S i ∪ S j) Z -
        2 * (M * p) * ∑ i, void (S i) Z) ∂sampleLaw n ν = _ := integral_sub i1 (i2.const_mul _)
    rw [e1, e2, integral_const_mul, m2]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  have h := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw n ν)
    (ae_of_all _ fun Z => sq_nonneg _) hW ((M * p) ^ 2)
  have hsub : {Z : Fin n → ℝ | ∀ i, tally Z (S i) ≠ 0} ⊆ {Z | (M * p) ^ 2 ≤ W Z} := fun Z hZ => by
    change _ ≤ (∑ i, void (S i) Z - M * p) ^ 2
    rw [Finset.sum_eq_zero fun i _ => void_eq_zero (hZ i)]; simp
  have h2 := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := sampleLaw n ν) hsub)
    (sq_nonneg (M * p))).trans (h.trans m3)
  have h3 : 0 < M * p := by positivity
  rw [← one_div, le_div_iff₀ h3]
  refine le_of_mul_le_mul_left ?_ h3
  linarith

end TameBins.Sparse.Prob
