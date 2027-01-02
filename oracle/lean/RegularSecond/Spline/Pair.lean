module

public import RegularSecond.Spline.Fourth

/-! # Averages of a kernel over all pairs of observations

$\frac1{n^2}\sum_{i,j}q(X_i,X_j)$ is split into a degenerate pair sum, sums of single terms, and
constants. Tails come from fourth moments. -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {n : ℕ}
  {q : α → α → ℝ} {φ : α → ℝ} {b R V : ℝ}

def rowMean (P : Measure α) (q : α → α → ℝ) (x : α) : ℝ := ∫ y, q x y ∂P
def colMean (P : Measure α) (q : α → α → ℝ) (y : α) : ℝ := ∫ x, q x y ∂P
def allMean (P : Measure α) (q : α → α → ℝ) : ℝ := ∫ x, rowMean P q x ∂P

/-- The degenerate part of the kernel. -/
def core (P : Measure α) (q : α → α → ℝ) (x y : α) : ℝ :=
  q x y - rowMean P q x - colMean P q y + allMean P q

/-- A kernel with bounds. -/
structure Bdd (P : Measure α) (q : α → α → ℝ) (b R : ℝ) : Prop where
  meas : Measurable (Function.uncurry q)
  sup : ∀ x y, |q x y| ≤ b
  row : ∀ x, ∫ y, q x y ^ 2 ∂P ≤ R
  col : ∀ y, ∫ x, q x y ^ 2 ∂P ≤ R

theorem mean_abs {g : α → ℝ} (hb : ∀ x, |g x| ≤ b) : |∫ x, g x ∂P| ≤ b := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := g) (C := b) (.of_forall hb)
  simpa using this

theorem mean_sq {g : α → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ b) :
    (∫ x, g x ∂P) ^ 2 ≤ ∫ x, g x ^ 2 ∂P ∧ ∫ x, (g x - ∫ t, g t ∂P) ^ 2 ∂P ≤ ∫ x, g x ^ 2 ∂P := by
  set c := ∫ t, g t ∂P with hc
  have h1 : Integrable g P := bdd_int hg hb
  have h2 : Integrable (fun x => g x ^ 2) P := bdd_int (b := b ^ 2) (hg.pow_const 2) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have e : ∫ x, (g x - c) ^ 2 ∂P = ∫ x, g x ^ 2 ∂P - c ^ 2 := by
    have h3 : Integrable (fun x => g x ^ 2 - 2 * c * g x) P := h2.sub (h1.const_mul _)
    calc _ = ∫ x, (g x ^ 2 - 2 * c * g x + c ^ 2) ∂P := by congr 1; ext x; ring
      _ = _ := by
        rw [integral_add h3 (integrable_const _), integral_sub h2 (h1.const_mul _), integral_const_mul,
          ← hc]
        simp; ring
  have h0 : 0 ≤ ∫ x, (g x - c) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  constructor <;> nlinarith [sq_nonneg c]

namespace Bdd
variable (h : Bdd P q b R)
include h

omit [IsProbabilityMeasure P] in
theorem swap : Bdd P (fun x y => q y x) b R :=
  ⟨h.meas.comp measurable_swap, fun x y => h.sup y x, h.col, h.row⟩

omit [IsProbabilityMeasure P] in
theorem sec (x : α) : Measurable (q x) := h.meas.comp measurable_prodMk_left

theorem row_meas : Measurable (rowMean P q) :=
  (h.meas.stronglyMeasurable.integral_prod_right (ν := P)).measurable

theorem row_abs (x : α) : |rowMean P q x| ≤ b := mean_abs (h.sup x)
theorem all_abs : |allMean P q| ≤ b := mean_abs h.row_abs

theorem all_symm : ∫ y, colMean P q y ∂P = allMean P q := by
  have hi : Integrable (Function.uncurry q) (P.prod P) := bdd_int h.meas fun p => h.sup _ _
  exact (integral_integral_swap hi).symm

theorem core_meas : Measurable (Function.uncurry (core P q)) :=
  ((h.meas.sub (h.row_meas.comp measurable_fst)).sub (h.swap.row_meas.comp measurable_snd)).add_const _

theorem core_abs (x y : α) : |core P q x y| ≤ 4 * b := by
  have h1 := abs_le.mp (h.sup x y)
  have h2 := abs_le.mp (h.row_abs x)
  have h3 := abs_le.mp (h.swap.row_abs y)
  have h4 := abs_le.mp h.all_abs
  change _ ≤ colMean P q y ∧ colMean P q y ≤ _ at h3
  rw [core, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem core_row (x : α) : ∫ y, core P q x y ∂P = 0 := by
  have i1 : Integrable (q x) P := bdd_int (h.sec x) (h.sup x)
  have i2 : Integrable (colMean P q) P := bdd_int h.swap.row_meas h.swap.row_abs
  have i3 : Integrable (fun y => q x y - rowMean P q x) P := i1.sub (integrable_const _)
  have i4 : Integrable (fun y => q x y - rowMean P q x - colMean P q y) P := i3.sub i2
  simp only [core]
  rw [integral_add i4 (integrable_const _), integral_sub i3 i2, integral_sub i1 (integrable_const _),
    h.all_symm]
  simp [rowMean]

theorem core_col (y : α) : ∫ x, core P q x y ∂P = 0 := by
  have e : allMean P (fun x y => q y x) = allMean P q := h.all_symm
  rw [← h.swap.core_row y]
  congr 1; ext x
  simp only [core, e]; change _ = q x y - colMean P q y - rowMean P q x + _; ring

theorem core_sq (x : α) : ∫ y, core P q x y ^ 2 ∂P ≤ 4 * R := by
  set g : α → ℝ := fun y => q x y - colMean P q y with hg
  have hgm : Measurable g := (h.sec x).sub h.swap.row_meas
  have hgb (y : α) : |g y| ≤ 2 * b := (abs_sub _ _).trans (by
    have h1 := h.sup x y
    have h2 : |colMean P q y| ≤ b := h.swap.row_abs y
    linarith)
  have i1 : Integrable (q x) P := bdd_int (h.sec x) (h.sup x)
  have i2 : Integrable (colMean P q) P := bdd_int h.swap.row_meas h.swap.row_abs
  have e : ∫ y, g y ∂P = rowMean P q x - allMean P q := by
    rw [hg, integral_sub i1 i2, h.all_symm]; rfl
  have h1 := (mean_sq (P := P) hgm hgb).2
  rw [e] at h1
  have e2 : (fun y => core P q x y ^ 2) = fun y => (g y - (rowMean P q x - allMean P q)) ^ 2 := by
    ext y; simp only [core, hg]; ring
  rw [e2]
  refine h1.trans ?_
  have hsq (u : α → ℝ) (hu : Measurable u) (B : ℝ) (hB : ∀ y, |u y| ≤ B) :
      Integrable (fun y => u y ^ 2) P := bdd_int (b := B ^ 2) (hu.pow_const 2) fun y => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
  have j1 := hsq _ (h.sec x) _ (h.sup x)
  have j2 : Integrable (fun y => colMean P q y ^ 2) P := hsq _ h.swap.row_meas _ h.swap.row_abs
  have h2 : ∫ y, colMean P q y ^ 2 ∂P ≤ R := by
    have h3 (y : α) : colMean P q y ^ 2 ≤ R :=
      (mean_sq (h.swap.sec y) (h.swap.sup y)).1.trans (h.col y)
    calc _ ≤ ∫ _, R ∂P := integral_mono j2 (integrable_const _) h3
      _ = R := by simp
  calc _ ≤ ∫ y, (2 * q x y ^ 2 + 2 * colMean P q y ^ 2) ∂P :=
        integral_mono (hsq g hgm _ hgb) ((j1.const_mul 2).add (j2.const_mul 2)) fun y => by
          simp only [hg]; nlinarith [sq_nonneg (q x y + colMean P q y)]
    _ ≤ _ := by
      rw [integral_add (j1.const_mul 2) (j2.const_mul 2), integral_const_mul, integral_const_mul]
      linarith [h.row x]

/-- The fourth moment of the degenerate part. -/
theorem core_four (n : ℕ) : ∫ X : Fin n → α, pairSum (core P q) X ^ 4 ∂(Measure.pi fun _ => P) ≤
    16 * n ^ 2 * (4 * n ^ 2 * (16 * R) ^ 2 + 3 * n * (64 * b ^ 2 * (16 * R))) := by
  have e (x y : α) : core P (fun x y => q y x) x y = core P q y x := by
    have e : allMean P (fun x y => q y x) = allMean P q := h.all_symm
    simp only [core, e]; change q y x - colMean P q x - rowMean P q y + _ = _; ring
  have hm (x : α) : Measurable fun y => core P q x y + core P q y x :=
    (h.core_meas.comp measurable_prodMk_left).add (h.core_meas.comp measurable_prodMk_right)
  have hb (x y : α) : |core P q x y + core P q y x| ≤ 8 * b :=
    (abs_add_le _ _).trans (by linarith [h.core_abs x y, h.core_abs y x])
  have hsq (u : α → ℝ) (hu : Measurable u) (B : ℝ) (hB : ∀ y, |u y| ≤ B) :
      Integrable (fun y => u y ^ 2) P := bdd_int (b := B ^ 2) (hu.pow_const 2) fun y => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
  have hR (x : α) : ∫ y, (core P q x y + core P q y x) ^ 2 ∂P ≤ 16 * R := by
    have h1 := h.core_sq x
    have h2 := h.swap.core_sq x
    simp only [e] at h2
    have j1 := hsq _ (h.core_meas.comp (measurable_prodMk_left (x := x))) _ (h.core_abs x)
    have j2 := hsq _ (h.core_meas.comp (measurable_prodMk_right (y := x))) _ fun y => h.core_abs y x
    change Integrable (fun y => core P q x y ^ 2) P at j1
    change Integrable (fun y => core P q y x ^ 2) P at j2
    calc _ ≤ ∫ y, (2 * core P q x y ^ 2 + 2 * core P q y x ^ 2) ∂P :=
          integral_mono (hsq _ (hm x) _ (hb x)) ((j1.const_mul 2).add (j2.const_mul 2)) fun y => by
            dsimp only; nlinarith [sq_nonneg (core P q x y - core P q y x)]
      _ ≤ _ := by
        rw [integral_add (j1.const_mul 2) (j2.const_mul 2), integral_const_mul, integral_const_mul]
        linarith
  refine pair_four h.core_meas h.core_abs h.core_col h.core_row hR (fun x => ?_) n
  have j1 := hsq _ (hm x) _ (hb x)
  calc _ ≤ ∫ y, 64 * b ^ 2 * (core P q x y + core P q y x) ^ 2 ∂P := by
        refine integral_mono (bdd_int (b := (8 * b) ^ 4) ((hm x).pow_const 4) fun y => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x y) 4) (j1.const_mul _) fun y => ?_
        have h3 := pow_le_pow_left₀ (abs_nonneg _) (hb x y) 2
        rw [sq_abs] at h3
        dsimp only
        nlinarith [sq_nonneg (core P q x y + core P q y x)]
    _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hR x) (by positivity)

omit [IsProbabilityMeasure P] h in
/-- **The splitting.** -/
theorem split (hn : 0 < n) (X : Fin n → α) : (∑ i, ∑ j, q (X i) (X j)) / n ^ 2 =
    pairSum (core P q) X / n ^ 2 +
      (∑ i, (q (X i) (X i) - rowMean P q (X i) - colMean P q (X i))) / n ^ 2 +
      (∑ i, rowMean P q (X i)) / n + (∑ i, colMean P q (X i)) / n - allMean P q + allMean P q / n := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have e : pairSum (core P q) X = (∑ i, ∑ j, core P q (X i) (X j)) - ∑ i, core P q (X i) (X i) := by
    rw [pairSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i), ← Finset.sum_erase _ (a := i) (by simp)]
    exact Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj).symm
  rw [e]
  simp only [core, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

end Bdd

/-- Chebyshev with the fourth power. -/
theorem tail_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → ℝ} (hU : AEMeasurable U μ)
    (hi : Integrable (fun ω => U ω ^ 4) μ) {B t : ℝ} (ht : 0 < t) (h : ∫ ω, U ω ^ 4 ∂μ ≤ B) :
    μ {ω | t < |U ω|} ≤ ENNReal.ofReal (B / t ^ 4) := by
  have h1 := mul_meas_ge_le_lintegral₀ (μ := μ) (f := fun ω => ENNReal.ofReal (U ω ^ 4))
    (hU.pow_const 4).ennreal_ofReal (ENNReal.ofReal (t ^ 4))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by positivity)] at h1
  have ht4 : 0 < t ^ 4 := by positivity
  rw [ENNReal.ofReal_div_of_pos ht4, ENNReal.le_div_iff_mul_le (.inl (by simpa using ht4))
    (.inl ENNReal.ofReal_ne_top), mul_comm]
  refine (mul_le_mul_right ?_ _).trans (h1.trans (ENNReal.ofReal_le_ofReal h))
  refine measure_mono fun ω hω => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Even.pow_abs (by decide : Even 4) (U ω)]
  exact pow_le_pow_left₀ ht.le (le_of_lt hω) 4

/-- Tail of a centered mean. -/
theorem mean_tail (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ b) (hV : ∫ x, φ x ^ 2 ∂P ≤ V) (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) : (Measure.pi fun _ : Fin n => P)
      {X | t < |(∑ i, φ (X i)) / n - ∫ x, φ x ∂P|} ≤
      ENNReal.ofReal ((4 * V ^ 2 / n ^ 2 + 12 * b ^ 2 * V / n ^ 3) / t ^ 4) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set c := ∫ x, φ x ∂P with hc
  set ψ : α → ℝ := fun x => φ x - c with hψd
  have hψ : Measurable ψ := hφ.sub_const _
  have hcb : |c| ≤ b := mean_abs hb
  have hψb (x : α) : |ψ x| ≤ 2 * b := (abs_sub _ _).trans (by linarith [hb x])
  have h0 : ∫ x, ψ x ∂P = 0 := by
    rw [hψd, integral_sub (bdd_int hφ hb) (integrable_const _)]; simp [hc]
  have h2 : ∫ x, ψ x ^ 2 ∂P ≤ V := (mean_sq hφ hb).2.trans hV
  have h20 : 0 ≤ ∫ x, ψ x ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have i2 : Integrable (fun x => ψ x ^ 2) P := bdd_int (b := (2 * b) ^ 2) (hψ.pow_const 2) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hψb x) 2
  have h4 : ∫ x, ψ x ^ 4 ∂P ≤ 4 * b ^ 2 * V := by
    calc _ ≤ ∫ x, 4 * b ^ 2 * ψ x ^ 2 ∂P := by
          refine integral_mono (bdd_int (b := (2 * b) ^ 4) (hψ.pow_const 4) fun x => by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hψb x) 4) (i2.const_mul _) fun x => ?_
          have h3 := pow_le_pow_left₀ (abs_nonneg _) (hψb x) 2
          rw [sq_abs] at h3
          dsimp only
          nlinarith [sq_nonneg (ψ x)]
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have e (X : Fin n → α) : (∑ i, φ (X i)) / n - c = (∑ i, ψ (X i)) / n := by
    simp only [hψd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  simp only [e]
  have hSm : Measurable fun X : Fin n → α => ∑ i, ψ (X i) := by fun_prop
  refine tail_four (hSm.div_const _).aemeasurable (bdd_int (b := (n * (2 * b) / n) ^ 4)
    ((hSm.div_const _).pow_const 4) fun X => ?_) ht ?_
  · rw [abs_pow, abs_div, abs_of_pos hn']
    exact pow_le_pow_left₀ (by positivity) (by gcongr; exact sum_abs_le hψb X) 4
  · simp only [div_pow]
    rw [integral_div, div_le_iff₀ (by positivity)]
    refine (sum_four hψ hψb h0 n).trans ?_
    calc _ ≤ 4 * (n:ℝ) ^ 2 * V ^ 2 + 3 * n * (4 * b ^ 2 * V) := by gcongr
      _ = _ := by field_simp; ring

end OracleCount.RegularSecond.Spline
