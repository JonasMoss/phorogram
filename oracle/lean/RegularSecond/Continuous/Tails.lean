module
public import RegularSecond.Continuous.Moments

/-! # High moment tails for the linear and degenerate terms -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open Spline

variable {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {n p : ℕ} {φ : α → ℝ} {q : α → α → ℝ} {b R V : ℝ}

theorem tail_power (he : Even p) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → ℝ} (hU : AEMeasurable U μ)
    (hi : Integrable (fun ω => U ω ^ p) μ) {B t : ℝ} (ht : 0 < t) (h : ∫ ω, U ω ^ p ∂μ ≤ B) :
    μ {ω | t < |U ω|} ≤ ENNReal.ofReal (B / t ^ p) := by
  have h1 := mul_meas_ge_le_lintegral₀ (μ := μ) (f := fun ω => ENNReal.ofReal (U ω ^ p))
    (hU.pow_const p).ennreal_ofReal (ENNReal.ofReal (t ^ p))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => he.pow_nonneg _)] at h1
  have htp : 0 < t ^ p := by positivity
  rw [ENNReal.ofReal_div_of_pos htp, ENNReal.le_div_iff_mul_le (.inl (by simpa using htp))
    (.inl ENNReal.ofReal_ne_top), mul_comm]
  refine (mul_le_mul_right ?_ _).trans (h1.trans (ENNReal.ofReal_le_ofReal h))
  refine measure_mono fun ω hω => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← he.pow_abs (U ω)]
  exact pow_le_pow_left₀ ht.le (le_of_lt hω) p

theorem linear_tail (hp : 2 ≤ p) (he : Even p) (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ b)
    (hV : ∫ x, φ x ^ 2 ∂P ≤ V) (hn : 0 < n) {t B : ℝ} (ht : 0 < t) (hB : 0 < B) (hb' : 2*b ≤ B)
    (hv : 2 * coeff p * n * V ≤ B^2) :
    (Measure.pi fun _ : Fin n => P) {X | t < |(∑ i, φ (X i)) / n - ∫ x, φ x ∂P|} ≤
      ENNReal.ofReal ((B/n/t)^p) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set c := ∫ x, φ x ∂P with hc
  set ψ : α → ℝ := fun x => φ x - c with hψd
  have hψ : Measurable ψ := hφ.sub_const _
  have hcb : |c| ≤ b := mean_abs hb
  have hψb (x : α) : |ψ x| ≤ 2 * b := (abs_sub _ _).trans (by linarith [hb x])
  have h0 : ∫ x, ψ x ∂P = 0 := by
    rw [hψd, integral_sub (bdd_int hφ hb) (integrable_const _)]; simp [hc]
  have h2 : ∫ x, ψ x ^ 2 ∂P ≤ V := (mean_sq hφ hb).2.trans hV
  have e (X : Fin n → α) : (∑ i, φ (X i)) / n - c = (∑ i, ψ (X i)) / n := by
    simp only [hψd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  simp only [e]
  have hSm : Measurable fun X : Fin n → α => ∑ i, ψ (X i) := by fun_prop
  rw [div_pow]
  refine tail_power he (hSm.div_const _).aemeasurable
    (pow_int (hSm.div_const _) (b := n*(2*b)/n) (fun X => ?_) _) ht ?_
  · rw [abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right (sum_abs_le hψb X) hn'.le
  · simp only [div_pow]
    rw [integral_div]
    refine div_le_div_of_nonneg_right (sum_moment hp he hψ hB (fun x => (hψb x).trans hb')
      h0 hn ?_ le_rfl) (by positivity)
    exact (mul_le_mul_of_nonneg_left h2 (by unfold coeff; positivity)).trans hv

theorem core_tail (hp : 2 ≤ p) (he : Even p) (h : Bdd P q b R)
    (hn : 0 < n) {t T B : ℝ} (ht : 0 < t) (hT : 1 ≤ T)
    (hT' : 2 * coeff p * n ≤ T^2) (hB : 0 < B) (hb' : 8*b ≤ B)
    (hv : 2 * coeff p * n * (16*R) ≤ B^2) :
    (Measure.pi fun _ : Fin n => P) {X | t < |pairSum (core P q) X / n ^ 2|} ≤
      ENNReal.ofReal ((T*B/n^2/t)^p) := by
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
  have hcm : Measurable fun X : Fin n → α => pairSum (core P q) X := by
    unfold pairSum
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const
    · have h3 : Measurable fun Y : Fin n → α => (Y i, Y j) := by fun_prop
      exact h.core_meas.comp h3
  rw [div_pow]
  refine tail_power he (hcm.div_const _).aemeasurable
    (pow_int (hcm.div_const _) (b := n*(n*(4*b))/n^2) (fun X => ?_) _) ht ?_
  · rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2)]
    exact div_le_div_of_nonneg_right (pairSum_abs h.core_abs X) (by positivity)
  · simp only [div_pow]
    rw [integral_div]
    refine div_le_div_of_nonneg_right (pair_moment h.core_meas hp he h.core_abs h.core_col
      h.core_row hn hT hT' hB (by linarith) (fun x => ?_)) (by positivity)
    exact (mul_le_mul_of_nonneg_left (hR x) (by unfold coeff; positivity)).trans hv

end OracleCount.RegularSecond.Continuous
