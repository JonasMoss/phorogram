module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

/-! # A sharp example for the tree width inequality

See oracle/notes/knot-stein.md, "Sharpness and negative excess noise at
a fixed count". Among n independent midpoint contrasts leave out the
one of smallest observed magnitude. Pairing the two signs before
integrating the minimum gives an O(n⁻²) upper bound on the group loss
in excess of the equal-width risk. -/

open ProbabilityTheory MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.Knot
namespace Sharp

private abbrev γ : Measure ℝ := gaussianReal 0 1
private abbrev a : ℝ := √3
private abbrev φ := gaussianPDFReal 0 1

private def tail (y : ℝ) := γ.real {z | y ≤ |a + z|}

private theorem hφ (y : ℝ) : 0 < φ y := gaussianPDFReal_pos _ _ _ one_ne_zero

private theorem density {x y : ℝ} (h : x^2 ≤ y^2) : φ y ≤ φ x := by
  simp only [φ, gaussianPDFReal, sub_zero, NNReal.coe_one]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

-- For the positive part of the paired integrand only a compact interval matters.
private theorem tail_le {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 2*a) :
    tail y ≤ exp (-(φ a * y)) := by
  have hm : MeasurableSet {z : ℝ | y ≤ |a + z|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hs : Ioo (-a) (y-a) ⊆ {z : ℝ | y ≤ |a + z|}ᶜ := by
    intro z hz
    change ¬ y ≤ |a + z|
    rw [not_le, abs_of_pos (by linarith [hz.1] : 0 < a+z)]
    linarith [hz.2]
  have h₁ : y * φ a = ∫ _ : ℝ in Ioo (-a) (y-a), φ a := by
    rw [setIntegral_const, Real.volume_real_Ioo, sub_neg_eq_add, sub_add_cancel,
      max_eq_left hy, smul_eq_mul]
  have h₂ : (∫ z : ℝ in Ioo (-a) (y-a), φ z) ≤ γ.real (Ioo (-a) (y-a)) := by
    rw [Measure.real_def, gaussianReal_apply_eq_integral _ one_ne_zero]
    rw [ENNReal.toReal_ofReal (integral_nonneg (fun z => (hφ z).le))]
  have h₃ : y * φ a ≤ 1 - tail y := by
    rw [h₁, tail, ← probReal_compl_eq_one_sub hm]
    refine le_trans ?_ (h₂.trans (measureReal_mono hs))
    apply setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioo
    intro z hz
    exact density (sq_le_sq.mpr (by
      rw [abs_of_nonneg (show 0 ≤ a by unfold a; positivity), abs_le]
      exact ⟨hz.1.le, by linarith [hz.2]⟩))
  linarith [Real.add_one_le_exp (-(φ a * y))]

private def weighted (k : ℕ) (y : ℝ) :=
  φ (y-a) * (tail |y| ^ k * (3 - (y-a)^2))

/-- The signed density difference is of first order in y. This cancels
one extra power of y compared with bounding a single sign. -/
private theorem pair {y : ℝ} (hy : 0 ≤ y) :
    φ (y-a) * (3 - (y-a)^2) + φ (-y-a) * (3 - (-y-a)^2) ≤
      (12*φ 0) * y^2 := by
  have ha : 0 < a := by unfold a; positivity
  have ha2 : a^2 = 3 := Real.sq_sqrt (by norm_num)
  have h : φ (-y-a) = φ (y-a) * exp (-(2*a*y)) := by
    simp only [φ, gaussianPDFReal, sub_zero, NNReal.coe_one]
    rw [mul_assoc _ _ (exp _), ← Real.exp_add]
    congr 2
    ring
  have h' : φ (y-a) - φ (-y-a) ≤ φ (y-a) * (2*a*y) := by
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2*a*y))) (hφ (y-a)).le]
  calc
    _ = (2*a*y) * (φ (y-a) - φ (-y-a)) - y^2*(φ (y-a) + φ (-y-a)) := by
      linear_combination -(φ (y-a) + φ (-y-a)) * ha2
    _ ≤ (2*a*y) * (φ (y-a) * (2*a*y)) := by
      apply le_trans (sub_le_self _ (mul_nonneg (sq_nonneg _)
        (add_pos (hφ _) (hφ _)).le))
      exact mul_le_mul_of_nonneg_left h' (by positivity)
    _ = 12 * φ (y-a) * y^2 := by linear_combination 4 * y^2 * φ (y-a) * ha2
    _ ≤ _ := by gcongr; exact density (by simp [sq_nonneg])

private theorem weighted_le (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    weighted k y + weighted k (-y) ≤
      (12*φ 0) * (y^2 * exp (-((k : ℝ)*φ a*y))) := by
  have ha : 0 ≤ a := by unfold a; positivity
  have ha2 : a^2 = 3 := Real.sq_sqrt (by norm_num)
  have ht : 0 ≤ tail y := measureReal_nonneg
  unfold weighted
  rw [abs_neg, abs_of_nonneg hy]
  by_cases hu : y ≤ 2*a
  · have h₁ := pow_le_pow_left₀ ht (tail_le hy hu) k
    rw [← Real.exp_natCast_mul, show (k:ℝ) * -(φ a*y) = -((k : ℝ)*φ a*y) by ring] at h₁
    calc
      _ = (φ (y-a) * (3 - (y-a)^2) + φ (-y-a) * (3 - (-y-a)^2)) * tail y ^ k := by ring
      _ ≤ _ := by
        rw [← mul_assoc (12 * φ 0)]
        exact mul_le_mul (pair hy) h₁ (by positivity)
          (mul_nonneg (mul_nonneg (by norm_num) (hφ 0).le) (sq_nonneg _))
  · have hu' := le_of_not_ge hu
    apply le_trans (b := 0)
    · refine add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hφ _).le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_))
        (mul_nonpos_of_nonneg_of_nonpos (hφ _).le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_))
      · nlinarith [mul_nonneg (sub_nonneg.mpr hu') hy]
      · nlinarith [mul_nonneg ha hy, sq_nonneg y]
    · exact mul_nonneg (mul_nonneg (by norm_num) (hφ _).le) (by positivity)

private theorem gamma_three {r : ℝ} (hr : 0 < r) :
    ∫ y : ℝ in Ioi 0, y^2 * exp (-(r*y)) = (1/r)^3 * 2 := by
  have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 3) hr
  have h₃ : Real.Gamma 3 = 2 := by
    convert Real.Gamma_nat_eq_factorial 2 using 1 <;> norm_num
  norm_num [h₃, show (3:ℝ) - 1 = 2 by norm_num] at H
  simpa using H

private theorem row_le (k : ℕ) (hk : 1 ≤ k) :
    (∫ z : ℝ, tail |a + z| ^ k * (3 - z^2) ∂γ) ≤
      (12 * φ 0) * ((1/((k:ℝ)*φ a))^3*2) := by
  have hk' : 0 < (k:ℝ)*φ a := mul_pos (by exact_mod_cast hk) (hφ a)
  have hi : (∫ z : ℝ, tail |a + z| ^ k * (3-z^2) ∂γ) = ∫ y : ℝ, weighted k y := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
    rw [← integral_sub_right_eq_self (fun z : ℝ =>
      φ z * (tail |a+z| ^ k * (3-z^2))) a]
    simp only [weighted, add_sub_cancel]
  rw [hi]
  by_cases h : Integrable (weighted k) volume
  · have g := gamma_three hk'
    have hg : IntegrableOn (fun y : ℝ => y^2 * exp (-((k:ℝ)*φ a*y))) (Ioi 0) := by
      by_contra hn
      rw [integral_undef hn] at g
      exact (ne_of_gt (show 0 < (1/((k:ℝ)*φ a))^3*2 by positivity)) g.symm
    have hneg := integral_comp_neg_Ioi (0:ℝ) (weighted k)
    rw [neg_zero] at hneg
    rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi h, compl_Ioi, ← hneg]
    rw [← integral_add h.integrableOn h.comp_neg.integrableOn, ← g, ← integral_const_mul]
    refine setIntegral_mono_on (h.integrableOn.add h.comp_neg.integrableOn)
      (hg.const_mul _) measurableSet_Ioi ?_
    intro y hy
    exact weighted_le k (le_of_lt hy)
  · rw [integral_undef h]
    exact mul_nonneg (mul_nonneg (by norm_num) (hφ _).le) (by positivity)

private abbrev sample (n : ℕ) := Measure.pi fun _ : Fin n => γ
variable {n : ℕ}

private def wins (i : Fin n) : Set (Fin n → ℝ) :=
  {z | ∀ j, (a + z i)^2 ≤ (a + z j)^2}

private def row (i : Fin n) := (wins i).indicator fun z => 3 - (z i)^2

private theorem win_meas (i : Fin n) : MeasurableSet (wins i) := by
  rw [wins, ofPred_forall]
  exact MeasurableSet.iInter (fun j => measurableSet_le (by fun_prop) (by fun_prop))

private theorem row_integrable (i : Fin n) : Integrable (row i) (sample n) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq
  have h' : Integrable (fun z : Fin n → ℝ => (z i)^2) (sample n) :=
    (measurePreserving_eval (fun _ : Fin n => γ) i).integrable_comp_of_integrable h
  exact ((integrable_const 3).sub h').indicator (win_meas i)

-- Conditional on one coordinate x, the other n independent coordinates
-- must each exceed |a+x| in observed magnitude.
private theorem row_slice (i : Fin (n+1)) (x : ℝ) :
    (∫ z : Fin n → ℝ, row i (i.insertNth (α := fun _ => ℝ) x z) ∂sample n)
      = tail |a+x| ^ n * (3 - x^2) := by
  let S := {t : ℝ | |a+x| ≤ |a+t|}
  let T := univ.pi fun _ : Fin n => S
  have hm : MeasurableSet T :=
    MeasurableSet.univ_pi fun j => measurableSet_le (by fun_prop) (by fun_prop)
  have he (z : Fin n → ℝ) :
      i.insertNth (α := fun _ => ℝ) x z ∈ wins i ↔ z ∈ T := by
    simp only [wins, T, S, mem_ofPred_eq, Fin.insertNth_apply_same, mem_pi, mem_univ,
      forall_true_left, sq_le_sq]
    constructor
    · intro h j
      simpa using h (i.succAbove j)
    · intro h j
      by_cases hc : j = i
      · simp [hc]
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hc
      simpa using h l
  have hr (z : Fin n → ℝ) :
      row i (i.insertNth (α := fun _ => ℝ) x z) = T.indicator (fun _ => 3 - x^2) z := by
    by_cases h : z ∈ T
    · rw [row, indicator_of_mem ((he z).mpr h), indicator_of_mem h, Fin.insertNth_apply_same]
    · rw [row, indicator_of_notMem (mt (he z).mp h), indicator_of_notMem h]
  simp_rw [hr]
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, Measure.real_def, sample,
    Measure.pi_pi]
  simp [tail, Measure.real_def, S]

private theorem row_integral (i : Fin (n+1)) :
    (∫ z, row i z ∂sample (n+1)) = ∫ x : ℝ, tail |a+x| ^ n * (3 - x^2) ∂γ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => γ) i).symm
  rw [← h.integral_comp']
  erw [integral_prod _ (h.integrable_comp_of_integrable (row_integrable i))]
  exact integral_congr_ae (ae_of_all _ (row_slice i))

private theorem no_tie {i j : Fin (n+1)} (hij : j ≠ i) :
    ∀ᵐ z ∂sample (n+1), (a+z i)^2 ≠ (a+z j)^2 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
  have h : ∀ᵐ z ∂γ.prod (sample n), (a+z.1)^2 ≠ (a+z.2 k)^2 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr (ae_of_all _ ?_)
    · exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    intro x
    have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
    have h := (measurePreserving_eval (fun _ : Fin n => γ) k).quasiMeasurePreserving
    filter_upwards [h.ae (γ.ae_ne x), h.ae (γ.ae_ne (-x - 2*a))] with z h₁ h₂
    change z k ≠ x at h₁
    change z k ≠ -x - 2*a at h₂
    intro he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hc|hc
    · apply h₁
      linarith
    · apply h₂
      linarith
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => γ) i).quasiMeasurePreserving.ae h

private theorem selector_eq (I : (Fin (n+1) → ℝ) → Fin (n+1))
    (hI : ∀ (z : Fin (n+1) → ℝ) j, (a + z (I z))^2 ≤ (a + z j)^2) :
    (fun z => 3 - (z (I z))^2) =ᵐ[sample (n+1)] fun z => ∑ i, row i z := by
  have h : ∀ᵐ z ∂sample (n+1), ∀ i j, j ≠ i → (a+z i)^2 ≠ (a+z j)^2 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : j = i
    · simp [hij]
    · exact (no_tie hij).mono fun _ hz _ => hz
  filter_upwards [h] with z hz
  rw [Finset.sum_eq_single (I z)]
  · rw [row, indicator_of_mem (show z ∈ wins (I z) from hI z)]
  · intro j _ hj
    have hn : z ∉ wins j := fun hj' => hz (I z) j hj (le_antisymm (hI z j) (hj' (I z)))
    exact indicator_of_notMem hn _
  · simp

end Sharp

open Sharp in
/-- A selector need not be assumed measurable. The minimum is unique almost surely. -/
theorem sharp_integrable {n : ℕ} (I : (Fin n → ℝ) → Fin n)
    (hI : ∀ (z : Fin n → ℝ) j, (√3 + z (I z))^2 ≤ (√3 + z j)^2) :
    Integrable (fun z => 3 - (z (I z))^2) (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  cases n with
  | zero => exact (I fun _ => 0).elim0
  | succ n =>
    exact (integrable_finsetSum _ (fun i _ => row_integrable i)).congr (selector_eq I hI).symm

open Sharp in
/-- With n independent candidate midpoint splits, omitting the one
of smallest squared empirical contrast increases expected loss by
at most C/n². This holds for any resolution of ties. -/
theorem sharp_upper : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
    ∀ (I : (Fin n → ℝ) → Fin n),
    (∀ (z : Fin n → ℝ) j, (√3 + z (I z))^2 ≤ (√3 + z j)^2) →
    (∫ z, (3 - (z (I z))^2) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ≤
      C / (n:ℝ)^2 := by
  have h₀ := hφ 0
  have ha := hφ a
  refine ⟨192 * φ 0 / (φ a)^3, by positivity, ?_⟩
  rintro (_|n) hn I hI
  · omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast show 1 ≤ n by omega
  have hn₀ : (0:ℝ) < n := by linarith
  rw [integral_congr_ae (selector_eq I hI),
    integral_finsetSum _ (fun i _ => row_integrable i)]
  simp_rw [row_integral]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (row_le n (by omega)) (by positivity))
  push_cast
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1)
    (show (n:ℝ)+1 ≤ 2*n by linarith) 3
  field_simp
  nlinarith

end OracleCount.Knot
