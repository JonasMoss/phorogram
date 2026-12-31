module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Summing the visit estimates over dyadic scales

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Cauchy–Schwarz
with geometric weights bounds the second moment of the sum without
requiring independence or measurability of the selected fit.
-/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem scale_geom (K : ℕ) : ∑ j ∈ Finset.range K, (3/4:ℝ)^j ≤ 4 := by
  rw [geom_sum_eq (by norm_num),div_le_iff_of_neg (by norm_num)]
  linarith [show 0 ≤ (3/4:ℝ)^K by positivity]

private theorem scale_square (K : ℕ) (U : ℕ → ℝ) :
    (∑ j ∈ Finset.range K, U j)^2 ≤ 4 * ∑ j ∈ Finset.range K, U j ^ 2 / (3/4:ℝ)^j := by
  have hs (j : ℕ) : 0 < (3/4:ℝ)^j := by positivity
  have he (j : ℕ) : √((3/4:ℝ)^j) * (U j / √((3/4:ℝ)^j)) = U j :=
    mul_div_cancel₀ _ (sqrt_pos.mpr (hs j)).ne'
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K) (fun j => √((3/4:ℝ)^j))
    (fun j => U j / √((3/4:ℝ)^j))
  have e (j : ℕ) : (U j / √((3/4:ℝ)^j))^2 = U j ^ 2 / (3/4:ℝ)^j := by
    rw [div_pow, Real.sq_sqrt (hs j).le]
  simp only [he,e,Real.sq_sqrt (hs _).le] at h
  exact h.trans (mul_le_mul_of_nonneg_right (scale_geom K)
    (Finset.sum_nonneg fun _ _ => by positivity))

theorem visit_scale_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : ℕ} {w H : ℝ} (I : Ω → ι → Prop) (visits : ℕ → Ω → ι → ℕ)
    (hw : 0 < w) (hH : 0 ≤ H)
    (h : ∀ j < K, ∃ U : Ω → ℝ, Measurable U ∧ (∀ x, 0 ≤ U x) ∧
      Integrable (fun x => U x ^ 2) μ ∧ (∫ x, U x ^ 2 ∂μ) ≤ H / ((2:ℝ)^j*w) ∧
      ∀ᵐ x ∂μ, ∀ i, I x i → (visits j x i:ℝ) ≤ U x) :
    ∃ V : Ω → ℝ, Measurable V ∧ (∀ x, 0 ≤ V x) ∧
      Integrable (fun x => V x ^ 2) μ ∧ (∫ x, V x ^ 2 ∂μ) ≤ 16*H/w ∧
      ∀ᵐ x ∂μ, ∀ i, I x i → ((∑ j ∈ Finset.range K, visits j x i:ℕ):ℝ) ≤ V x := by
  choose! U hUm hU0 hUi hUb hUa using h
  let V := fun x => ∑ j ∈ Finset.range K, U j x
  let W := fun j x => U j x ^ 2 / (3/4:ℝ)^j
  have hVm : Measurable V :=
    Finset.measurable_fun_sum _ fun j hj => hUm j (Finset.mem_range.mp hj)
  have hWi (j : ℕ) (hj : j ∈ Finset.range K) : Integrable (W j) μ :=
    (hUi j (Finset.mem_range.mp hj)).div_const _
  have hle (x) : V x ^ 2 ≤ 4 * ∑ j ∈ Finset.range K, W j x :=
    scale_square K (fun j => U j x)
  have hsum := (integrable_finsetSum _ hWi).const_mul (4:ℝ)
  have hVi : Integrable (fun x => V x ^ 2) μ :=
    hsum.mono' (hVm.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
  refine ⟨V,hVm,fun x => Finset.sum_nonneg fun j hj => hU0 j (Finset.mem_range.mp hj) x,
    hVi,?_,?_⟩
  · refine (integral_mono hVi hsum hle).trans ?_
    rw [integral_const_mul,integral_finsetSum _ hWi]
    have hterm (j : ℕ) (hj : j ∈ Finset.range K) :
        (∫ x, W j x ∂μ) ≤ (H/w)*(3/4:ℝ)^j := by
      unfold W
      rw [integral_div]
      refine (div_le_div_of_nonneg_right (hUb j (Finset.mem_range.mp hj))
        (by positivity : 0 ≤ (3/4:ℝ)^j)).trans ?_
      calc
        _ = (H/w)*(2/3:ℝ)^j := by
          rw [show (2/3:ℝ) = (2*(3/4:ℝ))⁻¹ by norm_num,inv_pow,mul_pow]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (by positivity)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [← Finset.mul_sum]
    calc
      _ ≤ 4*(H/w*4) := by gcongr; exact scale_geom K
      _ = _ := by ring
  · have hall := ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => hUa j hj
    filter_upwards [hall] with x hx i hi
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun j hj => hx j (Finset.mem_range.mp hj) i hi

end OracleCount.GridCone
