module
public import GridCounts.VisitOsc
public import GridCounts.VisitMoment
import Mathlib.Tactic

/-! # Oscillations on all descendants of a block

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Take the fourth
moment bound for the sixteenth powers of local oscillations. Their
sixteenth roots grow by at most 41/40 per generation. The resulting
envelope has a uniformly bounded 32nd moment.
-/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_oscillation_tree :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n d k J : ℕ) (T : ℝ), 0 < T → (n:ℝ) = T^3 → 1 ≤ d → k < 2^d →
      1 ≤ (n:ℝ)*width (d+J) →
      ∃ W : (Fin n → ℝ) → ℝ, Measurable W ∧ (∀ X, 0 ≤ W X) ∧
        Integrable (fun X => W X ^ 32) (iidLaw linearLaw n) ∧
        (∫ X, W X ^ 32 ∂iidLaw linearLaw n) ≤ A ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ j ≤ J, ∀ l ∈ descendants k j,
          ∀ y ∈ Icc (left (d+j) l) (right (d+j) l),
          |batchZ n T (sampleTimes n X) (T*y) - batchZ n T (sampleTimes n X) (T*left (d+j) l)| ≤
            (41/40:ℝ)^j * W X * √(T * width (d+j)) := by
  obtain ⟨M,hM,h⟩ := visit_oscillation 64
  refine ⟨1+3*M,by positivity,?_⟩
  intro n d k J T hT hn hd hk hJ
  have hcell (j : ℕ) (hj : j ≤ J) (l : ℕ) (hl : l ∈ descendants k j) :=
    h n (d+j) l T hT hn (by omega) (descendant_lt hk hl) (hJ.trans
      (mul_le_mul_of_nonneg_left (width_anti.antitone (by omega)) (Nat.cast_nonneg _)))
  choose! V hVm _ hVi hVb hVa using hcell
  let P (j l : ℕ) (X : Fin n → ℝ) := V j l X ^ 16
  have he (j l : ℕ) (X : Fin n → ℝ) : P j l X ^ 4 = V j l X ^ 64 := by
    unfold P
    rw [← pow_mul]
  obtain ⟨U,hUm,hU₀,hUi,hUb,hUv⟩ := visit_fourth (m := J) (descendants k) P hM
    (fun j _ => (descendants_card k j).le)
    (fun j hj l hl => (hVm j hj l hl).pow_const _)
    (fun j hj l hl => by simp only [he]; exact hVi j hj l hl)
    (fun j hj l hl => by simp only [he]; exact hVb j hj l hl)
  let W (X : Fin n → ℝ) := U X ^ ((↑(16:ℕ):ℝ)⁻¹)
  have hWm : Measurable W := hUm.pow_const _
  have hW₀ (X) : 0 ≤ W X := rpow_nonneg (hU₀ X) _
  have hWe (X) : W X ^ 16 = U X := rpow_inv_natCast_pow (hU₀ X) (by decide)
  have hWb (X) : W X ^ 32 ≤ 1+U X ^ 4 := by
    rw [show 32 = 16*2 by decide,pow_mul,hWe]
    nlinarith [sq_nonneg (1-U X^2)]
  have hI : Integrable (fun X => 1+U X ^ 4) (iidLaw linearLaw n) := (integrable_const _).add hUi
  have hWi : Integrable (fun X => W X ^ 32) (iidLaw linearLaw n) :=
    hI.mono' (hWm.pow_const _).aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (pow_nonneg (hW₀ X) _)]
      exact hWb X)
  refine ⟨W,hWm,hW₀,hWi,(integral_mono hWi hI hWb).trans ?_,?_⟩
  · rw [integral_add (integrable_const _) hUi,integral_const,probReal_univ,one_smul]
    exact add_le_add le_rfl hUb
  · refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => ae_all_iff.mpr fun l =>
      ae_all_iff.mpr fun hl => ?_
    filter_upwards [hVa j hj l hl] with X hX y hy
    refine (hX y hy).trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
    refine le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0)
      (mul_nonneg (by positivity) (hW₀ X)) ?_
    rw [mul_pow,hWe,pow_right_comm]
    exact (hUv j hj l hl X).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (hU₀ X))

end OracleCount.GridCone
