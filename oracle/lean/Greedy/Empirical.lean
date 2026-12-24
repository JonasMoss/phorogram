import Greedy.WithOne
import Greedy.Line
import GeneralPilot.Basic

/-!
# Rescaling the count envelope on a deterministic window

The bound includes two units of slack in the count, so one observation
can be reassigned at each endpoint. A window of width u in rescaled
units has probability at most A u / T. We require only T² u ≥ 1.
-/

open MeasureTheory Filter OracleCount OracleCount.GeneralPilot GreedyLimits GreedyRisk
open scoped Topology
noncomputable section
namespace GreedyEmpirical

variable {f : ℝ → ℝ} {n : ℕ}

/-- Uniform count control in a physical interval [p,q], divided by T. -/
def Counts (f : ℝ → ℝ) (X : Fin n → ℝ) (p q R : ℝ) : Prop :=
  ∀ l r : ℝ, p ≤ l → l ≤ r → r ≤ q →
    |(n:ℝ) * massErr (ext f) X l r| + 2 ≤ R * scale n

structure Window (f : ℝ → ℝ) (n : ℕ) (A u p q : ℝ) : Prop where
  left : 0 ≤ p
  ordered : p ≤ q
  right : q ≤ 1
  width : prim (ext f) q - prim (ext f) p ≤ A*u / scale n

def Bound (f : ℝ → ℝ) (A M : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ u p q : ℝ, 0 < u → 1 ≤ scale n ^ 2 * u →
    Window f n A u p q →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧
      Integrable (fun X => R X ^ 32) (sampleLaw f n) ∧
      (∫ X, R X ^ 32 ∂sampleLaw f n) ≤ M * u^16 ∧
      ∀ᵐ X ∂sampleLaw f n, Counts f X p q (R X)

theorem cube (n : ℕ) : scale n ^ 3 = (n:ℝ) := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem root_pow {x : ℝ} (hx : 0 ≤ x) : (x^(1/32:ℝ))^32 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

/-- A deterministic transform of the original envelope. -/
theorem count_le {v K T : ℝ} (hk : 0 ≤ K) (ht : 0 < T) (hv : v^32 ≤ K) :
    |v|+2 ≤ ((2^32*(K + 2^32))^(1/32:ℝ)/T) * T := by
  rw [div_mul_cancel₀ _ ht.ne']
  have h := root_pow (by positivity : 0 ≤ (2:ℝ)^32*(K+2^32))
  apply le_of_pow_le_pow_left₀ (by decide : (32:ℕ) ≠ 0) (by positivity)
  rw [h]
  calc
    _ ≤ (2 * max |v| 2)^32 := pow_le_pow_left₀ (by positivity)
      (by linarith only [le_max_left |v| (2:ℝ),le_max_right |v| (2:ℝ)]) _
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total |v| 2 with h|h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left hk
      · rw [max_eq_left h, (show Even 32 by decide).pow_abs]
        exact hv.trans (le_add_of_nonneg_right (by positivity))

def Raw (f : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧ Integrable K (sampleLaw f n) ∧
      (∫ X, K X ∂sampleLaw f n) ≤ M * (n * (prim (ext f) q - prim (ext f) p) + 1)^16 ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        (n * massErr (ext f) X l r)^32 ≤ K X

private theorem mean_bound {T A u m M y : ℝ} (ht : 0 < T) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hu : 1 ≤ T^2*u) (hw : m ≤ A*u/T) (hy : y ≤ M * (T^3*m+1)^16) :
    2^32 * (y + 2^32) / T^32 ≤ (2^32 * (M*(A+1)^16 + 2^32)) * u^16 := by
  have he : T^3*m + 1 ≤ (A+1)*(T^2*u) := by
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ ht).mp hw) (sq_nonneg T),hu]
  have he' := hy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 16) hM)
  have h2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hu (n := 16))
    (by norm_num : (0:ℝ) ≤ 2^32)
  rw [mul_one] at h2
  apply (div_le_iff₀ (by positivity : (0:ℝ) < T^32)).mpr
  refine (mul_le_mul_of_nonneg_left (add_le_add he' h2) (by norm_num : (0:ℝ) ≤ 2^32)).trans_eq ?_
  rw [mul_pow (A+1),← mul_assoc M,← add_mul,← mul_assoc, mul_pow (T^2),← pow_mul]
  ring

theorem rescale (hf : H1Density f) {M : ℝ} (hM : 0 ≤ M) (h : Raw f M) (A : ℝ) :
    Bound f A (2^32 * (M*(A+1)^16 + 2^32)) := by
  intro n hn u p q _ hu hw
  have hp := hf.prob
  obtain ⟨K,_,hk,hi,hm,ha⟩ := h n hn p q hw.left hw.ordered hw.right
  have ht := scale_pos (by omega : 0 < n)
  let R := fun X => ((2^32 * (K X + 2^32))^(1/32:ℝ)/scale n)
  have hr (X) : R X ^ 32 = 2^32 * (K X + 2^32) / scale n ^ 32 := by
    have := hk X
    unfold R
    rw [div_pow, root_pow (by positivity)]
  refine ⟨R,fun X => by have := hk X; unfold R; positivity,?_,?_,?_⟩
  · simp_rw [hr]
    exact (((hi.add (integrable_const _)).const_mul _).div_const _)
  · simp_rw [hr]
    rw [integral_div,integral_const_mul,integral_add hi (integrable_const _)]
    simp only [integral_const,probReal_univ,one_smul]
    apply mean_bound ht (sub_nonneg.mpr (hf.dens.mono hw.ordered)) hM hu hw.width
    rw [cube]
    exact hm
  · filter_upwards [ha] with X hX l r hl hlr hrq
    exact count_le (hk X) ht (hX l r hl hlr hrq)

end GreedyEmpirical
