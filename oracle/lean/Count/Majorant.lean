module

public import Count.Charges

/-! Uniform domination for arbitrary histograms under a shared cap on
the realized loss. No selection of a maximizing histogram is needed. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

/-- One integrable upper bound on all occupied counts under a common
samplewise budget on n times the loss. The constant depends only on A. -/
theorem occupied_majorant (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 →
    ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) →
    Integrable D (iidLaw linearLaw n) → (∫ X, D X ∂iidLaw linearLaw n) ≤ A*T →
    ∃ U : (Fin n → ℝ) → ℝ, Measurable U ∧ (∀ X, 0 ≤ U X) ∧
      Integrable U (iidLaw linearLaw n) ∧ (∫ X, U X ∂iidLaw linearLaw n) ≤ C*T^2 ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ allowed B, PartitionOn allowed B →
        (n:ℝ)*totalLoss X B ≤ D X → (occupied X B:ℝ) ≤ U X := by
  obtain ⟨M,hM,h⟩ := dyadic_charges
  refine ⟨10*(2+4*A) + 20*M, by positivity, ?_⟩
  intro n T hT hn D hm h0 hi he
  obtain ⟨d,J,K,hd,hk,hk0,hki,hk4,hc⟩ := h n T hT hn
  let R (X : Fin n → ℝ) := 2*T + 4*D X
  have ht : 1 ≤ T := by linarith
  have hr (X) : 0 ≤ R X := by unfold R; linarith [h0 X]
  have hri : Integrable R (iidLaw linearLaw n) :=
    (integrable_const _).add (hi.const_mul _)
  have hre : (∫ X, R X ∂iidLaw linearLaw n) ≤ (2+4*A)*T := by
    unfold R
    rw [integral_add (integrable_const _) (hi.const_mul _)]
    simp only [integral_const,probReal_univ,one_smul,integral_const_mul]
    linarith only [he]
  have hb (j : ℕ) (_ : j < J+1) : ((2^(d+j):ℕ):ℝ) ≤ 2*T*2^j := by
    push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  obtain ⟨U,hum,hui,hue,hul⟩ := leaf_sum (K := K) ht hM hb hk hk0 hki hk4
    (show Measurable R from measurable_const.add (measurable_const.mul hm)) hr hri hre
  refine ⟨U,hum,?_,hui,hue,?_⟩
  · intro X
    simpa using hul X (fun _ => ∅) (fun _ _ => by simpa using hr X)
  · filter_upwards [hc] with X hx
    intro allowed B hp hD
    obtain ⟨L,hL,hc'⟩ := hx allowed B hp
    exact hc'.trans (hul X L fun j hj => (hL j hj).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD (by norm_num))))

/-- Use the actual nonnegative cube root to express the final powers of n. -/
theorem cube_scale (n : ℕ) :
    let T := (n:ℝ) ^ (1/3:ℝ)
    0 ≤ T ∧ (n:ℝ) = T^3 ∧ T^2 = (n:ℝ) ^ (2/3:ℝ) := by
  dsimp
  refine ⟨by positivity,?_,?_⟩
  · rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  · rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num

end OracleCount
