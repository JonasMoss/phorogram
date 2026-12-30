module
public import RegularSecond.AIC.Crowding

/-! # A summable envelope for all crowded grids beyond n^4
See oracle/notes/regular-ranking.md section 15.3. -/
open MeasureTheory Filter Real
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

variable {n m : ℕ} {f f' : ℝ → ℝ}

theorem cover_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : ℕ → Ω → ℝ) (b : ℕ → ℝ)
    (hi : ∀ m, Integrable (Y m) μ) (h0 : ∀ m x, 0 ≤ Y m x)
    (hb : ∀ m, (∫ x, Y m x ∂μ) ≤ b m) (hs : Summable b) :
    ∃ D : Ω → ℝ, Integrable D μ ∧ (∀ x, 0 ≤ D x) ∧
      (∀ᵐ x ∂μ, ∀ m, Y m x ≤ D x) ∧ (∫ x, D x ∂μ) ≤ ∑' m, b m := by
  let E := fun x => ∑' m, ENNReal.ofReal (Y m x)
  have hm (m : ℕ) := (hi m).aemeasurable.ennreal_ofReal
  have he : AEMeasurable E μ := AEMeasurable.tsum hm
  have hu := Summable.of_nonneg_of_le (fun m => integral_nonneg (h0 m)) hb hs
  have eq : (∫⁻ x, E x ∂μ) = ENNReal.ofReal (∑' m, ∫ x, Y m x ∂μ) := by
    unfold E
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (.of_forall (h0 _))]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun m => integral_nonneg (h0 m)) hu).symm
  have fin : (∫⁻ x, E x ∂μ) ≠ ∞ := by rw [eq]; exact ENNReal.ofReal_ne_top
  have ae := ae_lt_top' he fin
  refine ⟨fun x => (E x).toReal, integrable_toReal_of_lintegral_ne_top he fin,
    fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · filter_upwards [ae] with x hx m
    rw [← ENNReal.toReal_ofReal (h0 m x)]
    exact ENNReal.toReal_mono hx.ne (le_tsum (fun j => ENNReal.ofReal (Y j x)) m)
  · rw [integral_toReal he ae, eq,
      ENNReal.toReal_ofReal (tsum_nonneg fun m => integral_nonneg (h0 m))]
    exact hu.tsum_le_tsum hb hs

theorem fine_envelope (hf : UnitH1 f f') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
    ∃ D : (Fin n → ℝ) → ℝ, Integrable D (sampleLaw f n) ∧ (∀ X, 0 ≤ D X) ∧
      (∀ᵐ X ∂sampleLaw f n, ∀ m : ℕ, n^4 < m → X ∈ crowded 8 m n → (m:ℝ) ≤ D X) ∧
      (∫ X, D X ∂sampleLaw f n) ≤ C / (n:ℝ)^4 := by
  obtain ⟨F,hF,hb⟩ := hf.bounded
  let A := (8*F)^16
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨A * ∑' m : ℕ, 1/(m:ℝ)^2, by positivity, fun n hn => ?_⟩
  have := hf.isProbability_sample n
  let Y := fun m : ℕ => if n^4 < m then (crowded 8 m n).indicator
    (fun _ => (m:ℝ)) else (fun _ => (0:ℝ))
  have hi (m : ℕ) : Integrable (Y m) (sampleLaw f n) := by
    unfold Y
    split
    · exact (integrable_const _).indicator (crowded_measurable _ _ _)
    · exact integrable_zero _ _ _
  have h0 (m : ℕ) (X : Fin n → ℝ) : 0 ≤ Y m X := by
    unfold Y
    split
    · exact Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) X
    · exact le_rfl
  have h (m : ℕ) : (∫ X, Y m X ∂sampleLaw f n) ≤ A/(n:ℝ)^4 * (1/(m:ℝ)^2) := by
    unfold Y
    split
    next hm =>
      have hmn : (n:ℝ)^4 < m := by exact_mod_cast hm
      have hm' : 0 < m := by omega
      have hp := crowded_bound hf (by linarith : 0 ≤ F) hb hm' n 8
      have hq := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
      rw [ENNReal.toReal_ofReal (by positivity)] at hq
      rw [integral_indicator_const _ (crowded_measurable _ _ _), smul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg m)).trans ?_
      norm_num only [Nat.cast_ofNat, Nat.reduceMul]
      have h5 := pow_le_pow_left₀ (by positivity) hmn.le 5
      rw [← pow_mul] at h5
      calc
        _ = A/(n:ℝ)^4 * (1/(m:ℝ)^2) * ((n:ℝ)^20 / (m:ℝ)^5) := by
          unfold A
          field_simp
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr h5)
    next => simp; positivity
  have hs := (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (A/(n:ℝ)^4)
  obtain ⟨D,i,p,b,e⟩ := cover_sum Y _ hi h0 h hs
  refine ⟨D,i,p,?_,e.trans_eq ?_⟩
  · filter_upwards [b] with X hX m hm hx
    simpa [Y,hm,hx] using hX m
  · rw [tsum_mul_left]; ring

end OracleCount.RegularSecond.AIC
