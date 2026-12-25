module

public import TameBins.EdgeDenseSlow
public import TameBins.EdgeSmall
public import TameBins.ZoneComp
import Mathlib.Tactic

/-!
# Dense cells: third moments

`Cubed Q Y D`: the third moment of `Y ≥ 0` is at most `D`. Sums keep this up to a factor
(`Cubed.add`). `Cubed.of_six` gives the third moment on an event from a sixth moment. `near_bound` is
the envelope of the zone, in the numbers `K` and `v` of units of the shell and of a part of it.
`var_near` compares the variances of two statistics.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge.Dense
open OracleCount (Batch poissonSample countIn)
open OracleCount.CLT (countField countField_le countField_mono)
open Zone (units unit)
open Rest (inside)

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {Y Z : Ω → ℝ} {S : Set Ω}
  {D' : Ω → ℝ} {A B D G R : ℝ} {f : ℝ → ℝ} {I : Set ℝ} {n : ℕ} {T a b : ℝ}

/-- `Y` is not negative, and its third moment is at most `D`. -/
structure Cubed (Q : Measure Ω) (Y : Ω → ℝ) (D : ℝ) : Prop where
  meas : Measurable Y
  nonneg : ∀ w, 0 ≤ Y w
  int : Integrable (fun w => Y w ^ 3) Q
  le : ∫ w, Y w ^ 3 ∂Q ≤ D

/-- A bound by an integrable function. -/
theorem Cubed.of_le {U : Ω → ℝ} (hm : Measurable Y) (h0 : ∀ w, 0 ≤ Y w) (hU : Integrable U Q)
    (h : ∀ w, Y w ^ 3 ≤ U w) (hA : ∫ w, U w ∂Q ≤ A) : Cubed Q Y A :=
  ⟨hm, h0, hU.mono' (hm.pow_const 3).aestronglyMeasurable (ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg (pow_nonneg (h0 w) 3)]; exact h w),
    (integral_mono_of_nonneg (ae_of_all _ fun w => pow_nonneg (h0 w) 3) hU (ae_of_all _ h)).trans hA⟩

theorem Cubed.add (h : Cubed Q Y A) (h' : Cubed Q Z B) :
    Cubed Q (fun w => Y w + Z w) (4 * (A + B)) := by
  refine .of_le (h.meas.add h'.meas) (fun w => add_nonneg (h.nonneg w) (h'.nonneg w))
    ((h.int.add h'.int).const_mul 4) (fun w => ?_) ?_
  · have := add_pow_le (h.nonneg w) (h'.nonneg w) 3
    norm_num at this ⊢; exact this
  · rw [integral_const_mul]
    have e := integral_add h.int h'.int
    simp only [Pi.add_apply] at e ⊢
    rw [e]
    linarith [h.le, h'.le]

theorem Cubed.mono (h : Cubed Q Y A) (hA : A ≤ B) : Cubed Q Y B :=
  ⟨h.meas, h.nonneg, h.int, h.le.trans hA⟩

theorem Cubed.const [IsProbabilityMeasure Q] (hA : 0 ≤ A) : Cubed Q (fun _ => A) (A ^ 3) :=
  ⟨measurable_const, fun _ => hA, integrable_const _, by simp⟩

theorem Cubed.memLp (h : Cubed Q Y A) : MemLp Y 3 Q := by
  refine (integrable_norm_rpow_iff h.meas.aestronglyMeasurable three_ne_zero ENNReal.ofNat_ne_top).1 ?_
  refine h.int.congr (ae_of_all _ fun w => ?_)
  simp only [Real.norm_of_nonneg (h.nonneg w)]
  norm_num

/-- The second moment, for a number `R` of the order of the third root of the bound. -/
theorem Cubed.sq [IsProbabilityMeasure Q] (h : Cubed Q Y (A * R ^ 3)) (hR : 0 < R) :
    Integrable (fun w => Y w ^ 2) Q ∧ ∫ w, Y w ^ 2 ∂Q ≤ (1 + A) * R ^ 2 := by
  have k (w) : Y w ^ 2 ≤ R ^ 2 + Y w ^ 3 / R := by
    have h0 := h.nonneg w
    have h3 : 0 ≤ Y w ^ 3 / R := by positivity
    rcases le_total (Y w) R with h1 | h1
    · linarith [pow_le_pow_left₀ h0 h1 2]
    · have : Y w ^ 2 ≤ Y w ^ 3 / R := by
        rw [le_div_iff₀ hR]; nlinarith [sq_nonneg (Y w)]
      linarith [sq_nonneg R]
  have hi : Integrable (fun w => R ^ 2 + Y w ^ 3 / R) Q := (integrable_const _).add (h.int.div_const _)
  refine ⟨hi.mono' (h.meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact k w
  · refine (integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) hi (ae_of_all _ k)).trans ?_
    rw [integral_add (integrable_const _) (h.int.div_const _), integral_const, integral_div]
    simp only [probReal_univ, one_smul]
    have : (∫ w, Y w ^ 3 ∂Q) / R ≤ A * R ^ 2 := by
      rw [div_le_iff₀ hR]
      calc _ ≤ A * R ^ 3 := h.le
        _ = _ := by ring
    linarith

/-- **The third moment on an event**, from the sixth one. -/
theorem Cubed.of_six [IsProbabilityMeasure Q] (hY : Measurable Y) (h0 : ∀ w, 0 ≤ Y w)
    (hL : MemLp Y 6 Q) (hS : MeasurableSet S) (hG : 0 < G) (hD : 0 < D)
    (h6 : ∫ w, Y w ^ 6 ∂Q ≤ A * G * D ^ 2) (hP : Q.real S * G ≤ B) :
    Cubed Q (S.indicator Y) ((A + B) * D) := by
  have hp := mul_pos hG hD
  have i6 : Integrable (fun w => Y w ^ 6) Q := by
    refine (hL.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun w => ?_)
    simp only [Real.norm_of_nonneg (h0 w)]
  have i2 : Integrable (S.indicator fun _ => G * D) Q := (integrable_const _).indicator hS
  refine .of_le (hY.indicator hS) (fun w => indicator_nonneg (fun _ _ => h0 _) w)
    ((i6.const_mul (G * D)⁻¹).add i2) (fun w => ?_) ?_
  · simp only [Pi.add_apply]
    have h6 := pow_nonneg (h0 w) 6
    by_cases hw : w ∈ S
    · simp only [indicator_of_mem hw]
      have e : (G * D)⁻¹ * Y w ^ 6 + G * D - 2 * Y w ^ 3 = (G * D)⁻¹ * (Y w ^ 3 - G * D) ^ 2 := by
        field_simp; ring
      have : 0 ≤ (G * D)⁻¹ * (Y w ^ 3 - G * D) ^ 2 := by positivity
      linarith [pow_nonneg (h0 w) 3]
    · simp only [indicator_of_notMem hw]
      rw [zero_pow three_ne_zero]; positivity
  · have e := integral_add (i6.const_mul (G * D)⁻¹) i2
    simp only [Pi.add_apply] at e ⊢
    rw [e, integral_const_mul, integral_indicator_const _ hS, smul_eq_mul]
    have e1 : (G * D)⁻¹ * ∫ w, Y w ^ 6 ∂Q ≤ A * D := by
      calc _ ≤ (G * D)⁻¹ * (A * G * D ^ 2) := by gcongr
        _ = _ := by field_simp
    have e2 : Q.real S * (G * D) ≤ B * D := by
      calc _ = Q.real S * G * D := by ring
        _ ≤ _ := by gcongr
    linarith

/-- **The variance of a statistic that is close to another one.** -/
theorem var_near [IsProbabilityMeasure Q] (hY : MemLp Y 2 Q) (hZ : MemLp Z 2 Q)
    (hD : Integrable D' Q) (h : ∀ᵐ w ∂Q, (Y w - Z w) ^ 2 ≤ D' w) :
    Var[Y; Q] ≤ 2 * Var[Z; Q] + 2 * ∫ w, D' w ∂Q := by
  set v := ∫ w, Z w ∂Q
  have i1 : Integrable (fun w => (Z w - v) ^ 2) Q := (hZ.sub (memLp_const v)).integrable_sq
  rw [← variance_sub_const hY.aestronglyMeasurable v, variance_eq_integral hZ.aemeasurable]
  refine (variance_le_expectation_sq (hY.aestronglyMeasurable.sub
    aestronglyMeasurable_const)).trans ?_
  have i2 : Integrable (fun w => 2 * (Z w - v) ^ 2 + 2 * D' w) Q :=
    (i1.const_mul 2).add (hD.const_mul 2)
  have e := integral_add (i1.const_mul 2) (hD.const_mul 2)
  simp only [integral_const_mul] at e
  rw [← e]
  refine integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) i2 (h.mono fun w hw => ?_)
  change (Y w - v) ^ 2 ≤ 2 * (Z w - v) ^ 2 + 2 * D' w
  nlinarith [sq_nonneg ((Y w - Z w) - (Z w - v))]

/-! ## The envelope in a shell -/

/-- **The envelope of a part `[a,b]` of the shell**, with `v` units, if the shell has `K` units. -/
theorem near_bound (hE : PoissonEnvelope) : ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (I : Set ℝ) (n : ℕ)
    (T a b v K : ℝ), Density f → Slow f I → 0 < n → T ∈ off I → 2 * T ∈ I → T ≤ a → b ≤ 2 * T →
    K = units n (f T) (f T / (5 * T)) T (2 * T) → 1 ≤ K → 1 ≤ v →
    b - a = v * unit n (f T) (f T / (5 * T)) →
      ∃ Y : Batch → ℝ, Measurable[countField (Icc a b)] Y ∧ (∀ w, 0 ≤ Y w) ∧
        MemLp Y 6 (poissonSample (law f) n) ∧
        ∫ w, Y w ^ 6 ∂poissonSample (law f) n ≤ C * (v ^ 2 * K ^ 2) ^ 3 ∧
        ∀ᵐ w ∂poissonSample (law f) n, ∀ I : Set ℝ, Icc a b ⊆ I → ∀ p e s,
          Opt (mass f n) I w.2 p e s → (inside (Icc a b) s : ℝ) ≤ Y w := by
  obtain ⟨C, hC, H⟩ := hE
  refine ⟨(125 * C) ^ 3, by positivity, fun f I n T a b v K hf hs hn hT hT2 ha hb hK hK1 hv hab => ?_⟩
  have hT0 : 0 < T := hT.2
  have hZ := shell_zone hs hT hT2
  have hφ := hZ.pos
  have hs0 := hZ.slope_pos
  have hℓ := Zone.unit_pos hn hφ hs0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : a < b := by nlinarith
  have hsub : Icc a b ⊆ Icc T (2 * T) := Icc_subset_Icc ha hb
  -- the number of observations
  have hmass : n * f T * (b - a) = 25 * v * K ^ 2 := by
    have h1 := lam_eq hs hn hT hT2
    rw [← hK, lam] at h1
    have h2 : T = K * unit n (f T) (f T / (5 * T)) := by
      rw [hK, units, div_mul_cancel₀ _ hℓ.ne']; ring
    set ℓ := unit n (f T) (f T / (5 * T))
    have h3 : K * (n * f T * ℓ) = K * (25 * K ^ 2) := by
      calc _ = K * ℓ * (n * f T) := by ring
        _ = T * (n * f T) := by rw [← h2]
        _ = _ := by rw [h1]; ring
    have h4 := mul_left_cancel₀ (by positivity) h3
    rw [hab]
    calc _ = v * (n * f T * ℓ) := by ring
      _ = _ := by rw [h4]; ring
  have hunits : units n (f T) (8 * (f T / (5 * T))) a b = 4 * v := by
    rw [Zone.units_eight hn hφ hs0, units, hab]; field_simp
  obtain ⟨Y, h1, h2, h3, -, h5, h6⟩ := H f n (f T) (8 * (f T / (5 * T))) a b hf hn hlt hφ
    (by positivity) (by
      have h1 : b - a ≤ T := by linarith
      calc 8 * (f T / (5 * T)) * (b - a) ≤ 8 * (f T / (5 * T)) * T := by gcongr
        _ = 8 / 5 * f T := by field_simp
        _ ≤ _ := by linarith)
    (fun x hx => ⟨hZ.low x (hsub hx), hZ.top x (hsub hx)⟩)
    fun x hx y hy => hZ.lip x (hsub hx) y (hsub hy)
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
  have h7 := h5 (by rw [hmass]; nlinarith)
  rw [hunits, hmass] at h7
  refine ⟨Y, h1, h2, h3, h7.trans ?_, h6⟩
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  have : C * (1 + 4 * v) * (25 * v * K ^ 2) ≤ C * (5 * v) * (25 * v * K ^ 2) := by
    gcongr; linarith
  linarith

end TameBins.Edge.Dense
