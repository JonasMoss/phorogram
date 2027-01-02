module

public import RegularSecond.LineGap.Rates2
public import RegularSecond.Upper.Mesh
public import RegularSecond.Upper.Xi
public import RegularSecond.Upper.Local

/-! # The noise is at least (1-δ)/(nh), for all grids at once

A finite region carries the mass 1-δ/2, and there the shortfall is small by `Upper.block_weak`. No
tail condition is needed. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Upper

variable {f : ℝ → ℝ} {F : ℝ}

theorem peak_le (hF : ∀ x, f x ≤ F) (i : ℤ) : peak f i ≤ F :=
  csSup_le ⟨_, mem_image_of_mem f (left_mem_Icc.mpr (by linarith))⟩ (by rintro _ ⟨y, _, rfl⟩; exact hF y)

/-- The noise from the shortfall over a region. -/
theorem noise_low (hf : WeakDensity f) {I : Finset ℤ} {δ : ℝ} (hI : ∑' i, pm f i - ∑ i ∈ I, pm f i ≤ δ)
    (hs : Summable (pm f)) {n : ℕ} (hn : 0 < n) {h a : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (X : Fin n → ℝ) :
    1 / (n * h) - noise f h a X ≤ shortfall f h a X (region I) / (n * h) ^ 2 + δ / (n * h) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi := dens_integrable_weak (a := a) hf hh X
  have h2 := hasSum_pieces hi
  have h3 : HasSum (fun i => pm f i / (n * h)) ((∑' i, pm f i) / (n * h)) := hs.hasSum.div_const _
  rw [← integral_dens_weak hf hh X, ← setIntegral_dens hh hn X, setIntegral_region hi]
  have h4 := sum_le_hasSum I (f := fun i => pm f i / (n * h) - ∫ x in piece i, dens f h a X x)
    (fun i _ => sub_nonneg.2 (dens_piece_le_weak hf hh h1 X i)) (h3.sub h2)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at h4
  have h5 : ((∑' i, pm f i) - ∑ i ∈ I, pm f i) / (n * h) ≤ δ / (n * h) := by gcongr
  rw [sub_div] at h5
  linarith

theorem noise_floor (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hF0 : 0 < F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n : ℕ} {X x m : ℝ}, Big X x n (Real.log n) m → K ≤ X →
      ∃ A : Set (Fin n → ℝ), sampleLaw f n A ≤ ENNReal.ofReal (K / x) ∧ MeasurableSet A ∧
        ∀ Y ∉ A, ∀ h a, 1 / x ^ 40 ≤ h → h ≤ 1 / x → (1 - δ) / (n * h) ≤ noise f h a Y := by
  have hs : Summable (pm f) := summable_wide hf.integrable
  have hpm := pm_nonneg_weak hf
  obtain ⟨I, hI⟩ := (hs.hasSum.eventually (lt_mem_nhds (sub_lt_self (∑' i, pm f i)
    (half_pos hδ)))).exists
  obtain ⟨C, hC, hb⟩ := block_weak hf hF
  set S := ∑ i ∈ I, pm f i
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hpm i
  obtain ⟨R, hR⟩ := (I.image fun i : ℤ => |(i:ℝ)| + 1).bddAbove
  set R' := max R 0
  have hR' (i) (hi : i ∈ I) : (0:ℝ) - R' ≤ i ∧ (i:ℝ) + 1 ≤ 0 + R' := by
    have h1 : |(i:ℝ)| + 1 ≤ R := hR (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
    have h2 : R ≤ R' := le_max_left _ _
    constructor <;> linarith [neg_abs_le (i:ℝ), le_abs_self (i:ℝ)]
  set K0 := 6 * F * S + 2 * S + 1
  have hK0 : 0 < K0 := by positivity
  refine ⟨max C (max R' (max F (max (16 * C ^ 2 * K0 / δ ^ 2) (16 * F / δ)))),
    hC.trans (le_max_left _ _), fun {n X x m} hbig hX => ?_⟩
  simp only [max_le_iff] at hX
  obtain ⟨X1, X2, X3, X4, X5⟩ := hX
  have hx := hbig.x0
  have hx1 := hbig.x1
  have hn := hbig.n0
  have hn1 : 0 < n := by exact_mod_cast hn
  have hXx := hbig.large
  have hxn : x ≤ n := by rw [hbig.pow]; exact le_self_pow₀ hx1 (by norm_num)
  have hexp : exp (Real.log n) = n := exp_log hn
  have hl := hbig.l0
  obtain ⟨A, hAm, hA, hAb⟩ := hb (n := n) (I := I) (c := 0) (R := R') (s := Real.log n) (Φ := F) hn1
    hbig.log1 hexp.ge (le_max_right _ _) (by rw [hexp]; linarith) (by rw [hexp]; linarith)
    hR' (fun i _ => peak_le hF i) hF0.le
  have hprob := hf.isProbability_sample n
  refine ⟨A, ?_, hAm, fun Y hY h a h1 h2 => ?_⟩
  · rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (hA.trans ?_)
    rw [exp_neg, hexp, ← div_eq_mul_inv]
    have : C ≤ max C (max R' (max F (max (16 * C ^ 2 * K0 / δ ^ 2) (16 * F / δ)))) := le_max_left _ _
    exact div_le_div₀ (by linarith) this hx hxn
  · have hh : 0 < h := lt_of_lt_of_le (by positivity) h1
    have hhn : 1 / (n:ℝ) ≤ h := by
      refine le_trans ?_ h1
      rw [hbig.pow]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hx1 (by norm_num))
    have hx' : 1 / x ≤ 1 := by rw [div_le_one hx]; exact hx1
    have h3 := hAb Y hY h a hhn (h2.trans hx')
    have h4 := noise_low (I := I) (δ := δ / 2) (a := a) hf (by linarith) hs hn1 hh (h2.trans hx') Y
    -- the spread
    have hsp : spread f n I h ≤ n ^ 2 * (K0 / x) := by
      have e1 : ∑ i ∈ I, peak f i * pm f i ≤ F * S := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (peak_le hF i) (hpm i)
      have e0 : 0 ≤ ∑ i ∈ I, peak f i * pm f i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (peak_nonneg_weak hf i) (hpm i)
      have e2 : (n:ℝ) ≤ n ^ 2 * (1 / x) := by
        rw [mul_one_div, le_div_iff₀ hx, pow_two]; gcongr
      have e3 : (1:ℝ) ≤ n ^ 2 * (1 / x) := (show (1:ℝ) ≤ n by exact_mod_cast hn1).trans e2
      calc _ ≤ 6 * n ^ 2 * (1 / x) * (F * S) + 2 * (n ^ 2 * (1 / x)) * S + n ^ 2 * (1 / x) := by
            unfold spread; gcongr
        _ = _ := by simp only [K0]; ring
    have h5 : C * √(Real.log n * spread f n I h) ≤ δ / 4 * n := by
      have e : √(Real.log n * spread f n I h) ≤ δ * n / (4 * C) := by
        refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have e1 := hbig.Kl X4
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at e1
        calc _ ≤ Real.log n * (n ^ 2 * (K0 / x)) := by gcongr
          _ = (16 * C ^ 2 * K0 * Real.log n) * (n ^ 2 / (16 * C ^ 2 * x)) := by field_simp
          _ ≤ (x * δ ^ 2) * (n ^ 2 / (16 * C ^ 2 * x)) := by gcongr
          _ = _ := by field_simp; norm_num
      calc _ ≤ C * (δ * n / (4 * C)) := by gcongr
        _ = _ := by field_simp
    have h6 : 4 * h * F ≤ δ / 4 := by
      rw [div_le_iff₀ hδ] at X5
      have : h * x ≤ 1 := by rwa [le_div_iff₀ hx] at h2
      have : 16 * F ≤ x * δ := X5.trans (by gcongr)
      have h7 : h * (16 * F) ≤ h * (x * δ) := by gcongr
      nlinarith
    have h7 : shortfall f h a Y (region I) ≤ δ / 2 * (n * h) := by
      calc _ ≤ h * (C * √(Real.log n * spread f n I h)) + n * h * (4 * h * F) :=
            h3.trans (le_of_eq (by ring))
        _ ≤ h * (δ / 4 * n) + n * h * (δ / 4) := by gcongr
        _ = _ := by ring
    have h8 : shortfall f h a Y (region I) / (n * h) ^ 2 ≤ δ / 2 / (n * h) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ δ / 2 * (n * h) * (n * h) := by gcongr
        _ = _ := by ring
    have h9 : (1 - δ) / (n * h) = 1 / (n * h) - (δ / 2 / (n * h) + δ / 2 / (n * h)) := by ring
    rw [h9]; linarith

end OracleCount.RegularSecond.LineGap
