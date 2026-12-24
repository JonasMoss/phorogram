module

public import FrequencyRule.Free

/-! # The mean of the errors without a bound on the bins

`free_step`: for one sample size, a random variable that bounds the loss of all minimizers over all
partitions, and its mean. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk

/-! ### Bounds for means -/

/-- u is integrable with mean at most c. -/
def MeanLE {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (u : Ω → ℝ) (c : ℝ) : Prop :=
  Integrable u ν ∧ ∫ ω, u ω ∂ν ≤ c

namespace MeanLE
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {u z : Ω → ℝ} {c d : ℝ}

theorem add (hu : MeanLE ν u c) (hz : MeanLE ν z d) : MeanLE ν (fun ω => u ω + z ω) (c + d) :=
  ⟨hu.1.add hz.1, (integral_add hu.1 hz.1).trans_le (add_le_add hu.2 hz.2)⟩

theorem const_mul (hu : MeanLE ν u c) {k : ℝ} (hk : 0 ≤ k) : MeanLE ν (fun ω => k * u ω) (k * c) :=
  ⟨hu.1.const_mul k, (integral_const_mul k u).trans_le (mul_le_mul_of_nonneg_left hu.2 hk)⟩

theorem const [IsProbabilityMeasure ν] (c : ℝ) : MeanLE ν (fun _ => c) c :=
  ⟨integrable_const c, by simp⟩

theorem sum {ι : Type*} {s : Finset ι} {u : ι → Ω → ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, MeanLE ν (u i) (c i)) : MeanLE ν (fun ω => ∑ i ∈ s, u i ω) (∑ i ∈ s, c i) :=
  ⟨integrable_finsetSum _ fun i hi => (h i hi).1,
    (integral_finsetSum _ fun i hi => (h i hi).1).trans_le (Finset.sum_le_sum fun i hi => (h i hi).2)⟩

/-- The mean from the second moment. -/
theorem of_sq [IsProbabilityMeasure ν] (hm : Measurable u) (h : MeanLE ν (fun ω => u ω ^ 2) c)
    {t : ℝ} (ht : 0 < t) : MeanLE ν u ((c / t + t) / 2) := by
  have hle (ω : Ω) : |u ω| ≤ 1/(2*t) * u ω ^ 2 + t/2 := by
    have h1 : 0 ≤ (|u ω| - t) ^ 2 / (2*t) := by positivity
    have h2 : (|u ω| - t) ^ 2 / (2*t) = 1/(2*t) * u ω ^ 2 + t/2 - |u ω| := by
      rw [← sq_abs (u ω)]; field_simp; ring
    linarith
  have hb := (h.const_mul (by positivity : 0 ≤ 1/(2*t))).add (const (ν := ν) (t/2))
  have hi : Integrable u ν := hb.1.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  refine ⟨hi, ((integral_mono hi hb.1 fun ω => (le_abs_self _).trans (hle ω)).trans hb.2).trans_eq ?_⟩
  field_simp

end MeanLE

/-! ### All windows -/

variable {f : ℝ → ℝ} {n : ℕ} {Λ τ κ s : ℝ}

theorem window_family (h : H1Density f) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ J : ℕ,
    (2:ℝ) ^ J ≤ cbrt n → ∃ (V : ℕ → (Fin n → ℝ) → ℝ) (D : ℕ → (Fin n → ℝ) → ℝ → ℝ),
      ∀ j ≤ J, WindowBound f (2 ^ j * (1 / cbrt n)) C (V j) (D j) := by
  obtain ⟨C, hC, H⟩ := exists_window h
  refine ⟨C, hC, fun n hn J hJ => ?_⟩
  have hT1 := cbrt_ge_one (by omega : 1 ≤ n)
  have hT := zero_lt_one.trans_le hT1
  have hex (j : ℕ) : ∃ (V : (Fin n → ℝ) → ℝ) (D : (Fin n → ℝ) → ℝ → ℝ),
      j ≤ J → WindowBound f (2 ^ j * (1 / cbrt n)) C V D := by
    by_cases hj : j ≤ J
    · obtain ⟨V, D, hVD⟩ := H n hn (2 ^ j * (1 / cbrt n)) (by
        rw [cbrt_cube n]
        have h1 : 1 / cbrt n ^ 3 ≤ 1 / cbrt n :=
          one_div_le_one_div_of_le hT (le_self_pow₀ hT1 (by norm_num))
        exact h1.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two))) (by
        rw [mul_one_div, div_le_one hT]
        exact (pow_le_pow_right₀ one_le_two hj).trans hJ)
      exact ⟨V, D, fun _ => hVD⟩
    · exact ⟨fun _ => 0, fun _ _ => 0, fun h => (hj h).elim⟩
  choose V D hVD using hex
  exact ⟨V, D, hVD⟩

/-- The energy of the derivative. -/
def slopeSq (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, deriv f x ^ 2

theorem slopeSq_nonneg (f : ℝ → ℝ) : 0 ≤ slopeSq f :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _

/-- **One sample size.** Here ζ bounds the mean of m/n^{1/3}, and π₀ the scaled risk of the cosine
series with m frequencies. -/
theorem free_step (h : H1Density f) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ {Λ s κ θ τ ζ π₀ u₀ : ℝ}
    {i J : ℕ}, 8 ≤ Λ → 0 < s → s ≤ 1/4 → 0 ≤ κ → 0 < θ → 0 ≤ τ →
    7000 * Λ ^ 2 * (2 ^ i) ^ 2 ≤ (2 ^ J) ^ 2 → (2:ℝ) ^ J ≤ cbrt n →
    ∀ {a : ℝ → ℝ}, (∀ A, Short (2 ^ J * (1 / cbrt n)) A →
      ∑ e ∈ A, ∫ x in e.1..e.2, (slopeF f x - a e.1) ^ 2 ≤ κ) →
    ∀ {W : (Fin n → ℝ) → ℝ}, (∀ X, 0 ≤ W X) →
      MeanLE (sampleLaw f n) (fun X => cbrt n ^ 2 * W X) u₀ →
      (∀ X, ∃ C, Short (2 ^ J * (1 / cbrt n)) C ∧ histLoss f X C ≤ W X) →
    ∀ {m : (Fin n → ℝ) → ℕ}, (∀ X, (m X : ℝ) ≤ cbrt n) →
      MeanLE (sampleLaw f n) (fun X => (m X : ℝ) / cbrt n) ζ →
      MeanLE (sampleLaw f n) (fun X => cbrt n ^ 2 * sqDist (linPilot (cosKer (m X)) X) f) π₀ →
    ∃ U : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ U X) ∧
      MeanLE (sampleLaw f n) (fun X => cbrt n ^ 2 * U X)
        ((1 + 7 * s + 8 / Λ) * u₀ + 8 / Λ * (slopeSq f + 2 * (2 ^ J) ^ 2 * κ + C) +
          40 * Λ ^ 2 / s * (32 * Real.pi ^ 2 * (θ * (C * (2 ^ J) ^ 2) + (1/θ + (2 ^ J) ^ 4 *
            slopeSq f) * ζ) + 4 * π₀ + (2 * (cbrt n ^ 2 * τ) + 400 * (2 ^ i) ^ 2 * κ) +
              C / 2 ^ i)) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B, FreeFit X (m X) Λ τ B → histLoss f X B ≤ U X := by
  have hp := sampleLaw_prob h
  obtain ⟨C, hC, H⟩ := window_family h
  refine ⟨1536 * (C + 1), by positivity, fun n hn {Λ s κ θ τ ζ π₀ u₀ i J} hΛ hs hs1 hκ hθ hτ hiJ hJ
    {a} ha {W} hW0 hW hWC {m} hm hZ hP => ?_⟩
  obtain ⟨V, D, hVD⟩ := H n hn J hJ
  have hΛ0 : 0 < Λ := by linarith
  have hT := zero_lt_one.trans_le (cbrt_ge_one (by omega : 1 ≤ n))
  have hG := slopeSq_nonneg f
  have hiJ' : i ≤ J := by
    by_contra hc
    have h1 : (2:ℝ) ^ J ≤ 2 ^ i := pow_le_pow_right₀ one_le_two (not_le.mp hc).le
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 0 < ((2:ℝ) ^ i) ^ 2 := by positivity
    have h4 : (1:ℝ) ≤ Λ ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  let Y (j : ℕ) (X : Fin n → ℝ) : ℝ := cbrt n ^ 4 * V j X
  have hY0 (j : ℕ) (hj : j ≤ J) (X) : 0 ≤ Y j X := mul_nonneg (by positivity) ((hVD j hj).V_nonneg X)
  have hY2 (j : ℕ) (hj : j ≤ J) : MeanLE (sampleLaw f n) (fun X => Y j X ^ 2) (C * (2 ^ j) ^ 2) := by
    have h1 : MeanLE (sampleLaw f n) (fun X => V j X ^ 2) _ := ⟨(hVD j hj).int, (hVD j hj).mean⟩
    have h2 := h1.const_mul (by positivity : 0 ≤ cbrt n ^ 8)
    have e1 : (fun X => cbrt n ^ 8 * V j X ^ 2) = fun X => Y j X ^ 2 := by
      funext X; simp only [Y]; ring
    have e2 : cbrt n ^ 8 * (C * (2 ^ j * (1 / cbrt n) / n) ^ 2) = C * (2 ^ j) ^ 2 := by
      rw [cbrt_cube n, show cbrt (n:ℕ) = cbrt n from rfl]; field_simp
    rwa [e1, e2] at h2
  have hY1 (j : ℕ) (hj : j ≤ J) : MeanLE (sampleLaw f n) (Y j) ((C + 1) / 2 * 2 ^ j) := by
    have h1 := (hY2 j hj).of_sq ((hVD j hj).meas_V.const_mul _) (by positivity : (0:ℝ) < 2 ^ j)
    have e : (C * (2 ^ j) ^ 2 / 2 ^ j + 2 ^ j) / 2 = (C + 1) / 2 * (2:ℝ) ^ j := by field_simp
    rwa [e] at h1
  let Z (X : Fin n → ℝ) : ℝ := (m X : ℝ) / cbrt n
  let P (X : Fin n → ℝ) : ℝ := cbrt n ^ 2 * sqDist (linPilot (cosKer (m X)) X) f
  have hZ0 (X) : 0 ≤ Z X := by positivity
  have hZ1 (X) : Z X ≤ 1 := (div_le_one hT).mpr (hm X)
  have hP0 (X) : 0 ≤ P X := mul_nonneg (by positivity) (sqDist_nonneg _ _)
  let Q (X : Fin n → ℝ) : ℝ := slopeSq f + 2 * (2 ^ J) ^ 2 * κ +
    768 * ∑ j ∈ Finset.range (J+1), 1 / (2 ^ j) ^ 2 * Y j X
  let R (X : Fin n → ℝ) : ℝ := 32 * Real.pi ^ 2 * (θ * Y J X ^ 2 + (1/θ + (2 ^ J) ^ 4 *
    slopeSq f) * Z X) + 4 * P X + (2 * (cbrt n ^ 2 * τ) + 400 * (2 ^ i) ^ 2 * κ) +
      8 / (2 ^ i) ^ 2 * Y i X
  let M : ℝ := 40 * Λ ^ 2 / s
  have hM : 0 ≤ M := by positivity
  have hQ : MeanLE (sampleLaw f n) Q (slopeSq f + 2 * (2 ^ J) ^ 2 * κ + 1536 * (C + 1)) := by
    have h1 := (MeanLE.const (ν := sampleLaw f n) (slopeSq f + 2 * (2 ^ J) ^ 2 * κ)).add
      ((MeanLE.sum (s := Finset.range (J+1)) fun j hj => (hY1 j (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hj))).const_mul (by positivity : (0:ℝ) ≤ 1 / (2 ^ j) ^ 2)).const_mul
          (by norm_num : (0:ℝ) ≤ 768))
    refine ⟨h1.1, h1.2.trans (add_le_add_right ?_ _)⟩
    have e (j : ℕ) : 1 / ((2:ℝ) ^ j) ^ 2 * ((C + 1) / 2 * 2 ^ j) = (C + 1) / 2 * (1/2) ^ j := by
      rw [one_div_pow]; field_simp
    simp_rw [e]
    rw [← Finset.mul_sum]
    have h2 := geom_sum_mul (1/2:ℝ) (J+1)
    have h3 : 0 < (1/2:ℝ) ^ (J+1) := by positivity
    have h4 : ∑ j ∈ Finset.range (J+1), (1/2:ℝ) ^ j ≤ 2 := by linarith
    nlinarith
  have hR : MeanLE (sampleLaw f n) R (32 * Real.pi ^ 2 * (θ * (C * (2 ^ J) ^ 2) +
      (1/θ + (2 ^ J) ^ 4 * slopeSq f) * ζ) + 4 * π₀ + (2 * (cbrt n ^ 2 * τ) +
        400 * (2 ^ i) ^ 2 * κ) + 8 / (2 ^ i) ^ 2 * ((C + 1) / 2 * 2 ^ i)) :=
    (((((hY2 J le_rfl).const_mul hθ.le).add (hZ.const_mul (by positivity))).const_mul
      (by positivity)).add (hP.const_mul (by norm_num))).add (MeanLE.const _) |>.add
        ((hY1 i hiJ').const_mul (by positivity))
  let U (X : Fin n → ℝ) : ℝ := ((1 + 7 * s + 8 / Λ) * (cbrt n ^ 2 * W X) + 8 / Λ * Q X +
    M * R X) / cbrt n ^ 2
  have hQ0 (X) : 0 ≤ Q X := by
    have : 0 ≤ ∑ j ∈ Finset.range (J+1), 1 / ((2:ℝ) ^ j) ^ 2 * Y j X := Finset.sum_nonneg fun j hj =>
      mul_nonneg (by positivity) (hY0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) X)
    simp only [Q]; positivity
  have hR0 (X) : 0 ≤ R X := by
    have h1 := hZ0 X
    have h2 := hP0 X
    have h3 := hY0 i hiJ' X
    simp only [R]; positivity
  refine ⟨U, fun X => ?_, ?_, ?_⟩
  · have h1 := hW0 X
    have h2 := hQ0 X
    have h3 := hR0 X
    simp only [U]; positivity
  · have e : (fun X => cbrt n ^ 2 * U X) = fun X => (1 + 7 * s + 8 / Λ) * (cbrt n ^ 2 * W X) +
        8 / Λ * Q X + M * R X := by
      funext X; simp only [U]; field_simp
    rw [e]
    have k := ((hW.const_mul (by positivity : 0 ≤ 1 + 7 * s + 8 / Λ)).add
      (hQ.const_mul (by positivity : 0 ≤ 8 / Λ))).add (hR.const_mul hM)
    refine ⟨k.1, k.2.trans ?_⟩
    have h1 : 8 / ((2:ℝ) ^ i) ^ 2 * ((C + 1) / 2 * 2 ^ i) ≤ 1536 * (C + 1) / 2 ^ i := by
      have e1 : 8 / ((2:ℝ) ^ i) ^ 2 * ((C + 1) / 2 * 2 ^ i) = 4 * (C + 1) / 2 ^ i := by
        field_simp; ring
      rw [e1]; gcongr; norm_num
    refine add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add ?_ h1) hM) _
    have h2 : C ≤ 1536 * (C + 1) := by linarith
    gcongr
  have hreg := h.dens.reg n
  rw [h.law_ext] at hreg
  have hnear : ∀ᵐ X ∂sampleLaw f n, ∀ j, j ≤ J → ErrBound f X (2 ^ j * (1 / cbrt n)) (D j X) := by
    refine ae_all_iff.mpr fun j => ?_
    by_cases hj : j ≤ J
    · filter_upwards [(hVD j hj).near] with X hX _ using hX
    · exact ae_of_all _ fun X h => (hj h).elim
  filter_upwards [hnear, hreg] with X hX hr B hB
  obtain ⟨A, hA, hAW⟩ := hWC X
  have k := free_compare h (by omega : 0 < n) (fun i => Ioo_subset_Ico_self (hr.mem i))
    (by positivity : 0 < 1 / cbrt n) hΛ hiJ hX (fun j hj => (hVD j hj).memLp X)
    (fun j hj => (hVD j hj).sq_le X) ha hs hs1 hτ hB hA
  have e1 : cbrt n ^ 2 * scoreErr f (1 / cbrt n) J κ (fun j => V j X) = Q X := by
    rw [scoreErr, slopeF_int (e := (0,1)) (fun y _ => y ^ 2) le_rfl zero_lt_one le_rfl]
    simp only [Q, Y, slopeSq, mul_add, Finset.mul_sum]
    congr 1
    · congr 1 <;> field_simp
    · exact Finset.sum_congr rfl fun j _ => by field_simp
  have e2 : cbrt n ^ 2 * freeErr f X (1 / cbrt n) i J (m X) τ κ (fun j => V j X) ≤ R X := by
    have hy := hY0 J le_rfl X
    have hz := hZ0 X
    have hz1 := hZ1 X
    have hz2 : Z X ^ 2 ≤ Z X := by nlinarith
    have a1 : Z X ^ 2 * Y J X ≤ θ * Y J X ^ 2 + 1/θ * Z X := by
      have h1 : 0 ≤ Z X * (θ * Y J X - 1) ^ 2 / θ := by positivity
      have h2 : Z X * (θ * Y J X - 1) ^ 2 / θ =
          Z X * (θ * Y J X ^ 2) - 2 * (Z X * Y J X) + 1/θ * Z X := by field_simp; ring
      rw [h2] at h1
      have h3 : Z X * (θ * Y J X ^ 2) ≤ θ * Y J X ^ 2 := mul_le_of_le_one_left (by positivity) hz1
      have h4 : Z X ^ 2 * Y J X ≤ Z X * Y J X := mul_le_mul_of_nonneg_right hz2 hy
      have h5 : 0 ≤ Z X * Y J X := by positivity
      linarith
    have a2 : Z X ^ 2 * ((2 ^ J) ^ 4 * slopeSq f) ≤ Z X * ((2 ^ J) ^ 4 * slopeSq f) :=
      mul_le_mul_of_nonneg_right hz2 (by positivity)
    have a3 : cbrt n ^ 2 * freeErr f X (1 / cbrt n) i J (m X) τ κ (fun j => V j X) =
        32 * Real.pi ^ 2 * (Z X ^ 2 * Y J X + Z X ^ 2 * ((2 ^ J) ^ 4 * slopeSq f)) + 4 * P X +
          (2 * (cbrt n ^ 2 * τ) + 400 * (2 ^ i) ^ 2 * κ) + 8 / (2 ^ i) ^ 2 * Y i X := by
      simp only [freeErr, lowErr, Z, Y, P, slopeSq]
      field_simp
      ring
    rw [a3]
    simp only [R]
    have := mul_le_mul_of_nonneg_left (add_le_add a1 a2)
      (by positivity : 0 ≤ 32 * Real.pi ^ 2)
    linarith
  simp only [U]
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_left k (sq_nonneg (cbrt n))).trans ?_
  have k1 := mul_le_mul_of_nonneg_left hAW
    (by positivity : 0 ≤ (1 + 7 * s + 8 / Λ) * cbrt n ^ 2)
  have k2 := mul_le_mul_of_nonneg_left e2 hM
  rw [← e1]
  simp only [M] at k2 ⊢
  linarith

end OracleCount.FrequencyRule
