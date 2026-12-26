module

public import RegularSecond.LineValues.Edges
public import RegularSecond.LineValues.Rough

/-! # What a stage adds, and the increment made of two lenses -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues
open Values (size size_bounds size_near)

variable {φ r r' : ℝ → ℝ} {h a B δ p ρ κ C : ℝ} {n N j : ℕ} {θ θ₁ θ₂ η η₁ η₂ : ℝ → ℝ}

/-- The increment r of a stage: small, with mean 0, and supported in [p,ρ/2]. -/
structure Stage (B ρ δ : ℝ) (r r' : ℝ → ℝ) (p : ℝ) (N n : ℕ) : Prop where
  smooth : Smooth r r'
  mean : ∫ x, r x = 0
  supp : ∀ x ∉ Icc p (ρ / 2), r x = 0
  p0 : 0 < p
  pρ : p ≤ ρ / 2
  sup : ∀ x, |r x| ≤ δ
  small : ∫ x, r' x ^ 2 ≤ δ ^ 2
  two : 2 ≤ N
  large : 1 / δ ≤ N
  fine : 10 / 9 / N < p / 2
  pos : 0 < n
  size : |B * n / (6 * N ^ 3) - 1| ≤ δ

/-- The derivative of a function with bounded support has mean 0. -/
theorem mean_zero (hd : ∀ x, HasDerivAt φ (r x) x) (hr : Continuous r) {R : ℝ}
    (h0 : ∀ x, R < |x| → φ x = 0) (h1 : ∀ x, R < |x| → r x = 0) : ∫ x, r x = 0 := by
  have hs {u : ℝ → ℝ} (hu : Continuous u) (h : ∀ x, R < |x| → u x = 0) : Integrable u :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -R) (b := R)) fun x hx => by
        by_contra hc
        exact hx (h x (by by_contra h2; exact hc (abs_le.mp (not_lt.mp h2)))))
  exact integral_eq_zero_of_hasDerivAt_of_integrable hd (hs hr h1)
    (hs (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt) h0)

/-- $κ^2$ is a multiple of the gap. -/
theorem lead_gap (hN : 0 < N) (hj : 0 < j) (hh : 0 < h) : lead B N h - B / (12 * N ^ 2) * (3 - 16 / j ^ 4) =
    2 * (B / (24 * N ^ 3 * j ^ 4)) * gap (1 / (j:ℝ) ^ 2) (j ^ 2 * (N * h - 1)) / h := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  rw [lead, gap]; field_simp; ring

theorem hasDerivAt_pos (j N : ℕ) (x : ℝ) : HasDerivAt (LineValues.pos j N) (j * N) x := by
  have h := ((hasDerivAt_id' x).const_mul ((j:ℝ) * N)).sub_const ((j:ℝ) ^ 2)
  rw [mul_one] at h
  exact h

theorem deriv_two (h1 : ∀ w, HasDerivAt θ (θ₁ w) w) (h2 : ∀ w, HasDerivAt η (η₁ w) w) (κ : ℝ)
    (j N : ℕ) (x : ℝ) : HasDerivAt (fun x => κ * two θ η j (LineValues.pos j N x))
      (κ * (j * N) * two θ₁ η₁ j (LineValues.pos j N x)) x := by
  have a1 := (h1 _).comp x (hasDerivAt_pos j N x)
  have a2 := (h2 _).comp x ((hasDerivAt_pos j N x).sub_const ((j:ℝ) ^ 2))
  refine ((a1.add a2).const_mul κ).congr_deriv ?_
  rw [two]; ring

section
variable (H : Pair C j θ θ₁ θ₂ η η₁ η₂)
include H

/-- The support, for the profiles and their derivatives. -/
theorem Pair.supp (hN : 0 < N) {α β : ℝ → ℝ} (h1 : ∀ w, 1 < |w| → α w = 0)
    (h2 : ∀ w, 1 < |w| → β w = 0) {x : ℝ}
    (hx : x ∉ Icc (((j:ℝ) ^ 2 - 1) / (j * N)) ((2 * (j:ℝ) ^ 2 + 1) / (j * N))) :
    two α β j (LineValues.pos j N x) = 0 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hj : (0:ℝ) < j := by linarith [H.facts.1]
  have hp : (0:ℝ) < j * N := by positivity
  have f2 := H.facts.2.1
  by_contra hc
  have : |LineValues.pos j N x| ≤ 1 ∨ |LineValues.pos j N x - j ^ 2| ≤ 1 := by
    by_contra hd
    push Not at hd
    exact hc (by rw [two, h1 _ hd.1, h2 _ hd.2, add_zero])
  refine hx ⟨?_, ?_⟩
  · rw [div_le_iff₀ hp]
    rcases this with h | h <;> rw [LineValues.pos, abs_le] at h <;> linarith [h.1, h.2]
  · rw [le_div_iff₀ hp]
    rcases this with h | h <;> rw [LineValues.pos, abs_le] at h <;> linarith [h.1, h.2]

theorem Pair.smooth (hN : 0 < N) (hC : 0 ≤ C) (hκ : 0 ≤ κ) :
    Smooth (fun x => κ * (j * N) * two θ₁ η₁ j (LineValues.pos j N x))
      (fun x => κ * (j * N) * (j * N) * two θ₂ η₂ j (LineValues.pos j N x)) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hj : (0:ℝ) < j := by linarith [H.facts.1]
  have hp : (0:ℝ) < j * N := by positivity
  refine ⟨deriv_two H.left.d2 H.right.d2 _ j N, ⟨κ * (j * N) * (j * N) * (2 * C * (j * N)),
    by positivity, fun x y => ?_⟩, (2 * j ^ 2 + 1) / (j * N), by positivity, fun x hx => ?_⟩
  · rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), mul_assoc (κ * _ * _)]
    gcongr
    have e : LineValues.pos j N x - LineValues.pos j N y = j * N * (x - y) := by
      simp only [LineValues.pos]; ring
    have a1 := H.left.lip (LineValues.pos j N x) (LineValues.pos j N y)
    have a2 := H.right.lip (LineValues.pos j N x - j ^ 2) (LineValues.pos j N y - j ^ 2)
    rw [sub_sub_sub_cancel_right, e, abs_mul, abs_of_pos hp] at a2
    rw [e, abs_mul, abs_of_pos hp] at a1
    rw [two, two, add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [H.supp hN (fun w h => (H.left.z1 w h).2) (fun w h => (H.right.z1 w h).2), mul_zero]
    intro hc
    have : 0 ≤ ((j:ℝ) ^ 2 - 1) / (j * N) := div_nonneg (by linarith [H.facts.2.1]) hp.le
    rw [abs_of_nonneg (this.trans hc.1)] at hx
    linarith [hc.2]

theorem Pair.energy (hN : 0 < N) :
    ∫ x, (κ * (j * N) * (j * N) * two θ₂ η₂ j (LineValues.pos j N x)) ^ 2 ≤
      κ ^ 2 * (j * N) ^ 3 * (8 * C ^ 2) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hj : (0:ℝ) < j := by linarith [H.facts.1]
  have hp : (0:ℝ) < j * N := by positivity
  have one {q α α₁ α₂ : ℝ → ℝ} (P : Prof C q α α₁ α₂) :
      Integrable (fun v => α₂ v ^ 2) ∧ ∫ v, α₂ v ^ 2 ≤ 2 * C ^ 2 := by
    have c1 : Continuous α₂ := continuous_of_lip
      ⟨C, (abs_nonneg _).trans (P.b1 0), P.lip⟩
    have i1 := (memLp_of_supp c1 fun w h => (P.z1 w h).2).integrable_sq
    refine ⟨i1, ?_⟩
    have i2 : Integrable ((Icc (-1:ℝ) 1).indicator fun _ => C ^ 2) :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    refine (integral_mono i1 i2 fun v => ?_).trans (le_of_eq ?_)
    · by_cases hv : v ∈ Icc (-1:ℝ) 1
      · rw [indicator_of_mem hv]
        exact sq_le_sq' (abs_le.mp (P.b2 v)).1 (abs_le.mp (P.b2 v)).2
      · rw [indicator_of_notMem hv, (P.z1 v ?_).2]
        · norm_num
        · by_contra hc; exact hv (abs_le.mp (not_lt.mp hc))
    · rw [integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; ring
  obtain ⟨i1, b1⟩ := one H.left
  obtain ⟨i2, b2⟩ := one H.right
  have i3 : Integrable fun v => η₂ (v - j ^ 2) ^ 2 := i2.comp_sub_right ((j:ℝ) ^ 2)
  have b3 : ∫ v, η₂ (v - j ^ 2) ^ 2 = ∫ v, η₂ v ^ 2 :=
    integral_sub_right_eq_self (fun v => η₂ v ^ 2) ((j:ℝ) ^ 2)
  have c1 : Continuous fun v => two θ₂ η₂ j v := by
    have k1 : Continuous θ₂ := continuous_of_lip ⟨C, (abs_nonneg _).trans (H.left.b1 0), H.left.lip⟩
    have k2 : Continuous η₂ := continuous_of_lip ⟨C, (abs_nonneg _).trans (H.right.b1 0), H.right.lip⟩
    unfold two; fun_prop
  have b4 : ∫ v, two θ₂ η₂ j v ^ 2 ≤ 8 * C ^ 2 := by
    calc _ ≤ ∫ v, (2 * θ₂ v ^ 2 + 2 * η₂ (v - j ^ 2) ^ 2) := by
          refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
            ((i1.const_mul 2).add (i3.const_mul 2)) (.of_forall fun v => ?_)
          simp only [two]; nlinarith [sq_nonneg (θ₂ v - η₂ (v - j ^ 2))]
      _ ≤ _ := by
          rw [integral_add (i1.const_mul 2) (i3.const_mul 2), integral_const_mul,
            integral_const_mul, b3]; linarith
  have e : ∫ x, two θ₂ η₂ j (LineValues.pos j N x) ^ 2 =
      (j * N : ℝ)⁻¹ * ∫ v, two θ₂ η₂ j v ^ 2 := by
    have k1 := Measure.integral_comp_mul_left (fun v => two θ₂ η₂ j (v - j ^ 2) ^ 2) (j * N : ℝ)
    rw [abs_of_pos (by positivity), smul_eq_mul,
      integral_sub_right_eq_self (fun v => two θ₂ η₂ j v ^ 2) ((j:ℝ) ^ 2)] at k1
    exact k1
  simp_rw [mul_pow (κ * (j * N) * (j * N))]
  rw [integral_const_mul, e]
  calc _ = κ ^ 2 * (j * N) ^ 3 * ∫ v, two θ₂ η₂ j v ^ 2 := by field_simp
    _ ≤ _ := by gcongr

end

end OracleCount.RegularSecond.LineValues
