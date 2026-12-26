module

public import RegularSecond.Gap.Density

/-! # The flow of a symmetric matrix

$w\mapsto e^{sA}w$, written in the eigenbasis of A. -/

open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Gap
open Maxima

variable {κ : Type*} [Fintype κ]

/-- What is used of $T_s=e^{sA}$. -/
structure IsFlow (A : Matrix κ κ ℝ) (q : ℝ) (T : ℝ → (κ → ℝ) → κ → ℝ) : Prop where
  cont : ∀ s, Continuous (T s)
  zero : ∀ w, T 0 w = w
  add : ∀ s t w, T s (T t w) = T (s + t) w
  near : ∀ s ∈ Icc (0:ℝ) 1, ∀ w, nrm (T s w - w) ≤ 2 * s * nrm (A *ᵥ w)
  first : ∀ s ∈ Icc (0:ℝ) 1, ∀ w, nrm (T s w - w - s • A *ᵥ w) ≤ s ^ 2 * q * nrm (A *ᵥ w)
  push : ∀ s ∈ Icc (0:ℝ) 1, ∀ E : Set (κ → ℝ), MeasurableSet E → ∀ x y : ℝ,
    (∀ w ∈ E, gForm A 0 w ≤ x ∧ nrm (A *ᵥ w) ^ 2 ≤ y) →
    ENNReal.ofReal (exp (-(s * x + 2 * s ^ 2 * y))) * normalLaw κ E ≤ normalLaw κ {w | T (-s) w ∈ E}

theorem nrm_mono {a b : κ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ k, |a k| ≤ c * |b k|) :
    nrm a ≤ c * nrm b := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (nrm_nonneg b))
  rw [mul_pow, nrm_sq, nrm_sq, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := mul_self_le_mul_self (abs_nonneg _) (h k)
  rw [abs_mul_abs_self] at this
  calc _ ≤ _ := this
    _ = c ^ 2 * (|b k| * |b k|) := by ring
    _ = _ := by rw [abs_mul_abs_self]

theorem exists_flow {A : Matrix κ κ ℝ} (hA : A.IsSymm) {q : ℝ} (hq : OpBound A q) (hq1 : q ≤ 1/2) :
    ∃ T, IsFlow A q T := by
  classical
  obtain ⟨U, l, h1, h2, hD, hm⟩ := exists_diag hA
  have hl (k : κ) : |l k| ≤ q := diag_le hq h1 h2 hD k
  have hUU (w : κ → ℝ) : U *ᵥ (Uᵀ *ᵥ w) = w := by rw [mulVec_mulVec, h2, one_mulVec]
  have hUU' (w : κ → ℝ) : Uᵀ *ᵥ (U *ᵥ w) = w := by rw [mulVec_mulVec, h1, one_mulVec]
  have hn (g : κ → ℝ) : nrm (U *ᵥ g) = nrm g := by
    have : nrm (U *ᵥ g) ^ 2 = nrm g ^ 2 := by
      rw [nrm_sq, nrm_sq, dotProduct_mulVec, ← mulVec_transpose, hUU']
    exact (pow_left_inj₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 this
  have hAU (g : κ → ℝ) : A *ᵥ (U *ᵥ g) = U *ᵥ fun k => l k * g k := by
    have : A * U = U * Matrix.diagonal l := by
      rw [← hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [mulVec_mulVec, this, ← mulVec_mulVec]
    congr 1; ext k; rw [mulVec_diagonal]
  let T : ℝ → (κ → ℝ) → κ → ℝ := fun s w => U *ᵥ fun k => exp (s * l k) * (Uᵀ *ᵥ w) k
  have hT (s : ℝ) (g : κ → ℝ) : T s (U *ᵥ g) = U *ᵥ fun k => exp (s * l k) * g k := by
    simp only [T, hUU']
  have hu {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (k : κ) : |s * l k| ≤ 1/2 := by
    rw [abs_mul, abs_of_nonneg hs.1]
    calc _ ≤ 1 * q := by gcongr; exacts [hs.2, hl k]
      _ ≤ _ := by linarith
  refine ⟨T, fun s => ?_, fun w => ?_, fun s t w => ?_, fun s hs w => ?_, fun s hs w => ?_,
    fun s hs E hE x y h => ?_⟩
  · have : Continuous fun w : κ → ℝ => Uᵀ *ᵥ w :=
      Continuous.matrix_mulVec continuous_const continuous_id
    exact Continuous.matrix_mulVec continuous_const (continuous_pi fun k =>
      continuous_const.mul ((continuous_apply k).comp this))
  · simp only [T, zero_mul, exp_zero, one_mul]; exact hUU w
  · simp only [T, hUU']
    congr 1; ext k
    rw [← mul_assoc, ← exp_add]; ring_nf
  · rw [← hUU w]
    set g := Uᵀ *ᵥ w
    rw [hT, hAU, ← mulVec_sub, hn, hn]
    refine nrm_mono (by linarith [hs.1]) fun k => ?_
    have := Real.abs_exp_sub_one_le ((hu hs k).trans (by norm_num))
    rw [Pi.sub_apply, show exp (s * l k) * g k - g k = (exp (s * l k) - 1) * g k by ring, abs_mul]
    calc _ ≤ 2 * |s * l k| * |g k| := by gcongr
      _ = _ := by rw [abs_mul, abs_of_nonneg hs.1, abs_mul]; ring
  · rw [← hUU w]
    set g := Uᵀ *ᵥ w
    rw [hT, hAU, ← mulVec_sub, ← mulVec_smul, ← mulVec_sub, hn, hn]
    refine nrm_mono (mul_nonneg (sq_nonneg s) hq.1) fun k => ?_
    have := Real.abs_exp_sub_one_sub_id_le ((hu hs k).trans (by norm_num))
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show exp (s * l k) * g k - g k - s * (l k * g k) = (exp (s * l k) - 1 - s * l k) * g k by
      ring, abs_mul]
    calc _ ≤ (s * l k) ^ 2 * |g k| := by gcongr
      _ = s ^ 2 * (|l k| * |l k|) * |g k| := by rw [abs_mul_abs_self]; ring
      _ ≤ s ^ 2 * (q * |l k|) * |g k| := by gcongr; exact hl k
      _ = _ := by rw [abs_mul]; ring
  · have hc : Continuous fun g : κ → ℝ => U *ᵥ g :=
      Continuous.matrix_mulVec continuous_const continuous_id
    have hTc : Continuous (T (-s)) := by
      have : Continuous fun w : κ → ℝ => Uᵀ *ᵥ w :=
        Continuous.matrix_mulVec continuous_const continuous_id
      exact Continuous.matrix_mulVec continuous_const (continuous_pi fun k =>
        continuous_const.mul ((continuous_apply k).comp this))
    have e1 : normalLaw κ E = normalLaw κ {g | U *ᵥ g ∈ E} :=
      (hm.measure_preimage hE.nullMeasurableSet).symm
    have e2 : normalLaw κ {w | T (-s) w ∈ E} =
        normalLaw κ {g | (fun k => exp (-(s * l k)) * g k) ∈ {g | U *ᵥ g ∈ E}} := by
      have h3 : MeasurableSet {w | T (-s) w ∈ E} := hTc.measurable hE
      rw [← hm.measure_preimage h3.nullMeasurableSet]
      congr 1; ext g
      simp only [mem_preimage, mem_ofPred_eq, hT, neg_mul]
    rw [e1, e2]
    refine scale_push l s (hc.measurable hE) fun g hg => ?_
    obtain ⟨h3, h4⟩ := h _ hg
    rw [gForm_diag h2 hD] at h3
    rw [hAU, hn, nrm_sq, dotProduct] at h4
    simp only [mulVec_zero, Pi.zero_apply, zero_mul, add_zero] at h3
    have h5 : 1 / 2 * ∑ k, ((exp (s * l k) * g k) ^ 2 - g k ^ 2) - s * ∑ k, l k ≤
        s * ∑ k, l k * (g k ^ 2 - 1) + 2 * s ^ 2 * ∑ k, l k * g k * (l k * g k) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have a1 : |2 * (s * l k)| ≤ 1 := by
        rw [abs_mul, abs_two]; linarith [hu hs k]
      have a2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le a1)).2
      have a3 : exp (s * l k) ^ 2 = exp (2 * (s * l k)) := by rw [← exp_natCast_mul]; norm_num
      rw [mul_pow, a3]
      nlinarith [mul_le_mul_of_nonneg_right a2 (sq_nonneg (g k))]
    have h6 := mul_le_mul_of_nonneg_left h3 hs.1
    have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * s ^ 2)
    linarith

/-- The increment of a form along the flow of another. -/
theorem flow_step {A B : Matrix κ κ ℝ} (hB : B.IsSymm) {q : ℝ} (hqB : OpBound B q)
    {T : ℝ → (κ → ℝ) → κ → ℝ} (hT : IsFlow A q T) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {w : κ → ℝ}
    (h1 : nrm (A *ᵥ w) ^ 2 ≤ 2) (h2 : nrm (B *ᵥ w) ^ 2 ≤ 2) :
    |gForm B 0 (T s w) - gForm B 0 w - 2 * s * (A *ᵥ w ⬝ᵥ B *ᵥ w)| ≤ 12 * s * q := by
  set v := T s w - w
  set r := v - s • A *ᵥ w
  have hv := hT.near s hs w
  have hr := hT.first s hs w
  have hs0 := hs.1
  have hs1 := hs.2
  have hq := hqB.1
  have e : gForm B 0 (T s w) - gForm B 0 w - 2 * s * (A *ᵥ w ⬝ᵥ B *ᵥ w) =
      2 * (r ⬝ᵥ B *ᵥ w) + v ⬝ᵥ B *ᵥ v := by
    have e1 : T s w = w + v := by simp [v]
    have e2 : v = s • A *ᵥ w + r := by simp [r]
    have e3 : w ⬝ᵥ B *ᵥ v = v ⬝ᵥ B *ᵥ w := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hB, dotProduct_comm]
    have e4 : v ⬝ᵥ B *ᵥ w = s * (A *ᵥ w ⬝ᵥ B *ᵥ w) + r ⬝ᵥ B *ᵥ w := by
      conv_lhs => rw [e2]
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [gForm_eq, gForm_eq, e1, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, e3]
    simp only [zero_dotProduct]
    linarith
  have dot (x y : κ → ℝ) : |x ⬝ᵥ y| ≤ nrm x * nrm y := by
    have a := dot_le (-x) y
    have : nrm (-x) = nrm x := by simp [nrm]
    rw [neg_dotProduct, this] at a
    exact abs_le.mpr ⟨by linarith, dot_le x y⟩
  have p1 := nrm_nonneg (A *ᵥ w)
  have p2 := nrm_nonneg (B *ᵥ w)
  have h3 : |r ⬝ᵥ B *ᵥ w| ≤ 2 * s * q := by
    refine (dot _ _).trans ((mul_le_mul_of_nonneg_right hr p2).trans ?_)
    have : nrm (A *ᵥ w) * nrm (B *ᵥ w) ≤ 2 := by nlinarith [sq_nonneg (nrm (A *ᵥ w) - nrm (B *ᵥ w))]
    have h4 : 0 ≤ s ^ 2 * q := by positivity
    calc _ = s ^ 2 * q * (nrm (A *ᵥ w) * nrm (B *ᵥ w)) := by ring
      _ ≤ s ^ 2 * q * 2 := by gcongr
      _ = (s * s) * q * 2 := by ring
      _ ≤ (s * 1) * q * 2 := by gcongr
      _ = _ := by ring
  have h4 : |v ⬝ᵥ B *ᵥ v| ≤ 8 * s * q := by
    have p3 := nrm_nonneg v
    refine (dot _ _).trans ?_
    calc _ ≤ nrm v * (q * nrm v) := by gcongr; exact nrm_mulVec hqB v
      _ ≤ (2 * s * nrm (A *ᵥ w)) * (q * (2 * s * nrm (A *ᵥ w))) := by gcongr
      _ = 4 * (s * s) * q * nrm (A *ᵥ w) ^ 2 := by ring
      _ ≤ 4 * (s * 1) * q * 2 := by gcongr
      _ = _ := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  linarith

end OracleCount.RegularSecond.Gap
