module

public import FrequencyRule.Bias

/-! # Kernel, bias and variance of the cosine series estimate

`cosKer m` is a `GoodKernel 1 (1 + 2m)`. The risk with m frequencies is at least m/(2n) - C/n. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n : ℕ}

theorem cosKer_cont (m : ℕ) : Continuous (Function.uncurry (cosKer m)) := by
  have : Function.uncurry (cosKer m) =
      fun p : ℝ × ℝ => ∑ k ∈ Finset.range (m+1), cosB k p.1 * cosB k p.2 :=
    funext fun p => cosKer_eq m p.1 p.2
  rw [this]; fun_prop

theorem cosKer_symm (m : ℕ) (x t : ℝ) : cosKer m x t = cosKer m t x := by
  rw [cosKer_eq, cosKer_eq]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem lowPart_sq {u : ℝ → ℝ} (hu : MemLp u 2 unitVol) (m : ℕ) :
    ∫ x in (0:ℝ)..1, lowPart m u x ^ 2 = ∑ k ∈ Finset.range (m+1), coef u k ^ 2 := by
  rw [lowPart_eq hu]; exact cos_poly_sq _ _

theorem lowPart_cont {u : ℝ → ℝ} (hu : MemLp u 2 unitVol) (m : ℕ) : Continuous (lowPart m u) := by
  rw [lowPart_eq hu]; fun_prop

theorem goodKernel_cosKer (m : ℕ) : GoodKernel 1 (1 + 2*m) (cosKer m) := by
  have hop (u : ℝ → ℝ) (hu : MemLp u 2 unitVol) :
      ∫ x in (0:ℝ)..1, kerOp (cosKer m) u x ^ 2 ≤ 1 * ∫ x in (0:ℝ)..1, u x ^ 2 := by
    rw [one_mul]; exact (lowPart_sq hu m).trans_le (cos_bessel hu _)
  have e (t x : ℝ) : cosKer m x t = ∑ k ∈ Finset.range (m+1), cosB k t * cosB k x := by
    rw [cosKer_symm, cosKer_eq]
  refine ⟨(cosKer_cont m).measurable, hop, fun u hu => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · have : (fun s t => cosKer m t s) = cosKer m := by funext s t; exact cosKer_symm m t s
    rw [this]; exact hop u hu
  · simp_rw [e]; exact cont_memLp (by fun_prop)
  · simp_rw [e]
    rw [cos_poly_sq, Finset.sum_range_succ', cosB_zero, add_comm, one_pow]
    refine add_le_add_right ((Finset.sum_le_card_nsmul _ _ 2 fun k _ => cosB_sq _ _).trans_eq ?_) _
    simp [mul_comm]

/-- The square of a cosine. -/
theorem cosB_mul_self {k : ℕ} (hk : 0 < k) (x : ℝ) :
    cosB k x ^ 2 = 1 + cosB (2*k) x / √2 := by
  have h2 : √2 ≠ 0 := by positivity
  have h3 : 2*k ≠ 0 := by omega
  simp only [cosB, hk.ne', ↓reduceIte]
  rw [ite_eq_right h3, mul_pow, Real.sq_sqrt zero_le_two, mul_div_cancel_left₀ _ h2, Real.cos_sq]
  push_cast
  rw [show 2 * (Real.pi * k * x) = Real.pi * (2 * k) * x by ring]; ring

theorem law_int (h : H1Density f) {g : ℝ → ℝ} :
    ∫ x, g x ∂densLaw f = ∫ x in (0:ℝ)..1, f x * g x := by
  have := unitVol_isProb
  have := h.prob
  obtain ⟨F, hF⟩ := density_bound h
  rw [((goodKernel_cosKer 0).data h hF).integral_law, unit_int]
  exact integral_congr_ae ((ext_ae f).mono fun x hx => by simp only [hx, mul_comm])

theorem cont_int_law (h : H1Density f) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g (densLaw f) := by
  have := unitVol_isProb
  have := h.prob
  obtain ⟨F, hF⟩ := density_bound h
  exact (((goodKernel_cosKer 0).data h hF).toP (cont_memLp hg)).integrable one_le_two

/-- The variance of one coefficient. -/
theorem coef_var (h : H1Density f) {k : ℕ} (hk : 0 < k) :
    1/2 - coef f (2*k) ^ 2 / 4 - coef f k ^ 2 ≤
      ∫ t, (cosB k t - coef f k) ^ 2 ∂densLaw f := by
  have := h.prob
  have hi := cont_int_law h (cosB_cont k)
  have hi2 := cont_int_law h (cosB_cont (2*k))
  have e : ∀ t, (cosB k t - coef f k) ^ 2 =
      (1 + coef f k ^ 2 + cosB (2*k) t / √2) - 2 * coef f k * cosB k t := fun t => by
    rw [sub_sq, cosB_mul_self hk]; ring
  have hA : Integrable (fun t => 1 + coef f k ^ 2 + cosB (2*k) t / √2) (densLaw f) :=
    (integrable_const _).add (hi2.div_const _)
  simp_rw [e]
  rw [integral_sub hA (hi.const_mul _),
    integral_add (integrable_const _) (hi2.div_const _), integral_const_mul, integral_div,
    law_int h (g := cosB (2*k)), law_int h (g := cosB k)]
  change _ ≤ _ + coef f (2*k) / √2 - 2 * coef f k * coef f k
  simp only [integral_const, probReal_univ, one_smul]
  have h2 := Real.sq_sqrt (zero_le_two (α := ℝ))
  have h3 : coef f (2*k) / √2 = coef f (2*k) * √2 / 2 := by
    field_simp; rw [h2]
  rw [h3]
  nlinarith [sq_nonneg (coef f (2*k) + √2)]

/-- The variance of the estimate is of order m/n. -/
theorem colVar_lower (h : H1Density f) (m : ℕ) :
    (m:ℝ)/2 - 5/4 * ∫ x in (0:ℝ)..1, f x ^ 2 ≤ colVar unitVol (densLaw f) (cosKer m) := by
  have := unitVol_isProb
  have := h.prob
  obtain ⟨F, hF⟩ := density_bound h
  have hd := (goodKernel_cosKer m).data h hF
  have hc (x) : cen (densLaw f) (cosKer m) x =
      ∑ k ∈ Finset.range (m+1), coef f k * cosB k x := by
    rw [← kerOp_cen (goodKernel_cosKer m) h]
    exact congrFun (lowPart_eq (h1_memLp h) m) x
  have hg (t) : gram unitVol (densLaw f) (cosKer m) t t =
      ∑ k ∈ Finset.range (m+1), (cosB k t - coef f k) ^ 2 := by
    rw [gram, ← cos_poly_sq, unit_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : cenK (densLaw f) (cosKer m) x t =
        ∑ k ∈ Finset.range (m+1), (cosB k t - coef f k) * cosB k x := by
      rw [cenK, hc, cosKer_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [this, sq]
  rw [← hd.colVar_eq]
  simp_rw [hg]
  have hv (k : ℕ) : 0 ≤ ∫ t, (cosB k t - coef f k) ^ 2 ∂densLaw f :=
    integral_nonneg fun _ => sq_nonneg _
  rw [integral_finsetSum _ fun k _ => cont_int_law h (by fun_prop), Finset.sum_range_succ']
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range m) => coef_var h (Nat.succ_pos k)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
  have h4 := Finset.sum_div (Finset.range m) (fun k => coef f (2 * (k+1)) ^ 2) 4
  have hs {φ : ℕ → ℕ} (hφ : Function.Injective φ) :
      ∑ k ∈ Finset.range m, coef f (φ k) ^ 2 ≤ ∫ x in (0:ℝ)..1, f x ^ 2 := by
    rw [← Finset.sum_image (f := fun k => coef f k ^ 2) (hφ.injOn)]
    exact sum_le_hasSum _ (fun _ _ => sq_nonneg _) (h1_parseval h)
  have h2 := hs (φ := fun k => 2 * (k+1)) fun a b hab => by simpa using hab
  have h3 := hs (φ := fun k => k+1) fun a b hab => by simpa using hab
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.succ_eq_add_one] at h1 h2 h3 h4 ⊢
  linarith [hv 0]

/-- The number of frequencies is bounded by the risk. -/
theorem freq_le_risk (h : H1Density f) (hn : 0 < n) (m : ℕ) :
    (m:ℝ)/n ≤ 2 * ∫ X, sqDist (linPilot (cosKer m) X) f ∂sampleLaw f n +
      (5/2 * ∫ x in (0:ℝ)..1, f x ^ 2) / n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [(linPilot_risk h (goodKernel_cosKer m) hn).2]
  have h1 := div_le_div_of_nonneg_right (colVar_lower h m) hn0.le
  have h2 := sqDist_nonneg (kerOp (cosKer m) f) f
  have e : ((m:ℝ)/2 - 5/4 * ∫ x in (0:ℝ)..1, f x ^ 2) / n =
      (m/n - (5/2 * ∫ x in (0:ℝ)..1, f x ^ 2) / n) / 2 := by ring
  rw [e] at h1
  linarith

end OracleCount.FrequencyRule
