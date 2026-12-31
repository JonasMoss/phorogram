import Greedy.BlockTree

/-!
# The mean cost of a bin without cuts inside

Let ω be a length and i an index. A bin of a block starts just below iω, has length at least ω, and
contains no cut of the greedy tree at distance more than ω from its ends. Its loss is at most c(X), where
the mean of c is of the order bias plus noise of a bin of length ω. Long bins are unlikely enough. On a
small event the mean of c is small (`charge`).
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval
noncomputable section
namespace GreedyBlock

open GreedyStuck

/-- Cauchy-Schwarz for the square root of a variable on an event. -/
theorem sqrt_on {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : Ω → ℝ}
    (hK : Integrable K μ) (h0 : ∀ x, 0 ≤ K x) (A : Set Ω) :
    Integrable (fun x => √(K x)) μ ∧ ∫ x in A, √(K x) ∂μ ≤ √(μ.real A * ∫ x, K x ∂μ) := by
  have hs : Integrable (fun x => √(K x)) μ := by
    refine ((integrable_const (1:ℝ)).add hK).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable hK.1)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change √(K x) ≤ 1 + K x
    nlinarith [Real.sq_sqrt (h0 x), sq_nonneg (√(K x)-1), Real.sqrt_nonneg (K x)]
  refine ⟨hs, Real.le_sqrt_of_sq_le ?_⟩
  have key : ∀ τ : ℝ, 0 ≤ μ.real A*(τ*τ) + (-2*∫ x in A, √(K x) ∂μ)*τ + ∫ x, K x ∂μ := by
    intro τ
    have h1 : 0 ≤ ∫ x in A, (τ - √(K x))^2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (τ - √(K x))^2 = (τ^2 - (2*τ)*√(K x)) + K x := fun x => by
      rw [sub_sq, Real.sq_sqrt (h0 x)]
    have i1 : Integrable (fun _ : Ω => τ^2) (μ.restrict A) := integrable_const _
    have i2 : Integrable (fun x => (2*τ)*√(K x)) (μ.restrict A) := hs.integrableOn.const_mul _
    have i3 : Integrable (fun x => τ^2 - (2*τ)*√(K x)) (μ.restrict A) := i1.sub i2
    simp_rw [e] at h1
    rw [integral_add i3 hK.integrableOn, integral_sub i1 i2, integral_const_mul, integral_const] at h1
    have h2 : ∫ x in A, K x ∂μ ≤ ∫ x, K x ∂μ := setIntegral_le_integral hK (Eventually.of_forall h0)
    simp only [measureReal_restrict_apply_univ, smul_eq_mul] at h1
    linarith
  have := discrim_le_zero key
  unfold discrim at this
  linarith

/-- The bias of a density that is close to a line. -/
theorem bias_line {f : ℝ → ℝ} (hf : Continuous f) {a β P Q s t : ℝ} (hP : P ≤ s) (hst : s < t) (hQ : t ≤ Q) :
    bias f s t ≤ 2*(∫ x in P..Q, (f x - lineAt a β x)^2) + β^2*(t-s)^3/6 := by
  have hu : Continuous fun x => f x - lineAt a β x := hf.sub (lineAt_cont a β)
  have hi : ∀ p q, IntervalIntegrable (fun x => (f x - lineAt a β x)^2) volume p q := fun p q =>
    (hu.pow 2).intervalIntegrable _ _
  set c := lineAt a β ((s+t)/2)
  have h1 : bias f s t ≤ ∫ x in s..t, (c - f x)^2 := by
    have hc : ∀ q : ℝ, ∫ x in s..t, (q - f x)^2 = q^2*(t-s) - 2*q*(∫ x in s..t, f x) + ∫ x in s..t, f x^2 := by
      intro q
      have e : ∀ x, (q - f x)^2 = (q^2 - 2*q*f x) + f x^2 := fun x => by ring
      have i1 : IntervalIntegrable (fun x => q^2 - 2*q*f x) volume s t :=
        intervalIntegrable_const.sub ((hf.const_mul _).intervalIntegrable _ _)
      have i2 : IntervalIntegrable (fun x => f x^2) volume s t := (hf.pow 2).intervalIntegrable _ _
      simp_rw [e]
      rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_sub intervalIntegrable_const
        ((hf.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    unfold bias
    rw [hc, hc]
    have hL : 0 < t-s := sub_pos.mpr hst
    set I := ∫ x in s..t, f x
    have hI : I = avg f s t*(t-s) := by unfold avg; rw [div_mul_cancel₀ _ hL.ne']
    rw [hI]
    nlinarith [mul_nonneg hL.le (sq_nonneg (c - avg f s t))]
  have hl2 : Continuous fun x => (lineAt a β x - c)^2 := ((lineAt_cont a β).sub continuous_const).pow 2
  have h2 : ∫ x in s..t, (c - f x)^2 ≤ ∫ x in s..t, (2*(f x - lineAt a β x)^2 + 2*(lineAt a β x - c)^2) := by
    refine intervalIntegral.integral_mono_on hst.le (((continuous_const.sub hf).pow 2).intervalIntegrable _ _)
      (((hi _ _).const_mul 2).add ((hl2.intervalIntegrable _ _).const_mul 2)) fun x _ => ?_
    nlinarith [sq_nonneg ((f x - lineAt a β x) - (lineAt a β x - c))]
  have h3 : ∫ x in s..t, (lineAt a β x - c)^2 = β^2*(t-s)^3/12 := by
    have e : ∀ x, (lineAt a β x - c)^2 = β^2*(x-(s+t)/2)^2 := fun x => by simp only [c, lineAt]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x => x^2), integral_pow]
    push_cast; ring
  have h4 : ∫ x in s..t, (f x - lineAt a β x)^2 ≤ ∫ x in P..Q, (f x - lineAt a β x)^2 :=
    intervalIntegral.integral_mono_interval hP hst.le hQ (Eventually.of_forall fun x => sq_nonneg _) (hi _ _)
  rw [intervalIntegral.integral_add ((hi _ _).const_mul 2) ((hl2.intervalIntegrable _ _).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h3] at h2
  linarith

theorem prim_window {f g : ℝ → ℝ} (hD : Dens f g) {P Q v p q : ℝ} (hv : ∀ x ∈ Icc P Q, f x ≤ v) (hp : P ≤ p)
    (hpq : p ≤ q) (hq : q ≤ Q) : prim f q - prim f p ≤ v*(q-p) := by
  rw [prim_sub hD.cont]
  calc _ ≤ ∫ x in p..q, v := intervalIntegral.integral_mono_on hpq (hD.cont.intervalIntegrable _ _)
        intervalIntegrable_const fun x hx => hv x ⟨hp.trans hx.1, hx.2.trans hq⟩
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- One bin size: an envelope for bins that start in (y-ω,y] and are shorter than l, on an event B. -/
theorem bin_env : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n → ∀ P Q v b ω y l : ℝ,
    0 ≤ P → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) → 0 < ω → ω ≤ l → 1 ≤ n*v*l → y ∈ Icc P Q →
    ∃ c : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ c X) ∧ Integrable c (iidLaw (densLaw f) n) ∧
      (∀ A, n*∫ X in A, c X ∂iidLaw (densLaw f) n ≤
        3*n*b^2*l^3*(iidLaw (densLaw f) n).real A + C*(v*l/ω)*√((iidLaw (densLaw f) n).real A)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ a β : ℝ, |β| ≤ 4*b →
        2*(∫ x in P..Q, (f x - lineAt a β x)^2) ≤ b^2*ω^3/4 →
        ∀ s t : Cut (List.ofFn X), P ≤ s.x → t.x ≤ Q → s.x + ω ≤ t.x → t.x ≤ s.x + l → s.x ≤ y → y < s.x + ω →
          loss f s [] t ≤ c X := by
  obtain ⟨M, hM, HW⟩ := window_cuts
  refine ⟨4*√M, by positivity, fun f g hD n hn P Q v b ω y l hP hQ hv hω hωl hnv hy => ?_⟩
  have := hD.prob
  have hl : 0 < l := hω.trans_le hωl
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hv0 : 0 < v := by
    by_contra hc
    have : (n:ℝ)*v*l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hn'.le (not_lt.mp hc)) hl.le
    linarith
  set p := max P (y-ω)
  set q := min Q (y+l)
  have hp1 : P ≤ p := le_max_left _ _
  have hp2 : p ≤ y := max_le hy.1 (by linarith)
  have hq1 : q ≤ Q := min_le_left _ _
  have hq2 : y ≤ q := le_min hy.2 (by linarith)
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := HW f g hD n hn p q (hP.trans hp1) (hp2.trans hq2) (hq1.trans hQ)
  have hm : (n*(prim f q - prim f p) + 1)^2 ≤ (3*(n*v*l))^2 := by
    refine pow_le_pow_left₀ ?_ ?_ 2
    · have := mul_nonneg hn'.le (sub_nonneg.mpr (hD.mono (hp2.trans hq2)))
      linarith
    · have h1 := prim_window hD hv hp1 (hp2.trans hq2) hq1
      have h2 : q - p ≤ 2*l := by
        have := le_max_right P (y-ω); have := min_le_right Q (y+l)
        linarith
      have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hv0.le)) hn'.le
      linarith
  have hEK : ∫ X, K X ∂iidLaw (densLaw f) n ≤ M*(3*(n*v*l))^2 :=
    k4.trans (mul_le_mul_of_nonneg_left hm (zero_le_one.trans hM))
  have i1 : Integrable (fun X => √(K X)/((n:ℝ)^2*ω)) (iidLaw (densLaw f) n) := (sqrt_on k3 k2 univ).1.div_const _
  have i2 : Integrable (fun _ : Fin n → ℝ => 3*b^2*l^3) (iidLaw (densLaw f) n) := integrable_const _
  have i3 : Integrable (fun X => 3*b^2*l^3 + √(K X)/((n:ℝ)^2*ω)) (iidLaw (densLaw f) n) := i2.add i1
  refine ⟨fun X => 3*b^2*l^3 + √(K X)/((n:ℝ)^2*ω), fun X => by positivity, i3, fun A => ?_, ?_⟩
  · obtain ⟨j1, j2⟩ := sqrt_on k3 k2 A
    rw [integral_add i2.integrableOn i1.integrableOn, integral_const, integral_div]
    simp only [measureReal_restrict_apply_univ, smul_eq_mul]
    have j3 : √((iidLaw (densLaw f) n).real A * ∫ X, K X ∂iidLaw (densLaw f) n) ≤
        √M*(3*(n*v*l))*√((iidLaw (densLaw f) n).real A) := by
      calc _ ≤ √((iidLaw (densLaw f) n).real A * (M*(3*(n*v*l))^2)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEK measureReal_nonneg)
        _ = _ := by
            rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_mul (zero_le_one.trans hM),
              Real.sqrt_sq (by positivity)]; ring
    have j4 := div_le_div_of_nonneg_right (j2.trans j3) (by positivity : 0 ≤ (n:ℝ)^2*ω)
    have j5 := mul_le_mul_of_nonneg_left j4 hn'.le
    have e : n*(√M*(3*(n*v*l))*√((iidLaw (densLaw f) n).real A)/(n^2*ω)) =
        3*√M*(v*l/ω)*√((iidLaw (densLaw f) n).real A) := by field_simp
    rw [e] at j5
    have : 0 ≤ √M*(v*l/ω)*√((iidLaw (densLaw f) n).real A) := by positivity
    rw [mul_add]; linarith
  · filter_upwards [k5] with X hX a β hβ hdr s t hs ht hst htl hsy hys
    have hst0 : 0 < t.x - s.x := by linarith
    rw [loss_nil hD.cont (by linarith)]
    refine add_le_add ?_ ?_
    · refine (bias_line hD.cont (a := a) (β := β) hs (by linarith) ht).trans ?_
      have h1 : β^2 ≤ (4*b)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hβ 2
      have h2 : (t.x-s.x)^3 ≤ l^3 := pow_le_pow_left₀ hst0.le (by linarith) 3
      have h3 : ω^3 ≤ l^3 := pow_le_pow_left₀ hω.le hωl 3
      have h4 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg b)
      have : 0 ≤ b^2*l^3 := by positivity
      linarith
    · have h1 := hX s t (max_le hs (by linarith)) (by linarith) (le_min ht (by linarith))
      have h2 : (n*err f s t)^2 ≤ √(K X) := Real.le_sqrt_of_sq_le (by
        calc ((n*err f s t)^2)^2 = (n*err f s t)^4 := by ring
          _ ≤ _ := h1)
      have h3 : err f s t^2 ≤ √(K X)/n^2 := by rw [le_div_iff₀ (by positivity)]; linarith [mul_pow (n:ℝ) (err f s t) 2]
      calc err f s t^2/(t.x-s.x) ≤ √(K X)/n^2/(t.x-s.x) := div_le_div_of_nonneg_right h3 hst0.le
        _ ≤ √(K X)/n^2/ω := div_le_div_of_nonneg_left (by positivity) hω (by linarith)
        _ = _ := by rw [div_div]

end GreedyBlock
