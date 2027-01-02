import Survey.RoughClassRule
import FlatPrice.BoundedTree

/-! # One pruned tree with the best rate on every class of rough densities

The pruned tree with the constant price, see `Survey.flat_tree`, has the rate n^(-2/3) on the class f ≤ M, V_p(f) ≤ v for
every p > 2/3, and (log n / n)^(2/3) for p = 2/3. No estimator has a better rate. So for p > 2/3 the logarithm of
`Survey.FlatBound.rough_class` is not needed, and the estimator of `Survey.class_rate` can be a histogram. The good tree for
f is in `FlatPrice.BoundedTree`. -/

open MeasureTheory Set Filter
noncomputable section
namespace Survey
open OracleCount OracleCount.RoughRisk OracleCount.JumpRisk OracleCount.PrunedTree

variable {p M v lam K : ℝ} {B : ∀ n, Sample n → Bins}

/-- **No logarithm on the class for p > 2/3.** -/
theorem FlatBound.sharp_class (hlam : 0 ≤ lam) (hK : 1 ≤ K) (h4 : FlatBound lam K B) (hp : 2/3 < p) (hM : 0 < M)
    (hv : 0 < v) : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n → ∀ f, RoughClass p M v f →
      ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ A * (n:ℝ)^(-(2/3):ℝ) := by
  have hq : 2/3 < min p 1 := lt_min hp (by norm_num)
  obtain ⟨C, hC, H⟩ := Flat.bounded_flat hq (min_le_right _ _) hM (by positivity : 0 ≤ 1+v) (by linarith : 0 < K)
  refine ⟨5 * lam * (C + 1) + 16 * (2 + M^2), by positivity, fun n hn f hf => ?_⟩
  have hB := hf.bdens
  obtain ⟨T, hT, hm, hc⟩ := H f hB (Flat.lower_order (by linarith) (min_le_left _ _) hf.roughLE) n hn
  have h2 : MemLp f 2 (volume.restrict (Icc 0 1)) := by rw [unit_eq]; exact hB.memLp
  have hF : ∫ x in (0:ℝ)..1, f x ^ 2 ≤ 1 + M^2 := by
    have := intervalIntegral.integral_mono_on zero_le_one ((bdens_sdens hB).sq 0 1)
      (intervalIntegrable_const (c := M^2)) fun x _ => pow_le_pow_left₀ (hB.nonneg x) (hB.le x) 2
    rw [intervalIntegral.integral_const] at this
    simp only [sub_zero, smul_eq_mul, one_mul] at this
    linarith
  refine ((h4 f (fun x _ => hf.nonneg x) hf.mass h2 n hn).2 T hT ((massive_iff (by omega)).mp hm)).trans ?_
  rw [flatCost_eq hT hf.mass h2]
  refine (Flat.absorb_power_flat hn hlam (sq_nonneg M) hF hc).trans_eq ?_
  rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]

/-- On the class f ≤ M, V_p(f) ≤ v the rule B has the rate r(n), and no estimator has a better one. Here c and A do not
depend on f or n. An estimator is any measurable function of the sample and the place. -/
def BestOnClass (B : ∀ n, Sample n → Bins) (p M v : ℝ) (r : ℕ → ℝ) : Prop := ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
  (∀ n : ℕ, 2 ≤ n → ∀ f, RoughClass p M v f →
    ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n ≤ ENNReal.ofReal (A * r n)) ∧
  ∀ᶠ n : ℕ in atTop, ∀ g : Sample n → ℝ → ℝ, Measurable (Function.uncurry g) → ∃ f, RoughClass p M v f ∧
    ENNReal.ofReal (c * r n) ≤ ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((g X x - f x)^2)) ∂samples f n

/-- **One pruned tree is best on every class.** There is a rule B that takes a tree with the largest gain minus 2500 times
the price N / (n² |I|), among the trees that cut only intervals with at least 100 log n observations. Let M > 1 and v > 0.
On the class f ≤ M, V_p(f) ≤ v it has the rate n^(-2/3) for p > 2/3, and the rate (log n / n)^(2/3) for p = 2/3. No
estimator has a better rate. B is the same for all classes and knows none of p, M and v. Its histogram is measurable, so it
is one of these estimators. -/
theorem flat_class : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ FlatRule 2500 100 B ∧
    (∀ n, Measurable (Function.uncurry fun (X : Sample n) x => hist X (B n X) x)) ∧
    ∀ M v : ℝ, 1 < M → 0 < v → (∀ p > 2/3, BestOnClass B p M v fun n => (n:ℝ)^(-(2/3):ℝ)) ∧
      BestOnClass B (2/3) M v fun n => (Real.log n / n)^(2/3:ℝ) := by
  obtain ⟨B, h1, hm, h3, h4⟩ := flat_tree (lam := 2500) (K := 100) le_rfl le_rfl
  have up {p M v R : ℝ} {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} (hf : RoughClass p M v f)
      (h : ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ R) :
      ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n ≤ ENNReal.ofReal R := by
    have h2 : MemLp f 2 (volume.restrict (Icc 0 1)) := by rw [unit_eq]; exact hf.bdens.memLp
    rw [risk_lintegral h2 (h4 f (fun x _ => hf.nonneg x) hf.mass h2 n hn).1]
    exact ENNReal.ofReal_le_ofReal h
  refine ⟨B, h1, h3, hm, fun M v hM hv => ⟨fun p hp => ?_, ?_⟩⟩
  · obtain ⟨A, hA, H⟩ := h4.sharp_class (by norm_num) (by norm_num) hp (by linarith : 0 < M) hv
    obtain ⟨c, hc, L⟩ := class_lower (by linarith : 0 < p) hM hv
    exact ⟨c, A, hc, hA, fun n hn f hf => up hn hf (H n hn f hf), (eventually_ge_atTop 1).mono L⟩
  · obtain ⟨A, hA, H⟩ := h4.rough_class (by norm_num) (by norm_num) le_rfl (by linarith : 0 < M) hv
    obtain ⟨c, hc, L⟩ := log_needed hM hv
    refine ⟨c, A, hc, hA, fun n hn f hf => up hn hf (H f hf n hn), L.mono fun n L g hg => ?_⟩
    obtain ⟨f, a1, a2, -, a4, a5, a6⟩ := L g hg
    exact ⟨f, ⟨a1.meas, a1.nonneg, a2, a1.mass, a4, a5⟩, a6⟩

end Survey
