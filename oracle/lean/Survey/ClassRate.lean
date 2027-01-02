import Survey.PrunedTree
import Survey.ClassBound
import PrunedTree.Pole
import PrunedTree.ClassTree

/-! # One rule for poles and for classes with poles

The pruned tree of `Survey.pruned_tree` reaches two exponents, up to powers of log n: the one of the best bins at a pole
(1-β) x^(-β), and the one of the lower bound `Survey.class_bound`. It knows neither β nor the class. The upper
bound in Theorem 8 of oracle/entries/roughness.md is the one of `Survey.flat_rule`, for a price without a logarithm. -/

open MeasureTheory Set Filter
noncomputable section
namespace Survey
open OracleCount OracleCount.PrunedTree

/-- For every sample the bins come from a tree with the largest gain minus lam times the price. -/
def PrunedRule (lam : ℝ) (B : ∀ n, Sample n → Bins) : Prop :=
  ∀ n X, ∃ T, CutTree n T ∧ B n X = treeBins T ∧ ∀ S, CutTree n S →
    ∑ i ∈ S, (cutGain X i - lam * cutPrice X i) ≤ ∑ i ∈ T, (cutGain X i - lam * cutPrice X i)

/-- The bound of `Survey.pruned_tree`, for a given rule B: for every density its mean loss is at most a multiple of what
any tree costs that is chosen with f known. -/
def TreeBound (lam : ℝ) (B : ∀ n, Sample n → Bins) : Prop :=
  ∀ f : ℝ → ℝ, (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) → ∫ x in (0:ℝ)..1, f x = 1 → MemLp f 2 (volume.restrict (Icc 0 1)) →
    ∀ n, 1 ≤ n → Integrable (fun X => loss f (hist X (B n X))) (samples f n) ∧
      ∀ T, CutTree n T → ∫ X, loss f (hist X (B n X)) ∂samples f n ≤
        100 * lam * (loss f (binMeans f (treeBins T)) + ∑ i ∈ T, truePrice f n i) +
          32 / n^4 * (1 + ∫ x in (0:ℝ)..1, f x^2)

/-- From a good tree to the mean loss. -/
theorem absorb {lam C F l c r : ℝ} {n k : ℕ} (hn : 1 ≤ n) (hlam : 0 ≤ lam) (hF : 0 ≤ F) (hl : 1 ≤ l) (hr : r ≤ 1)
    (h : c ≤ C * l^k * (n:ℝ)^(-r)) :
    100 * lam * c + 32 / n^4 * (1 + F) ≤ (100 * lam * C + 32 * (1+F)) * l^k * (n:ℝ)^(-r) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / (n:ℝ)^4 ≤ (n:ℝ)^(-r) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
  have h2 : 1 / (n:ℝ)^4 ≤ l^k * (n:ℝ)^(-r) := h1.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl))
  calc _ = 100 * lam * c + 32 * (1+F) * (1/(n:ℝ)^4) := by ring
    _ ≤ 100 * lam * (C * l^k * (n:ℝ)^(-r)) + 32 * (1+F) * (l^k * (n:ℝ)^(-r)) := by gcongr
    _ = _ := by ring

theorem one_le_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]

/-- The rates of `Survey.pruned_rate` for every rule with the bound. -/
theorem TreeBound.rates {lam : ℝ} {B : ∀ n, Sample n → Bins} (hlam : 60000 ≤ lam) (h4 : TreeBound lam B) :
    (∀ β : ℝ, 0 < β → β < 1/2 → ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∫ X, loss (pole β) (hist X (B n X)) ∂samples (pole β) n ≤
        C * Real.log n ^ k * (n:ℝ)^(-min (2/3) ((1-2*β)/(1-β)))) ∧
    ∀ α p L b : ℝ, 0 < α → α ≤ 1 → 0 < p → p ≤ 2 → 0 < L → b = 1/p - α → 0 < b → b < 1/2 →
      ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ f, StepClass α p L f →
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n ≤
          ENNReal.ofReal (C * Real.log n ^ k * (n:ℝ)^(-min (2*α/(2*α+1)) ((1-2*b)/(1-b)))) := by
  have hlam0 : 0 ≤ lam := by linarith
  refine ⟨fun β h0 hβ => ?_, fun α p L b hα _ hp hp2 hL hb hb0 hb1 => ?_⟩
  · obtain ⟨C, hC, k, h⟩ := Good.pole_tree h0 hβ
    obtain ⟨L, -, hf⟩ := pole_in_class (α := 1/2) h0 hβ (by norm_num) (by norm_num)
    have hF : 0 ≤ ∫ x in (0:ℝ)..1, pole β x^2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
    refine ⟨100 * lam * C + 32 * (1 + ∫ x in (0:ℝ)..1, pole β x^2), by positivity, k, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨T, hT, hc⟩ := h n hn
    refine ((h4 _ hf.nonneg hf.mass hf.square n (by omega)).2 T hT).trans ?_
    rw [cost_eq hT hf.mass hf.square]
    exact absorb (by omega) hlam0 hF (one_le_log hn) ((min_le_left _ _).trans (by norm_num)) hc
  · obtain ⟨C, hC, k, h⟩ := Good.class_tree hα hp hp2 hL hb hb0 hb1
    obtain ⟨F, hF, hF2⟩ := Good.class_square hα hp hp2 hL hb hb1
    refine ⟨100 * lam * C + 32 * (1 + F), by positivity, k, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with n hn f hf
    obtain ⟨T, hT, hc⟩ := h n hn f (stepClass_iff.mp hf)
    obtain ⟨hi, hm⟩ := h4 f hf.nonneg hf.mass hf.square n (by omega)
    rw [risk_lintegral hf.square hi]
    refine ENNReal.ofReal_le_ofReal ((hm T hT).trans ?_)
    rw [cost_eq hT hf.mass hf.square]
    refine le_trans ?_ (absorb (by omega) hlam0 hF.le (one_le_log hn) (Good.rate_le_one (α := α) hb0 hb1) hc)
    gcongr
    exact hF2 f (stepClass_iff.mp hf)

/-- **One rule for all poles and all classes.** Let lam ≥ 60000. There is a pruned tree B, a histogram from the sample,
with the following two properties. Its histogram is an estimator as in `Survey.class_bound`.

* At the pole (1-β) x^(-β), 0 < β < 1/2, its mean loss is at most C (log n)^k n^(-min(2/3, (1-2β)/(1-β))).
* Let 0 < α ≤ 1, 0 < p ≤ 2, L > 0 and 0 < b < 1/2 for b = 1/p - α. For large n its mean loss is at most
  C (log n)^k n^(-r) for every f in the class, with the exponent r of `Survey.class_bound`.

B does not depend on β, α, p, L or f. The numbers C and k, and how large n must be, do not depend on f. -/
theorem pruned_rate {lam : ℝ} (hlam : 60000 ≤ lam) : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ PrunedRule lam B ∧
    (∀ n, Measurable (Function.uncurry fun (X : Sample n) x => hist X (B n X) x)) ∧
    (∀ β : ℝ, 0 < β → β < 1/2 → ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∫ X, loss (pole β) (hist X (B n X)) ∂samples (pole β) n ≤
        C * Real.log n ^ k * (n:ℝ)^(-min (2/3) ((1-2*β)/(1-β)))) ∧
    ∀ α p L b : ℝ, 0 < α → α ≤ 1 → 0 < p → p ≤ 2 → 0 < L → b = 1/p - α → 0 < b → b < 1/2 →
      ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ f, StepClass α p L f →
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n ≤
          ENNReal.ofReal (C * Real.log n ^ k * (n:ℝ)^(-min (2*α/(2*α+1)) ((1-2*b)/(1-b)))) := by
  obtain ⟨B, h1, h2, h3, h4⟩ := pruned_tree hlam
  exact ⟨B, h1, h3, h2, TreeBound.rates hlam h4⟩

/-- **The worst case over a class is attained**, up to a power of log n. This is the partner of `Survey.class_bound`:
the same class, loss and exponent, here for 0 < p ≤ 2 and 0 < b. By `Survey.pruned_rate` one rule serves all classes. -/
theorem class_attained {α p L b : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hp : 0 < p) (hp2 : p ≤ 2) (hL : 0 < L)
    (hb : b = 1/p - α) (h0 : 0 < b) (h1 : b < 1/2) : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ f, StepClass α p L f →
      ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n ≤
        ENNReal.ofReal (C * Real.log n ^ k * (n:ℝ)^(-min (2*α/(2*α+1)) ((1-2*b)/(1-b)))) := by
  obtain ⟨B, h2, -, -, -, h⟩ := pruned_rate le_rfl
  exact ⟨B, h2, h α p L b hα hα1 hp hp2 hL hb h0 h1⟩

end Survey
