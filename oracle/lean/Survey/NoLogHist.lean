import Survey.NoLog
import Survey.FlatPrice
import NoLog.Hist.Main

/-! # One histogram rule without a logarithm, for densities without a bound

The pruned tree of `Survey.flat_tree` cuts only intervals with at least K log n observations, and this floor costs a power of
log n (`Survey.floor_log`). Here there is no floor. Instead the price of a cut grows slowly with the number N of observations
in the interval I: it is 960 (1 + log⁺(N / (n^(4/3) |I|²))) N / (n² |I|), five times the price of `Survey.no_log`. The
estimate is a histogram of counts, and it has the rate n^(-2/3) on the densities with V_p(f²) ≤ W, p > 2/3. -/

open MeasureTheory Set Function
open scoped ENNReal
noncomputable section
namespace Survey
open NoLog SampleTree OracleCount.PrunedTree

variable {n : ℕ}

/-- The price of a cut: 960 (1 + log⁺(N / (n^(4/3) |I|²))) N / (n² |I|), with the number N of observations in I. -/
def slowPrice (X : Sample n) (i : ℕ × ℕ) : ℝ :=
  960 * (1 + Real.posLog (count X (dyad i) / ((n:ℝ)^(4/3:ℝ) * (1/2^i.1)^2))) * flatPrice X i

/-- B cuts as a tree with the largest gain minus this price at the sample. Every tree is allowed. -/
def SlowRule (B : ∀ n, Sample n → Bins) : Prop :=
  ∀ n X, ∃ T, CutTree n T ∧ B n X = treeBins T ∧ ∀ S, CutTree n S →
    ∑ i ∈ S, (cutGain X i - slowPrice X i) ≤ ∑ i ∈ T, (cutGain X i - slowPrice X i)

theorem measurable_slow (i : ℕ × ℕ) : Measurable fun X : Sample n => cutGain X i - slowPrice X i := by
  have h : ∀ i, Measurable fun X : Sample n => (count X (dyad i) : ℝ) := fun i => by
    simp only [dyad, count_hits]; exact (bd_hits measurableSet_Ico).1
  have h0 := h i; have h1 := h (leftHalf i); have h2 := h (rightHalf i)
  have h3 : Measurable Real.posLog := Real.continuous_posLog.measurable
  unfold cutGain slowPrice flatPrice
  fun_prop

/-- The score of a cut in the words of `NoLog`. -/
theorem slow_place (hn : 1 ≤ n) (X : Sample n) (I : Node) :
    cutGain X (place I) - slowPrice X (place I) = len I * (raw X I ^ 2 - fee X I) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have e0 : leftHalf (place I) = place (I ++ [false]) := (place_left I).symm
  have e1 : rightHalf (place I) = place (I ++ [true]) := (place_right I).symm
  have e2 : (1/2^(place I).1 : ℝ) = len I := by rw [len, one_div_pow]; rfl
  have hl := len_pos I
  have e3 : (2^(place I).1 : ℝ) = 1 / len I := by rw [← e2, one_div_one_div]
  rw [cutGain, slowPrice, flatPrice, e0, e1, e2, e3, number_place, number_place, number_place, raw, fee, diff, NoLog.price, base]
  field_simp; ring

/-- **The rate of every such rule**, already on the larger class. C depends only on p and W. -/
theorem SlowRule.rate {B : ∀ n, Sample n → Bins} (hB : SlowRule B) {p : ℝ} (hp : 2/3 < p) (W : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ f, DyadicClass p W f →
      ∫⁻ X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n ≤
        ENNReal.ofReal (C * (n:ℝ)^(-(2/3:ℝ))) := by
  obtain ⟨C, hC, H⟩ := NoLog.hist_rate hp (le_max_right W 0)
  refine ⟨C, hC, fun n hn f h => ?_⟩
  choose T h1 h2 h3 using hB n
  simp only [h2]
  exact H n hn f h.dens (fun S hS => (h.rough S hS).trans (le_max_left _ _)) T (fun X i => cutGain X i - slowPrice X i) h1
    (fun X I => slow_place hn X I) h3

/-- **One histogram rule without a logarithm.** There is a rule B, computed from the sample alone, that takes a tree with the
largest gain minus the price `slowPrice`. Its histogram has the number of observations in each bin, over n times the length,
as its height, and it is measurable in the sample and the place. For all p > 2/3 and W there is a C such that for every
n ≥ 1 and every density f on [0,1] with V_p(f²) ≤ W over dyadic intervals its mean loss is at most C n^(-2/3). There is no
bound on f. By `Survey.no_log` no estimator has a better rate. -/
theorem no_log_hist : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ SlowRule B ∧
    (∀ n, Measurable (uncurry fun (X : Sample n) x => hist X (B n X) x)) ∧
    ∀ p > 2/3, ∀ W : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ f, DyadicClass p W f →
      ∫⁻ X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n ≤
        ENNReal.ofReal (C * (n:ℝ)^(-(2/3:ℝ))) := by
  obtain ⟨h1, h2⟩ := best_rule (s := fun n X i => cutGain X i - slowPrice (n := n) X i) fun n i => measurable_slow i
  have h3 : SlowRule fun n X => treeBins (top (fun X i => cutGain X i - slowPrice (n := n) X i) X) :=
    fun n X => ⟨_, top_tree _ X, rfl, fun S hS => top_best _ X hS⟩
  exact ⟨_, h1, h3, h2, fun p hp W => h3.rate hp W⟩

end Survey
