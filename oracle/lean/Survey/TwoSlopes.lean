import Survey.Basic
import WeakTrend.Main

/-! # The factor five

Theorem 4.4 of oracle/survey.md. A sample comes from one of the densities 1 + b(x - 1/2) and 1 - b(x - 1/2), and the
slope b is so small that nobody can see its sign. For an estimator, take the ratio of its mean loss to that of the best
histogram for the sample, and the larger of the two ratios. The least possible value tends to five.

* `factor_five`: this statement. An estimator is any measurable function of the sample, and it may also toss a coin. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Survey
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The density 1 + b(x - 1/2). -/
def tilted (b x : ℝ) : ℝ := 1 + b*(x - 1/2)

/-- An estimator gives a function on [0,1] for each sample X and each outcome s of a random experiment. -/
abbrev Estimator (n : ℕ) (Ω : Type*) := Sample n → Ω → ℝ → ℝ

/-- Its mean loss if the experiment has the law P. It may be infinite. -/
def meanLoss (P : Measure Ω) (f : ℝ → ℝ) (q : Estimator n Ω) : ℝ≥0∞ :=
  ∫⁻ X, (∫⁻ s, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((q X s x - f x)^2)) ∂P) ∂samples f n

/-- The mean loss divided by that of the best histogram for the sample. -/
def lossRatio (P : Measure Ω) (f : ℝ → ℝ) (q : Estimator n Ω) : ℝ≥0∞ :=
  meanLoss P f q / ENNReal.ofReal (∫ X, oracle f X ∂samples f n)

theorem lossRatio_eq (P : Measure Ω) (b : ℝ) (q : Estimator n Ω) : lossRatio P (tilted b) q =
    OracleCount.WeakTrend.estRisk P (OracleCount.WeakTrend.wline b) q /
      ENNReal.ofReal (OracleCount.WeakTrend.oracleRisk (OracleCount.WeakTrend.wline b) n) := by
  simp only [lossRatio, meanLoss, samples_eq, oracle_eq, ← restrict_Ioc_eq_restrict_Icc]
  rfl

/-- **The factor five.** Let b_n ≠ 0 and √n b_n → 0, and take the two densities 1 ± b_n (x - 1/2). For an estimator take
the larger of the two ratios of its mean loss to that of the best histogram for the sample. The least value of this over
all estimators, histograms or not, tends to 5. This holds for every random experiment that the estimators may use, also
for none. That the limit is 5 implies that the means of the best histogram are finite and positive for large n. -/
theorem factor_five {b : ℕ → ℝ} (h0 : ∀ n, b n ≠ 0) (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    Tendsto (fun n => ⨅ q : {q : Estimator n Ω // Measurable fun p : Sample n × Ω × ℝ => q p.1 p.2.1 p.2.2},
      max (lossRatio P (tilted (b n)) q.1) (lossRatio P (tilted (-b n)) q.1)) atTop (𝓝 5) := by
  simp only [lossRatio_eq]
  exact OracleCount.WeakTrend.ratio_five h0 hb P

/-- These are densities of the survey for |b| < 2. -/
theorem tilted_density {b : ℝ} (hb : |b| < 2) : Density (tilted b) :=
  density_iff.mpr (OracleCount.WeakTrend.wline_h1 hb)

end Survey
