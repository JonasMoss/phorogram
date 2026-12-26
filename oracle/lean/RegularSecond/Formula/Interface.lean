module

public import RegularSecond.Noise.Avg
public import RegularSecond.Noise.LossTail
public import RegularSecond.GoalsFormula

/-! # What the formula worker offers, for every nonuniform density in H¹[0,1]

The loss is `riskAt f n m + noise f m X` (`lossAt_eq_noise`). Statements that are definitions here are
proved in the modules named in their docstrings. The general facts of `Noise` up to `Noise.Avg`
hold under `UnitH1`: `couple`, `phi_diff`, `exists_transfer`, `frA_op`, `frame_cov`, `frame_var`,
`frame_tail`, `menu_union`, `quadJ_far`, `quadJ_same`. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Formula

variable {f f' : ℝ → ℝ} {n m : ℕ}

/-- $D_m=L(m)-M(m)$ for observations in (0,1]. -/
def noise (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) : ℝ := quadPart 0 lossWeights f m X

theorem lossAt_eq_noise (hf : UnitH1 f f') (hm : 0 < m) (hn : 0 < n) {X : Fin n → ℝ}
    (hX : Inside X) : lossAt f m X = riskAt f n m + noise f m X := lossAt_split hf hm hn hX

/-- $V=2\|f\|^2m_0/n^2$. -/
def vol (f f' : ℝ → ℝ) (n : ℕ) : ℝ := 2 * (∫ x in (0:ℝ)..1, f x ^ 2) * (bestCount f' n / n ^ 2)

/-- m is within a relative distance 1/T of m₀. -/
def Near (f' : ℝ → ℝ) (T n m : ℕ) : Prop := T * |(m:ℝ) - bestCount f' n| ≤ bestCount f' n

/-- The matrix of the Gaussian version of $D_m$ on a grid of M cells, m ∣ M. -/
def lossA (f : ℝ → ℝ) (n M m : ℕ) : Matrix (Fin M) (Fin M) ℝ := Noise.frA 0 lossWeights f n M m

/-- The Gaussian version of the noise on the finite menu `Noise.menuF n`, 0 elsewhere. -/
def gNoise (f : ℝ → ℝ) (n M : ℕ) (w : Fin M → ℝ) (m : ℕ) : ℝ :=
  if m ∈ Noise.menuF n then gForm (lossA f n M m) 0 w else 0

/-- (4), proved in `Formula.Risk`: far from m₀ the risk is large. -/
def RiskGap (f f' : ℝ → ℝ) : Prop := ∀ ε > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m →
  ε * bestCount f' n < |(m:ℝ) - bestCount f' n| →
    unitRisk f n + c * ((m + bestCount f' n) / n) ≤ riskAt f n m

/-- Lemma 1(ii) with a margin and a rate, proved in `Formula.Localize`: far from m₀ the loss is
large, for all m at once. -/
def LossGap (f f' : ℝ → ℝ) : Prop := ∀ ε > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
  sampleLaw f n {X | ¬ (Inside X ∧ ∀ m : ℕ, 0 < m → ε * bestCount f' n < |(m:ℝ) - bestCount f' n| →
    unitRisk f n + c * ((m + bestCount f' n) / n) ≤ lossAt f m X)} ≤ ENNReal.ofReal (C / n)

/-- Lemma 2, proved in `Formula.Cov`. -/
def LossCov (f f' : ℝ → ℝ) : Prop := ∀ δ > (0:ℝ), ∃ T : ℕ, ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M → n ≤ M →
  ∀ m, m ∣ M → Near f' T n m → |gVar (lossA f n M m) 0 - vol f f' n| ≤ δ * vol f f' n ∧
    ∀ m', m' ∣ M → Near f' T n m' → (T:ℝ) ≤ |(m:ℝ) - m'| →
      |gCov (lossA f n M m) 0 (lossA f n M m') 0 - 2 / 3 * vol f f' n| ≤ δ * vol f f' n

theorem frB_zero (f : ℝ → ℝ) (n M m : ℕ) : Noise.frB 0 f n M m = 0 := by
  have h (m) : Noise.gridB 0 f n M m = 0 := by ext k; simp [Noise.gridB]
  simp [Noise.frB, h, Noise.projV]

theorem form_eq_noise (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) : form 0 lossWeights 0 f m X = noise f m X := by
  simp [form, noise]

theorem gFam_eq (f : ℝ → ℝ) (n M : ℕ) (w : Fin M → ℝ) :
    Noise.gFam 0 lossWeights 0 f n M w = gNoise f n M w := by
  ext m; simp [Noise.gFam, gNoise, lossA, frB_zero]

theorem lossWeights_far (l : ℕ) (h : 0 < l) : lossWeights l = 0 := by simp [lossWeights, h.ne']

/-- **Transfer.** Events about the noise on the menu $n^{1/3}/\log n\le m\le n^{1/3}\log n$ have at
most the probability of slightly larger events about one normal vector, up to O(1/n). -/
theorem noise_transfer (hf : UnitH1 f f') : ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ → ℕ, ∀ᶠ n : ℕ in atTop,
    0 < M n ∧ n ≤ M n ∧ (∀ m ∈ Noise.menuF n, m ∣ M n) ∧
    ∀ E S : Set (ℕ → ℝ), MeasurableSet E → MeasurableSet S →
    (∀ z z' : ℕ → ℝ, (∀ m ∈ Noise.menuF n, |z m - z' m| ≤ log n ^ 5 / n) → z ∈ E → z' ∈ S) →
    sampleLaw f n {X | (fun m => noise f m X) ∈ E} ≤
      ENNReal.ofReal (C / n) + normalLaw (Fin (M n)) {w | gNoise f n (M n) w ∈ S} := by
  simpa only [form_eq_noise, gFam_eq] using Noise.exists_transfer hf lossWeights_far 0

/-- Symmetry and operator norm of the Gaussian loss noise. -/
theorem lossA_op (hf : UnitH1 f f') : ∃ C : ℝ, 0 < C ∧ ∀ {n m M : ℕ}, 0 < n → 0 < m → 0 < M → m ∣ M →
    (lossA f n M m).IsSymm ∧ OpBound (lossA f n M m) (C / n) := by
  obtain ⟨C, hC, h⟩ := Noise.frA_op hf lossWeights_far
  exact ⟨C, hC, fun hn hm hM hd => ⟨Noise.frA_symm _ _ _ _ _ _, (h hn hm hM hd).2⟩⟩

/-- Covariances for any two numbers of bins ≥ b, up to terms that are negligible near m₀. -/
theorem lossA_cov (hf : UnitH1 f f') : ∃ C : ℝ, 0 < C ∧ ∀ {n m m' M : ℕ}, 0 < n → 0 < m → 0 < m' →
    0 < M → m ∣ M → m' ∣ M → ∀ b : ℕ, 0 < b → b ≤ m → b ≤ m' →
    |gCov (lossA f n M m) 0 (lossA f n M m') 0 - 2 * m' / n ^ 2 * Noise.quadJ 0 lossWeights f m m'| ≤
      C * (1 / n ^ 2 + 1 / (n * M * b) + 1 / (n * b ^ 4)) := by
  simpa [frB_zero, lossA] using Noise.frame_cov hf lossWeights_far 0

end OracleCount.RegularSecond.Formula
