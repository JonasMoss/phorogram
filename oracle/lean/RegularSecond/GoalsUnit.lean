module

public import RegularSecond.Basic

/-! # The target statements with constants, on [0,1]

The value of hindsight and the ranking of lag rules, `oracle/notes/regular-ranking.md`. As in
`Goals`, these are definitions and nothing is claimed. A density on [0,1] is extended by 0, so that
`loss` and `risk` are integrals over [0,1]. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- A nonuniform density in H¹[0,1] with weak derivative f'. Nonzero values at 0 and 1 are allowed. -/
structure UnitH1 (f f' : ℝ → ℝ) : Prop where
  outside : ∀ x ∉ Icc (0:ℝ) 1, f x = 0
  nonneg : ∀ x, 0 ≤ f x
  mass : ∫ x in (0:ℝ)..1, f x = 1
  slope : MemLp f' 2 (volume.restrict (Icc 0 1))
  ftc : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t
  nonuniform : 0 < ∫ x in (0:ℝ)..1, f' x ^ 2

/-- (S): the L² modulus of f' is also O(δ^{1/2}). Kinks are allowed. -/
structure UnitDensity (f f' : ℝ → ℝ) : Prop extends UnitH1 f f' where
  modulus : ∃ C : ℝ, ∀ t ∈ Ioc (0:ℝ) 1, ∫ x in (0:ℝ)..(1 - t), (f' (x + t) - f' x) ^ 2 ≤ C * t

/-- $A=\int f'^2$. -/
def slopeEnergy (f' : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, f' x ^ 2

/-- $m_0=(An/6)^{1/3}$. -/
def bestCount (f' : ℝ → ℝ) (n : ℕ) : ℝ := (slopeEnergy f' * n / 6) ^ (1/3 : ℝ)

/-- $\gamma_n=\|f\|\sqrt{m_0\log m_0}/n$. -/
def unitScale (f f' : ℝ → ℝ) (n : ℕ) : ℝ :=
  √(∫ x in (0:ℝ)..1, f x ^ 2) * √(bestCount f' n * log (bestCount f' n)) / n

/-- Loss and risk with m equal bins. -/
def lossAt {n : ℕ} (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) : ℝ := loss f (1 / m) 0 X
def riskAt (f : ℝ → ℝ) (n m : ℕ) : ℝ := risk f n (1 / m) 0

/-- The least risk of a number of bins fixed in advance. -/
def unitRisk (f : ℝ → ℝ) (n : ℕ) : ℝ := ⨅ m : {m : ℕ // 0 < m}, riskAt f n m

/-- What hindsight is worth on [0,1]. -/
def unitGain (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  unitRisk f n - ∫ X, ⨅ m : {m : ℕ // 0 < m}, lossAt f m X ∂sampleLaw f n

/-- **Goal 1.** Hindsight is worth exactly $\gamma_n$. -/
def HindsightUnit : Prop := ∀ f f' : ℝ → ℝ, UnitDensity f f' →
  (∀ n, AEMeasurable (fun X : Fin n → ℝ => ⨅ m : {m : ℕ // 0 < m}, lossAt f m X) (sampleLaw f n)) ∧
  Tendsto (fun n => unitGain f n / unitScale f f' n) atTop (𝓝 1)

/-- The numbers of bins from which a rule chooses. -/
def menu (n : ℕ) : Set ℕ :=
  {m | (n:ℝ) ^ (1/3 : ℝ) / log n ≤ m ∧ (m:ℝ) ≤ (n:ℝ) ^ (1/3 : ℝ) * log n}

/-- Total weight $s=\sum_{l\in\mathbb Z}a_l$ of symmetric weights with at most K lags. -/
def lagTotal (K : ℕ) (a : ℕ → ℝ) : ℝ := a 0 + 2 * ∑ l ∈ Finset.Icc 1 K, a l

/-- The criterion $sT_0-2\sum_{l\ge1}a_lS_l+\beta m/n$, a function of the bin counts only. -/
def lagCrit {n : ℕ} (K : ℕ) (a : ℕ → ℝ) (β : ℝ) (m : ℕ) (X : Fin n → ℝ) : ℝ :=
  m / n ^ 2 * (lagTotal K a * ∑ j ∈ Finset.range m, (count (1 / m) 0 X j : ℝ) ^ 2
    - ∑ l ∈ Finset.Icc 1 K, a l * ∑ j ∈ Finset.range (m - l),
      ((count (1 / m) 0 X (j + l : ℕ) : ℝ) - count (1 / m) 0 X j) ^ 2) + β * m / n

/-- $r=\int f'^2f/(A\|f\|^2)$. -/
def slopeRatio (f f' : ℝ → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1, f' x ^ 2 * f x) / (slopeEnergy f' * ∫ x in (0:ℝ)..1, f x ^ 2)

/-- The share of hindsight that the lag rule attains. -/
def lagShare (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) : ℝ :=
  (a 0 - a 1) / √(∑ l ∈ Finset.range (K + 1), (a l - a (l + 1)) ^ 2
    + 3 * slopeRatio f f' * lagTotal K a ^ 2)

/-- Weights for which the criterion has mean α M + const with α > 0. -/
structure LagRule (K : ℕ) (a : ℕ → ℝ) (β : ℝ) : Prop where
  lags : ∀ l, K < l → a l = 0
  mean : a 0 + β = -lagTotal K a - 12 * ∑ l ∈ Finset.Icc 1 K, (l:ℝ) ^ 2 * a l
  pos : 0 < a 0 + β

/-- **Goal 2.** Every minimizer of a lag criterion over the menu attains the share. Probabilities
of sets that need not be measurable are outer measures. -/
def RankingUnit : Prop := ∀ (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (β : ℝ), UnitDensity f f' →
  LagRule K a β → ∀ ε > (0:ℝ), Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m ∈ menu n,
    (∀ k ∈ menu n, lagCrit K a β m X ≤ lagCrit K a β k X) ∧
    ε < |(unitRisk f n - lossAt f m X) / unitScale f f' n - lagShare f f' K a|}) atTop (𝓝 0)

/-- Biased cross-validation: $m[10n+\sum_j(N_{j+1}-N_j)^2]/n^2$. -/
def bcvWeights (l : ℕ) : ℝ := if l = 0 then 2 else if l = 1 then -1 else 0

theorem bcv_rule : LagRule 1 bcvWeights 10 := by
  refine ⟨fun l hl => ?_, ?_, ?_⟩
  · simp [bcvWeights, show l ≠ 0 by omega, show l ≠ 1 by omega]
  · norm_num [bcvWeights, lagTotal]
  · norm_num [bcvWeights]

theorem bcv_share (f f' : ℝ → ℝ) : lagShare f f' 1 bcvWeights = 3 / √10 := by
  norm_num [lagShare, bcvWeights, lagTotal, Finset.sum_range_succ]

end OracleCount.RegularSecond
