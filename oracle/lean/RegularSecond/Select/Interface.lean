module

public import RegularSecond.GoalsUnit
public import RegularSecond.Shared.Loss

/-! # The split of the criteria into mean and noise, and what is needed about the noise

On [0,1] with m equal bins let $p_j$ be the bin probabilities and $\xi_j=N_j-np_j$. Then the loss is
`riskAt` + `quadPart` with weights $\delta_0$, and `lagCrit` is a term free of m, plus a mean, plus
`quadPart K a`, plus $2s$ `slopePart`, plus `crossPart`. The first three are proved in `Select`.

A local form is `form K a v` = `quadPart K a` + v `slopePart`. Everything needed about noise is
stated for one local form, since u₁Z + u₂D is again a local form. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {n : ℕ}

/-- $p_j$ -/
def pr (f : ℝ → ℝ) (m : ℕ) (j : ℕ) : ℝ := mass f (1 / m) 0 j

/-- $\xi_j=N_j-np_j$ -/
def xi (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) (j : ℕ) : ℝ :=
  (count (1 / m) 0 X (j : ℕ) : ℝ) - n * pr f m j

/-- $\frac m{n^2}\big[s\sum_j(\xi_j^2-\mathbb E\xi_j^2)
-\sum_{l=1}^Ka_l\sum_j((\xi_{j+l}-\xi_j)^2-\mathbb E(\xi_{j+l}-\xi_j)^2)\big]$. -/
def quadPart (K : ℕ) (a : ℕ → ℝ) (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) : ℝ :=
  m / n ^ 2 * (lagTotal K a * ∑ j ∈ Finset.range m, (xi f m X j ^ 2 - n * (pr f m j - pr f m j ^ 2))
    - ∑ l ∈ Finset.Icc 1 K, a l * ∑ j ∈ Finset.range (m - l),
      ((xi f m X (j + l) - xi f m X j) ^ 2
        - n * (pr f m j + pr f m (j + l) - (pr f m (j + l) - pr f m j) ^ 2)))

/-- $W=(P_n-P)(f_G-f)$. -/
def slopePart (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) : ℝ :=
  (∑ i, (avg f (1 / m) 0 (X i) - f (X i))) / n
    - ∫ x in (0:ℝ)..1, (avg f (1 / m) 0 x - f x) * f x

/-- The linear part of the lag differences. It is negligible. -/
def crossPart (K : ℕ) (a : ℕ → ℝ) (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) : ℝ :=
  -(2 * m / n * ∑ l ∈ Finset.Icc 1 K, a l * ∑ j ∈ Finset.range (m - l),
    (pr f m (j + l) - pr f m j) * (xi f m X (j + l) - xi f m X j))

/-- A local form. -/
def form (K : ℕ) (a : ℕ → ℝ) (v : ℝ) (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) : ℝ :=
  quadPart K a f m X + v * slopePart f m X

/-- The weights of the loss. -/
def lossWeights (l : ℕ) : ℝ := if l = 0 then 1 else 0

/-- Standard deviation of a local form with its window average removed, in units of that of the
loss: $\sigma^2=\sum_{l\ge0}(a_l-a_{l+1})^2+\frac34rv^2$. -/
def formSize (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (v : ℝ) : ℝ :=
  √(∑ l ∈ Finset.range (K + 1), (a l - a (l + 1)) ^ 2 + 3 / 4 * slopeRatio f f' * v ^ 2)

/-- The numbers of bins with $|m-m_0|\le m_0^{3/4+\eta}$. -/
def window (f' : ℝ → ℝ) (η : ℝ) (n : ℕ) : Finset ℕ :=
  Finset.Icc ⌈bestCount f' n - bestCount f' n ^ (3 / 4 + η)⌉₊
    ⌊bestCount f' n + bestCount f' n ^ (3 / 4 + η)⌋₊

/-- Average over the window. -/
def windowMean (f' : ℝ → ℝ) (η : ℝ) (n : ℕ) (Z : ℕ → ℝ) : ℝ :=
  (∑ m ∈ window f' η n, Z m) / (window f' η n).card

/-! ## Statements about the noise

Each is to be proved for all f, f' with `UnitDensity f f'` and all K, a, v with a l = 0 for l > K. -/

/-- (8): the maximum over the window is at most $(\sigma+\varepsilon)\gamma_n$. -/
def WindowUpper (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (v : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ η₀ > (0:ℝ), ∀ η ∈ Ioo 0 η₀, Tendsto (fun n : ℕ => sampleLaw f n
    {X | ∃ m ∈ window f' η n, (formSize f f' K a v + ε) * unitScale f f' n <
      form K a v f m X - windowMean f' η n fun k => form K a v f k X}) atTop (𝓝 0)

/-- (9): the maximum over the smaller window is at least $(\sigma-\varepsilon)\gamma_n$. -/
def WindowLower (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (v : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ η₀ > (0:ℝ), ∀ η ∈ Ioo 0 η₀, Tendsto (fun n : ℕ => sampleLaw f n
    {X | ∀ m ∈ window f' (-η) n, form K a v f m X - windowMean f' η n (fun k => form K a v f k X) <
      (formSize f f' K a v - ε) * unitScale f f' n}) atTop (𝓝 0)

/-- The window average is negligible (variance O(V)). -/
def MeanSmall (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (v : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ η₀ > (0:ℝ), ∀ η ∈ Ioo 0 η₀, Tendsto (fun n : ℕ => sampleLaw f n
    {X | ε * unitScale f f' n < |windowMean f' η n fun k => form K a v f k X|}) atTop (𝓝 0)

/-- 4.1 on the menu: the noise is small compared with the risk. -/
def MenuSmall (f : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (v : ℝ) : Prop :=
  ∀ κ > (0:ℝ), Tendsto (fun n : ℕ => sampleLaw f n
    {X | ∃ m ∈ menu n, κ * (m / n + 1 / m ^ 2) < |form K a v f m X|}) atTop (𝓝 0)

/-- 4.1 near $m_0$. A power of m₀ may be lost, since this only serves the localization. -/
def NearSmall (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (v : ℝ) : Prop :=
  ∀ η > (0:ℝ), Tendsto (fun n : ℕ => sampleLaw f n
    {X | ∃ m : ℕ, |m - bestCount f' n| ≤ bestCount f' n / 2 ∧
      bestCount f' n ^ (1 / 2 + η) / n < |form K a v f m X|}) atTop (𝓝 0)

/-- One grid fixed in advance: its noise has standard deviation of order $\sqrt{m_0}/n$. -/
def PointSmall (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (v : ℝ) : Prop :=
  ∀ ε > (0:ℝ), Tendsto (fun n : ℕ => sampleLaw f n
    {X | ε * unitScale f f' n < |form K a v f ⌈bestCount f' n⌉₊ X|}) atTop (𝓝 0)

/-- For expectations, only the lower tail of the loss: near $m_0$ at the scale γ_n, and for all
larger numbers of bins up to Bn at the scale of the risk, off an event of probability O(1/n). -/
def LossTail (f : ℝ → ℝ) : Prop := ∀ c > (0:ℝ), ∀ B > (0:ℝ), ∃ C > (0:ℝ),
  ∀ᶠ n : ℕ in atTop, sampleLaw f n
    {X | ∃ m : ℕ, c * (n:ℝ) ^ (1 / 3 : ℝ) ≤ m ∧ (m:ℝ) ≤ B * n ∧
      C * √(m * log n) / n < -quadPart 0 lossWeights f m X} ≤ ENNReal.ofReal (C / n)

/-- All that is needed about one local form. -/
structure FormFacts (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (v : ℝ) : Prop where
  upper : WindowUpper f f' K a v
  lower : WindowLower f f' K a v
  mean : MeanSmall f f' K a v
  point : PointSmall f f' K a v
  menu : MenuSmall f K a v
  near : NearSmall f f' K a v

/-- **The noise statement**, proved in `Noise`. -/
def NoiseFacts : Prop := ∀ (f f' : ℝ → ℝ), UnitDensity f f' → LossTail f ∧
  ∀ (K : ℕ) (a : ℕ → ℝ) (v : ℝ), (∀ l, K < l → a l = 0) → FormFacts f f' K a v

end OracleCount.RegularSecond
