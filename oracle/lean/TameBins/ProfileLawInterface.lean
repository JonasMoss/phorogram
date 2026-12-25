module

public import TameBins.ProfileInterface

/-!
# The contents law for index below 3/2: windows, the functions `ρ`, the ends, as statements

Sections 3 to 7 of `oracle/notes/contents-proof.md`. The index `k = 0` stands for the number of all
occupied bins.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile
open OracleCount (Bins sampleMass)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place Frame)

variable {n : ℕ}

/-- `n t f(t)` for the distance `t = x - z`. -/
def strength (f : ℝ → ℝ) (n : ℕ) (z x : ℝ) : ℝ := n * ((x - z) * f x)

/-- The number of occupied bins whose last observation has its place in `J`. -/
def allAt (f : ℝ → ℝ) (r₀ : ℝ) (r₁ : EReal) (J : Set ℝ) (X : Fin n → ℝ) (P : Bins) : ℕ :=
  {e ∈ (P : Set (ℝ × ℝ)) | ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ seg r₀ r₁ ∧ place f n r₀ (X i) ∈ J ∧
    ∀ j, X j ∈ Ico e.1 e.2 → X j ≤ X i}.ncard

/-- All occupied bins for `k = 0`, and the bins with `k` observations for `k ≥ 1`. -/
def tallyAt (f : ℝ → ℝ) (r₀ : ℝ) (r₁ : EReal) (J : Set ℝ) (X : Fin n → ℝ) (P : Bins) (k : ℕ) : ℕ :=
  if k = 0 then allAt f r₀ r₁ J X P else lastAt f r₀ r₁ J X P k

/-- The places between `α` and `β`, in the original coordinates. -/
def between (f : ℝ → ℝ) (n : ℕ) (r₀ : ℝ) (r₁ : EReal) (α β : ℝ) : Set ℝ :=
  {x ∈ seg r₀ r₁ | place f n r₀ x ∈ Ioo α β}

/-- The integral of `ρ (strength)` over the places between `α` and `β`. -/
def total (ρ : ℝ → ℝ) (f : ℝ → ℝ) (n : ℕ) (z r₀ : ℝ) (r₁ : EReal) (α β : ℝ) : ℝ :=
  ∫ x in between f n r₀ r₁ α β, ρ (strength f n z x) * (n * f x)

/-- Windows `(α n, β n)` in far regions in which `n t f(t)` varies slowly. -/
structure Window (f : ℝ → ℝ) (D : Set ℝ) (ε M z : ℝ) (r₀ : ℕ → ℝ) (r₁ : ℕ → EReal)
    (Y α β : ℕ → ℝ) : Prop where
  frame : ∀ᶠ n in atTop, Frame f D n M z (r₀ n) (r₁ n) (Y n)
  anti : ∀ᶠ n in atTop, AntitoneOn f (seg (r₀ n) (r₁ n))
  start : ∀ᶠ n : ℕ in atTop, 24 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ α n
  long : Tendsto (fun n => β n - α n) atTop atTop
  room : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, β n + C * Real.log n ≤ Y n
  half : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, β n + C * Real.log n ≤ n / 2
  low : ∀ᶠ n in atTop, ∀ x ∈ between f n (r₀ n) (r₁ n) (α n) (β n), ε ≤ strength f n z x
  slow : ∀ L η : ℝ, 0 < L → 0 < η → ∀ᶠ n in atTop,
    ∀ x ∈ between f n (r₀ n) (r₁ n) (α n) (β n), ∀ x' ∈ between f n (r₀ n) (r₁ n) (α n) (β n),
      |place f n (r₀ n) x - place f n (r₀ n) x'| ≤ L →
        |strength f n z x - strength f n z x'| ≤ η

/-! ### The law of large numbers -/

/-- **Law of large numbers, with an error** (Proposition 11). The functions `e k` depend on `ε`, `M`
and the error `η`, and not on the density. -/
def ErrorLawGoal : Prop := ∀ ε M η : ℝ, 0 < ε → ε ≤ M → 0 < η → ∃ e : ℕ → ℝ → ℝ,
  (∀ k, ContinuousOn (e k) (Icc ε M)) ∧ (∀ k, ∀ lam ∈ Icc ε M, 0 ≤ e k lam ∧ e k lam ≤ 1) ∧
  (∀ K : ℕ, ∀ lam ∈ Icc ε M, |e 0 lam - ∑ k ∈ Finset.range K, e (k + 1) lam| ≤ 1 / (K + 1)) ∧
  ∀ f D z r₀ r₁ Y α β, Window f D ε M z r₀ r₁ Y α β → ∀ k, ∀ᶠ n in atTop,
    (samples f n).real {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
      |(tallyAt f (r₀ n) (r₁ n) (Ioo (α n) (β n)) X P k : ℝ) -
        total (e k) f n z (r₀ n) (r₁ n) (α n) (β n)| ≤ η * (β n - α n)} ≤ η

/-- **Many bins** (Lemma 11a). -/
def ManyGoal : Prop := ∀ ε M : ℝ, 0 < ε → ε ≤ M → ∃ c : ℝ, 0 < c ∧
  ∀ f D z r₀ r₁ Y α β, Window f D ε M z r₀ r₁ Y α β → ∀ᶠ n in atTop,
    (samples f n).real {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
      c * (β n - α n) ≤ allAt f (r₀ n) (r₁ n) (Ioo (α n) (β n)) X P} ≤ 1 / 2

/-! ### The functions `ρ` -/

/-- `ρ k lam` is the number of bins with `k` observations per observation where `n t f(t)` is `lam`
(Proposition 13, Lemmas 14 and 15). -/
structure IsProfile (ρ : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ k, ContinuousOn (ρ k) (Ioi 0)
  mem : ∀ k, ∀ lam : ℝ, 0 < lam → 0 ≤ ρ k lam ∧ ρ k lam ≤ 1
  pos : ∀ lam : ℝ, 0 < lam → 0 < ρ 0 lam
  sum : ∀ lam : ℝ, 0 < lam → HasSum (fun k => ρ (k + 1) lam) (ρ 0 lam)
  large : ∃ C : ℝ, ∀ lam : ℝ, 0 < lam → ρ 0 lam ≤ C * lam ^ (-(1 / 3) : ℝ)
  small : ∀ k, ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), Tendsto (fun s : ℝ =>
    (∫ lam in (1 - κ) * s..s, ρ k lam * lam ^ (-(20 / 21) : ℝ)) /
      ∫ lam in (1 - κ) * s..s, lam ^ (-(20 / 21) : ℝ)) (𝓝[>] 0)
    (𝓝 (√(Real.exp 1) / 2 * if k = 0 then 1 else sparse k))
  law : ∀ ε M : ℝ, 0 < ε → ε ≤ M → ∀ f D z r₀ r₁ Y α β, Window f D ε M z r₀ r₁ Y α β →
    ∀ k, ∀ η : ℝ, 0 < η → Tendsto (fun n =>
      (samples f n).real {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
        |(tallyAt f (r₀ n) (r₁ n) (Ioo (α n) (β n)) X P k : ℝ) -
          total (ρ k) f n z (r₀ n) (r₁ n) (α n) (β n)| ≤ η * (β n - α n)}) atTop (𝓝 0)

def ProfileGoal : Prop := ∃ ρ, IsProfile ρ

/-! ### The laws, the ends, and the theorem -/

/-- `∫ ρ_k(s) s^(-1/p) ds`. -/
def weight (ρ : ℕ → ℝ → ℝ) (p : ℝ) (k : ℕ) : ℝ := ∫ s in Ioi (0 : ℝ), ρ k s * s ^ (-(1 / p))

/-- The law of the contents for index `p < 3/2`. -/
def lawOf (ρ : ℕ → ℝ → ℝ) (p : ℝ) (k : ℕ) : ℝ :=
  if p = 1 then sparse k else weight ρ p k / weight ρ p 0

/-- **The laws** (Lemma 16). -/
def LawsGoal : Prop := ∀ ρ, IsProfile ρ →
  (∀ p ∈ Ioo (1 : ℝ) (3 / 2), 0 < weight ρ p 0 ∧
    ∀ k, IntegrableOn (fun s => ρ k s * s ^ (-(1 / p))) (Ioi 0)) ∧
  (∀ p ∈ Ico (1 : ℝ) (3 / 2), (∀ k, 0 ≤ lawOf ρ p (k + 1)) ∧
    HasSum (fun k => lawOf ρ p (k + 1)) 1) ∧
  ∀ k, 1 ≤ k → ContinuousOn (fun p => lawOf ρ p k) (Ico 1 (3 / 2))

/-- **The ends** (section 6). `a i n` is the size of the end `i`. For each `v` there is a window in
each leading end, and all other places hold few bins. Ends to the left are reflected, `s = -1`. -/
def TailsGoal : Prop := ∀ f D, Shape f → LogShape f → IsDomain f D → 1 < index f →
  index f < 3 / 2 →
  ∃ (N : ℕ) (s z : Fin N → ℝ) (a : Fin N → ℕ → ℝ) (d : ℝ → ℝ), 0 < N ∧
    (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ i, Tendsto (a i) atTop atTop) ∧ Tendsto d (𝓝[>] 0) (𝓝 0) ∧
    ∀ v ∈ Ioo (0 : ℝ) (1 / 4), ∃ (ε M : ℝ) (r₀ : Fin N → ℕ → ℝ) (r₁ : Fin N → ℕ → EReal)
      (Y α β : Fin N → ℕ → ℝ), 0 < ε ∧ ε ≤ M ∧
      (∀ i, Window (fun x => f (s i * x)) {x | s i * x ∈ D} ε M (z i) (r₀ i) (r₁ i) (Y i) (α i)
        (β i)) ∧
      (∀ᶠ n in atTop, Pairwise fun i j => Disjoint
        {x | s i * x ∈ between (fun x => f (s i * x)) n (r₀ i n) (r₁ i n) (α i n) (β i n)}
        {x | s j * x ∈ between (fun x => f (s j * x)) n (r₀ j n) (r₁ j n) (α j n) (β j n)}) ∧
      (∀ i, ∃ C : ℝ, ∀ᶠ n in atTop, β i n - α i n ≤ C * a i n) ∧
      (∀ i, ∀ g : ℝ → ℝ, ContinuousOn g (Ioi 0) → Tendsto (fun n =>
        total g (fun x => f (s i * x)) n (z i) (r₀ i n) (r₁ i n) (α i n) (β i n) / a i n) atTop
        (𝓝 (∫ w in 2 * v..1 / v, g (w ^ (-(index f).toReal)) * w ^ (-(index f).toReal)))) ∧
      ∀ᶠ n in atTop, MeetD D f n
        (⋃ i, {x | s i * x ∈ between (fun x => f (s i * x)) n (r₀ i n) (r₁ i n) (α i n) (β i n)})ᶜ
        (d v * ∑ i, a i n)

/-- **The contents law for index below 3/2.** The part of `ContentsLaw` for these densities. -/
def LowContentsLaw : Prop := ∃ π : ℝ → ℕ → ℝ,
  (∀ p ∈ Ico (1 : ℝ) (3 / 2), (∀ k, 0 ≤ π p (k + 1)) ∧ HasSum (fun k => π p (k + 1)) 1) ∧
  (∀ k, 1 ≤ k → π 1 k = sparse k) ∧
  (∀ k, 1 ≤ k → ContinuousOn (fun p => π p k) (Ico 1 (3 / 2))) ∧
  ∀ f D, Shape f → LogShape f → IsDomain f D → index f < 3 / 2 →
    ∀ ε : ℝ, 0 < ε → Likely f D fun _ c =>
      ∑' k, |share c (k + 1) - π (index f).toReal (k + 1)| ≤ ε

end TameBins.Profile
