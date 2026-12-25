module

public import TameBins.CriticalUnit
public import TameBins.ProfileMain
import Mathlib.Tactic

/-!
# The contents law at index 3/2: statements on the line

The written proofs are `oracle/notes/contents-high.md` (windows with many observations) and
`oracle/notes/contents-critical.md` (index 3/2, and continuity of the laws there).
-/

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open OracleCount OracleCount.LineCount OracleCount.SharpCount TameBins.Sparse.Ends

/-! ### Cells -/

/-- The length of a cell in `u = |log t|`. -/
def step : ℝ := Real.log 2 / 2

/-- The left end of the cell `v ≤ u ≤ v + step` of an arm. -/
def cellLeft (e : End) (v : ℝ) : ℝ := min (e.pt v) (e.pt (v + step))

/-- The length of this cell. -/
def cellLen (e : End) (v : ℝ) : ℝ := |e.pt (v + step) - e.pt v|

/-- The places with `v ≤ u < w` on an arm. -/
def strip (e : End) (v w : ℝ) : Set ℝ := e.pt '' Ico v w

/-- **(U).** The law of the bins inside a cell with many observations. The error is relative to
the number of bins in the cell. -/
def CellGoal : Prop := ∀ f D, Shape f → LogShape f → IsDomain f D → ∀ (e : End) (p : ℝ),
  Live f e → HasLim f e (p : EReal) → ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ K : ℕ,
    ∃ Λ v₀ : ℝ, ∀ (n : ℕ) (v : ℝ), v₀ ≤ v → Λ ≤ n * e.psi f v →
      samples f n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
        InsideLaw f (cellLeft e v) (cellLen e v)
          (ε * ∫ x in cellLeft e v..cellLeft e v + cellLen e v, rate f x) K X B} ≤
        ENNReal.ofReal δ

/-! ### The parts of the proof of (U) -/

/-- The loss with one more knot at `v`, minus the loss of the bin `[l,r)`. -/
def cutCost (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (l v r : ℝ) : ℝ :=
  binValue f X l v + binValue f X v r - binValue f X l r

/-- (C) at `v`, for all intervals inside a bin of `B`. -/
def CutIn (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (B : Bins) (v κ : ℝ) : Prop :=
  ∀ b ∈ B, ∀ l r, b.1 ≤ l → l < v → v < r → r ≤ b.2 → cutCost f X l v r ≤ κ

/-- Block D. Theorem A, with explicit constants in place of a sequence. -/
def WindowCut : Prop := ∀ φ, Smooth01 φ → ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ K : ℕ,
  ∃ κ σ Λ : ℝ, 0 < κ ∧ 0 < σ ∧ ∀ (f : ℝ → ℝ) (D : Set ℝ), Density f → IsDomain f D →
    ∀ (n : ℕ) (u w q : ℝ), 0 < w → u ∈ D → u + w ∈ D → (∫ x in u..u + w, f x) = q → 0 < q →
      Smooth01 (unitFun f u w q) → C1Near φ (unitFun f u w q) σ → Λ ≤ n * q →
      samples f n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
        CutIn f X B u (κ * (n * q) ^ (4 / 3 : ℝ) / (n ^ 2 * w)) ∧
        CutIn f X B (u + w) (κ * (n * q) ^ (4 / 3 : ℝ) / (n ^ 2 * w))} ≤ ENNReal.ofReal δ →
      samples f n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
        InsideLaw f u w (ε * ∫ x in u..u + w, rate f x) K X B} ≤ ENNReal.ofReal (2 * δ)

/-- Block E. Lemma C (`e.ρ = 1`) and part 1 of Lemma E (`e.ρ = -1`). No near fits. -/
def CutArm : Prop := ∀ f, Shape f → LogShape f → ∀ (e : End) (p : ℝ), Live f e →
  HasLim f e (p : EReal) → ∀ κ δ : ℝ, 0 < κ → 0 < δ → ∃ Λ v₀ : ℝ, ∀ (n : ℕ) (v : ℝ),
    v₀ ≤ v → Λ ≤ n * e.psi f v →
      samples f n {X | ¬∀ l r, l < e.pt v → e.pt v < r → (e.ρ = 1 ∨ e.z ∉ Icc l r) →
        cutCost f X l (e.pt v) r ≤
          κ * (n * e.psi f v) ^ (4 / 3 : ℝ) / (n ^ 2 * Real.exp (e.ρ * v))} ≤ ENNReal.ofReal δ

/-- Block F. Lemma D: a bin around a point of the arm does not reach the pole. -/
def NoCross : Prop := ∀ f D, Shape f → LogShape f → IsDomain f D → ∀ (e : End) (p : ℝ),
  e.ρ = -1 → Live f e → HasLim f e (p : EReal) → ∀ δ : ℝ, 0 < δ → ∃ Λ v₀ : ℝ,
    ∀ (n : ℕ) (v : ℝ), v₀ ≤ v → Λ ≤ n * e.psi f v →
      samples f n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → ∀ b ∈ B,
        b.1 < e.pt v → e.pt v < b.2 → e.z ∉ Icc b.1 b.2} ≤ ENNReal.ofReal δ

/-- The limit shape of a cell. -/
def cellLimit (e : End) (s : ℝ) : ℝ :=
  let c : ℝ := if e.σ = 1 then √2 - 1 else 1 / √2 - 1
  c / Real.log (1 + c) / (1 + c * s)

/-- Part 4 of contents-critical.md, as it is used in block G. -/
def CellShape : Prop := ∀ f, Shape f → LogShape f → ∀ (e : End) (p : ℝ), Live f e →
  HasLim f e (p : EReal) → ∀ σ : ℝ, 0 < σ → ∃ v₀ : ℝ, ∀ v ≥ v₀, ∃ q : ℝ, 0 < q ∧
    (∫ x in cellLeft e v..cellLeft e v + cellLen e v, f x) = q ∧
    Smooth01 (unitFun f (cellLeft e v) (cellLen e v) q) ∧
    C1Near (cellLimit e) (unitFun f (cellLeft e v) (cellLen e v) q) σ

/-- `f` is monotone on a far cell, and its values are within a factor 2. (Used with `CellShape`.) -/
def CellFlat : Prop := ∀ f, Shape f → LogShape f → ∀ (e : End) (p : ℝ), Live f e →
  HasLim f e (p : EReal) → ∀ᶠ v in atTop,
    Win f (cellLeft e v) (cellLen e v) (∫ x in cellLeft e v..cellLeft e v + cellLen e v, f x) ∧
    FlatOn f (cellLeft e v) (cellLeft e v + cellLen e v)

/-- The number of observations and of bins in a far cell, in terms of `ψ`. -/
def CellSize : Prop := ∀ f, Shape f → LogShape f → ∀ (e : End) (p : ℝ), Live f e →
  HasLim f e (p : EReal) →
    Tendsto (fun v => (∫ x in strip e v (v + step), f x) / e.psi f v) atTop (𝓝 step) ∧
    Tendsto (fun v => (∫ x in strip e v (v + step), rate f x) / e.psi f v ^ (2 / 3 : ℝ)) atTop
      (𝓝 step)

/-! ### From cells to the whole line -/

variable {n : ℕ}

/-- The number of bins with `k` observations, for `k = 0` of all occupied bins, whose last observation
is in `S`. -/
def lastCount (X : Fin n → ℝ) (B : Bins) (S : Set ℝ) (k : ℕ) : ℕ :=
  {b ∈ (B : Set (ℝ × ℝ)) | (k = 0 ∨ n * sampleMass X b.1 b.2 = k) ∧
    ∃ i, X i ∈ Ico b.1 b.2 ∧ X i ∈ S ∧ ∀ j, X j ∈ Ico b.1 b.2 → X j ≤ X i}.ncard

/-- The limit law, with 1 at `k = 0` for the number of all bins. -/
def mass₀ (k : ℕ) : ℝ := if k = 0 then 1 else borelMass k

/-- `Q` is bounded in mean by `c`, for all fits close enough to the least loss. -/
def BoundD (D : Set ℝ) (f : ℝ → ℝ) (n : ℕ) (Q : (Fin n → ℝ) → Bins → ℝ) (c : ℝ) : Prop :=
  ∃ U : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ U X) ∧ Integrable U (samples f n) ∧
    (∫ X, U X ∂samples f n) ≤ c ∧
    ∀ᵐ X ∂samples f n, ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → Q X B ≤ U X

/-- The number of bins that the limit law gives for the set `S`, all sizes together. -/
def weightOf (f : ℝ → ℝ) (n : ℕ) (S : Set ℝ) : ℝ := (n : ℝ) ^ (2 / 3 : ℝ) * ∫ x in S, rate f x

/-- **Lemma 3 (tail).** What exceeds a multiple of `ν^(2/3)` is small in mean. -/
def TailGoal : Prop := ∀ ϱ : ℝ, 0 < ϱ → ∃ C ν₀ : ℝ, 0 ≤ C ∧ ∀ f D, Density f → IsDomain f D →
  ∀ u w q : ℝ, Win f u w q → FlatOn f u (u + w) → ∀ n : ℕ, ν₀ ≤ n * q →
    BoundD D f n (fun X B => meets X B (Ico u (u + w)) - C * (n * q) ^ (2 / 3 : ℝ))
      (ϱ * (n * q) ^ (2 / 3 : ℝ))

/-- **Lemma 5 (a row of cells)**, with Lemma 4 for `J = 1`. -/
def RowGoal : Prop := ∀ f D, Shape f → LogShape f → IsDomain f D → ∀ (e : End) (p : ℝ),
  Live f e → HasLim f e (p : EReal) → ∀ η : ℝ, 0 < η → ∀ k : ℕ, ∃ Λ v₀ : ℝ, ∀ (n J : ℕ) (v : ℝ),
    v₀ ≤ v → (∀ j < J, Λ ≤ n * e.psi f (v + j * step)) →
      BoundD D f n (fun X B => |(lastCount X B (strip e v (v + J * step)) k : ℝ) -
          countC * mass₀ k * weightOf f n (strip e v (v + J * step))|)
        (η * weightOf f n (strip e v (v + J * step)))

/-- **Lemmas 1 and 6 (which range matters).** The rows of cells with at least `Λ` observations per
unit of `u`, on the ends with limit 3/2, have more than `n^(2/3)` bins, and few bins meet the
complement. -/
def RangeGoal : Prop := ∀ f D, Shape f → LogShape f → IsDomain f D → index f = 3 / 2 →
  ¬Integrable (rate f) → ∃ G : Finset End, (∀ e ∈ G, Live f e ∧ HasLim f e ((3 / 2 : ℝ) : EReal)) ∧
    ∀ Λ : ℝ, 1 ≤ Λ → ∀ᶠ a in atTop,
      (∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → Disjoint (e.arm a) (e'.arm a)) ∧
      ∀ a' > a, ∃ (J : ℕ → End → ℕ) (R : ℕ → ℝ),
        (∀ n, ∀ e ∈ G, ∀ j < J n e, Λ ≤ n * e.psi f (a' + j * step)) ∧
        Tendsto (fun n : ℕ => ∑ e ∈ G, ∫ x in strip e a' (a' + J n e * step), rate f x) atTop atTop ∧
        R =o[atTop] (fun n => ∑ e ∈ G, weightOf f n (strip e a' (a' + J n e * step))) ∧
        ∀ n, MeetD D f n (⋃ e ∈ G, strip e a' (a' + J n e * step))ᶜ (R n)

/-- **Theorem F2.** The Borel law at index 3/2 with an infinite integral. -/
def CriticalLaw : Prop := ∀ f D, Shape f → LogShape f → IsDomain f D → index f = 3 / 2 →
  ¬Integrable (rate f) → ∀ ε : ℝ, 0 < ε →
    Likely f D fun _ c => ∑' k, |share c (k + 1) - borelMass (k + 1)| ≤ ε

/-! ### Continuity at 3/2 -/

/-- **Lemma 7.** The profile where there are many observations. -/
def ProfileHigh : Prop := ∀ ρ, IsProfile ρ → ∀ k,
  Tendsto (fun lam : ℝ => lam ^ (1 / 3 : ℝ) * ρ k lam) atTop (𝓝 (countC * mass₀ k))

/-- **Lemma 8.** The laws tend to the Borel law. -/
def LawsHigh : Prop := ∀ ρ, IsProfile ρ → ∀ k, 1 ≤ k →
  Tendsto (fun p => lawOf ρ p k) (𝓝[<] (3 / 2)) (𝓝 (borelMass k))

end TameBins.Profile.Tails
