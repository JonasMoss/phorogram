module
public import RegularSecond.LineValues.Main
public import RegularSecond.LineFormula.Menus

/-! # Separating integer and continuous widths

The finite stage conditions below refer to the leading risk. A peak
has very few competitive inverse widths, a broad minimum has exponent
3/4. Both are local to the usual ten percent window about N. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split
open LineFormula LineValues
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {h a w b δ : ℝ} {j : ℤ} {n : ℕ}

abbrev Family := Set (ℝ × ℝ)
abbrev Curve := ℝ → ℝ → ℝ

def Core (N : ℕ) (G : ℝ × ℝ) := Win N G.1

def Peak (A : Family) (R : Curve) (d : ℝ) (N : ℕ) : Prop :=
  ∃ G ∈ A, Core N G ∧ ∃ S : Finset ℕ, log S.card ≤ d * log N ∧
    ∀ F ∈ A, Core N F → (∀ m ∈ S, ¬ ((m:ℝ) ≤ 1/F.1 ∧ 1/F.1 < m+1)) →
      R G.1 G.2 + LineValues.scale N/d ≤ R F.1 F.2

def Broad (A : Family) (R : Curve) (d : ℝ) (N : ℕ) : Prop :=
  ∃ l : ℝ, (∀ G ∈ A, Core N G → l - d * LineValues.scale N ≤ R G.1 G.2) ∧
    (∃ S : Finset ℕ, (N:ℝ)^(3/4-d) ≤ S.card ∧ ∀ m ∈ S,
      ∃ G ∈ A, Core N G ∧ (m:ℝ) ≤ 1/G.1 ∧ 1/G.1 < m+1 ∧ R G.1 G.2 ≤ l + d * LineValues.scale N) ∧
    ∃ S : Finset ℕ, (S.card:ℝ) ≤ (N:ℝ)^(3/4+d) ∧ ∀ G ∈ A, Core N G →
      (∀ m ∈ S, ¬ ((m:ℝ) ≤ 1/G.1 ∧ 1/G.1 < m+1)) → l + LineValues.scale N/d ≤ R G.1 G.2

def Gap (B : Family) (R : Curve) (d : ℝ) (N : ℕ) : Prop :=
  ∃ G ∈ B, Core N G ∧ ∀ F ∈ integerGrids, Core N F → R G.1 G.2 + LineValues.scale N/d ≤ R F.1 F.2

def Both (rev : Bool) (B : Family) (R : Curve) (d : ℝ) (N : ℕ) : Prop :=
  Gap B R d N ∧ Peak (if rev then integerGrids else B) R d N ∧
    Broad (if rev then B else integerGrids) R d N

def Result (rev : Bool) (B : Family) (f v : ℝ → ℝ) : Prop :=
  ∃ u : ℕ → ℕ, StrictMono u ∧
    Tendsto (fun i => lineValue (if rev then integerGrids else B) f v (u i)) atTop (𝓝 0) ∧
    Tendsto (fun i => lineValue (if rev then B else integerGrids) f v (u i)) atTop (𝓝 1) ∧
    Tendsto (fun i => menuCost integerGrids B f v (u i)) atTop atTop

end OracleCount.RegularSecond.Split
