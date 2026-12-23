module

public import PhiFinite.ClusterMain

/-! # Definitions for stage 5: short bins carry little of the kinks

See `oracle/notes/phi-law-finite.md`, section 10. Units as in `PhiFinite.Defs`. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- The sum of |κ| over the interior knots p of P with left neighbour i and right neighbour j for
which Q i p j holds. Every interior knot occurs once. -/
def kinkSum (δ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) (Q : ℕ → ℕ → ℕ → Prop) : ℝ :=
  open scoped Classical in
  ∑ x ∈ (P ×ˢ P ×ˢ P).filter fun x => Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2 ∧ Q x.1 x.2.1 x.2.2,
    |MeshExcess.slope g x.2.1 x.2.2 - MeshExcess.slope g x.1 x.2.1| / √δ

/-- The sum of |κ| over the knots with a bin shorter than ρ. -/
def shortKink (δ ρ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  kinkSum δ g P fun i p j => δ * ((p:ℝ) - i) < ρ ∨ δ * ((j:ℝ) - p) < ρ

/-- The total length of the bins shorter than ρ. -/
def shortLen (δ ρ : ℝ) (P : Finset ℕ) : ℝ :=
  open scoped Classical in
  ∑ x ∈ (P ×ˢ P).filter fun x => Next P x.1 x.2 ∧ δ * ((x.2:ℝ) - x.1) < ρ, δ * ((x.2:ℝ) - x.1)

/-- p and q are the first and the last knot of an isolated cluster at threshold ρ, of size at
most d. This is `FlatCluster` without the condition on the net kink. -/
def Isolated (δ ρ d : ℝ) (P : Finset ℕ) (p q : ℕ) : Prop :=
  p ≤ q ∧ δ * ((q:ℝ) - p) ≤ d ∧
  (∀ a b, Next P a b → p ≤ a → b ≤ q → δ * ((b:ℝ) - a) < ρ) ∧
  ∃ i j, Next P i p ∧ Next P q j ∧ ρ ≤ δ * ((p:ℝ) - i) ∧ ρ ≤ δ * ((j:ℝ) - q)

/-- The number of isolated clusters with at least two knots. -/
def pairCount (δ ρ d : ℝ) (P : Finset ℕ) : ℕ :=
  open scoped Classical in
  ((P ×ˢ P).filter fun x : ℕ × ℕ => x.1 < x.2 ∧ Isolated δ ρ d P x.1 x.2).card

/-- The steps at distance at most 1 from p are at most s. -/
def Calm (δ s : ℝ) (g : ℕ → ℝ) (p : ℕ) : Prop := ∀ k : ℕ, δ * |(k:ℝ) - p| ≤ 1 → √δ * |g k| ≤ s

/-- i and j are nearly equal local maxima: W(i) and W(j) differ by at most K(j-i), and at the
coarse points t at distance at most w from i the path is at most W(i) + K(j-i) + K|t-i|. -/
def Twin (δ K w : ℝ) (g : ℕ → ℝ) (i j : ℕ) : Prop :=
  i < j ∧ w ≤ δ * i ∧ √δ * |psum g j - psum g i| ≤ K * (δ * ((j:ℝ) - i)) ∧
  ∀ t : ℕ, Even t → δ * |(t:ℝ) - i| ≤ w →
    √δ * (psum g t - psum g i) ≤ K * (δ * ((j:ℝ) - i) + δ * |(t:ℝ) - i|)

/-- The same for W or for -W. -/
def Twins (δ K w : ℝ) (g : ℕ → ℝ) (i j : ℕ) : Prop :=
  Twin δ K w g i j ∨ Twin δ K w (fun l => -g l) i j

end OracleCount.PhiFinite
