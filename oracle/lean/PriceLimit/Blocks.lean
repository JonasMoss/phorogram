module

public import PriceLimit.Defs
public import Mathlib.Logic.Function.DependsOn

/-! # Definitions for Lemmas B, D, E and F

The plan is `oracle/notes/price-law-lean.md`. A block J has R blocks J' of length Nσ. The coarse
mesh is σ/p and the fine mesh is σ/(pj), so J' has N p j cells. Statements that later lemmas use as
hypotheses are given as propositions: `LemB`, `LemD`, `LemE`, `LemV`. Every bad event is a
measurable set that is chosen before the curves. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

/-! ### One scale -/

/-- The increments from the cell n on. -/
def shft (n : ℕ) (g : ℕ → ℝ) : ℕ → ℝ := fun l => g (n+l)

/-- L = log(e/τ). -/
def lgt (τ : ℝ) : ℝ := 1 - Real.log τ

/-- Lemma B, conditions on a functional X of the path in a block of b cells and of the height z at
its start. The scale is τ = bd, and a = 4 log(e/τ). -/
structure Local (d : ℝ) (b : ℕ) (B : ℝ) (X : (ℕ → ℝ) → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry X)
  dep : ∀ z, DependsOn (fun g => X g z) (Iio b)
  nonneg : ∀ g z, 0 ≤ X g z
  le : ∀ g z, X g z ≤ B * √(b*d)
  mean : ∀ z, ∫ g, X g z ∂gaussLaw ≤ B * √(b*d) * Real.exp (-(|z| / √(b*d)))
  far : ∀ g z, 2*(4*lgt (b*d))*√(b*d) < |z| →
    (∀ k ≤ b, |path d g k| ≤ 4*lgt (b*d)*√(b*d)) →
      X g z ≤ B * √(b*d) * Real.exp (-(4*lgt (b*d)))

/-- The bound of Lemma B. -/
def rate (Λ A₀ B τ δ : ℝ) : ℝ :=
  800*Λ*A₀*B*lgt τ^2*τ^(1/12:ℝ)*δ^(-(1/3):ℝ) + 2*B*τ^(3/2:ℝ)

/-- Lemma B: one scale τ = bd, for all curves at once. The tree has the lengths 4^i b for i ≤ I,
and there are M top intervals. For a path W and a curve u, `G W u` is the set of blocks in good
leaves and `v W u k` is the level on block k. They do not depend on X. -/
def LemB (Λ : ℝ) : Prop := ∀ (d δ : ℝ) (b I M : ℕ), 0 < d → 0 < b → 0 < M →
  1/4 ≤ 4^I*b*d → 4^I*b*d < 1 → b*d ≤ δ → δ ≤ 1/2 →
  5*Λ*lgt (b*d)^3*(b*d)^(1/6:ℝ)*δ^(-(2/3):ℝ) ≤ 1 →
  ∃ (G : (ℕ → ℝ) → (ℕ → ℝ) → Finset ℕ) (v : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ),
    (∀ W u, Curve d Λ (M*4^I*b) u → G W u ⊆ Finset.range (M*4^I) ∧
      ((Finset.range (M*4^I) \ G W u).card : ℝ) ≤ Λ*((M*4^I*b:ℕ)*d)/δ^2 ∧
      ∀ k ∈ G W u, ∀ x, k*b ≤ x → x ≤ (k+1)*b → |u x - v W u k| ≤ 2*δ*√(b*d)) ∧
    ∀ (A₀ B : ℝ) (X : (ℕ → ℝ) → ℝ → ℝ), 1 ≤ A₀ → 1 ≤ B → Local d b B X →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
        gaussLaw.real E ≤ 2*Real.exp (-((M*4^I*b:ℕ)*d)) +
          2*Real.exp (-((M*4^I*b:ℕ)*d*(b*d)^2/(2*lgt (b*d)))) ∧
        ∀ g, g ∉ E → (∀ u, Curve d Λ (M*4^I*b) u → ∀ i ≤ I,
            locT d (4^i*b) (M*4^I*b) (fun x => path d g x - u x) ≤ A₀*((M*4^I*b:ℕ)*d)) →
          ∀ u, Curve d Λ (M*4^I*b) u →
            |∑ k ∈ G (path d g) u, (X (shft (k*b) g) (path d g (k*b) - v (path d g) u k) -
              ∫ g', X g' (path d g (k*b) - v (path d g) u k) ∂gaussLaw)| ≤
                rate Λ A₀ B (b*d) δ * ((M*4^I*b:ℕ)*d)

/-! ### Thinning in one block -/

/-- Cost of thinning the contacts of e, seen on every j-th point, in the cells from p to q, without
the price of one bin. -/
def blk (s d : ℝ) (e : ℕ → ℝ) (j p q : ℕ) : ℝ := mrg s d (zer e j p q) p q - s

/-- Mean cost of thinning in a block of length N, for the price 1 and the mesh 1/p. -/
def mN (N p : ℕ) (x : ℝ) : ℝ :=
  (√N)⁻¹ * ∫ g, blk 1 (1/p) (fun k => √N*x + path (1/p) g k) 1 0 (N*p) ∂gaussLaw

/-- The constant in Lemma F. For N = 0 or p = 0 it is 0. -/
def aN (N p : ℕ) : ℝ := ∫ x, mN N p x

/-- Cost of thinning the coarse contacts with a constant level, summed over the R blocks J'. The
price is σ³ and n = N p j is the number of cells in J'. -/
def XM (σ d : ℝ) (R n j : ℕ) (g : ℕ → ℝ) (z : ℝ) : ℝ :=
  (∑ i ∈ Finset.range R, blk (σ^3) d (fun x => z + path d g x) j (i*n) ((i+1)*n)) / σ^(5/2:ℝ)

/-- The cell x is near zero: the values of e at its ends are not both above r and not both below
-r. -/
def Near (r : ℝ) (e : ℕ → ℝ) (x : ℕ) : Prop :=
  ¬ (r < e x ∧ r < e (x+1)) ∧ ¬ (e x < -r ∧ e (x+1) < -r)

open Classical in
/-- Number of blocks J' with a near cell, times the root of the length of J'. -/
def XV (d r : ℝ) (R n : ℕ) (g : ℕ → ℝ) (z : ℝ) : ℝ :=
  √(n*d) * ((Finset.range R).filter fun i =>
    ∃ x ∈ Finset.Ico (i*n) ((i+1)*n), Near r (fun x => z + path d g x) x).card

/-- Every point of Y is within r of a point of Y', and conversely. -/
def Close (d r : ℝ) (Y Y' : Finset ℕ) : Prop :=
  (∀ y ∈ Y, ∃ y' ∈ Y', |(y:ℝ) - y'| * d ≤ r) ∧ ∀ y' ∈ Y', ∃ y ∈ Y, |(y:ℝ) - y'| * d ≤ r

/-- Lemma D: bounds for the constants, and the mean of the cost at a constant level. -/
def LemD : Prop := (∀ N p, 0 ≤ aN N p ∧ aN N p ≤ 31) ∧
  ∀ (N R p j : ℕ) (σ d z : ℝ), 0 < N → 0 < R → 0 < p → 0 < j → 0 < σ → p*j*d = σ →
    |∫ g, XM σ d R (N*p*j) j g z ∂gaussLaw - aN N p * (√(R*N*σ) * hat (z/√(R*N*σ)))| ≤
      123*√((1 + Real.log R)/√R)*√(R*N*σ)*Real.exp (-(|z|/√(R*N*σ)))

/-- Lemma E: constant levels in place of curves. The set E is the event E'_J, for the path g and
the height z at the start of J. The numbers δ₀ and p₀ stand before p, j and σ. -/
def LemE : Prop := ∀ (N R : ℕ) (η ps : ℝ), 0 < N → 0 < R → 0 < η → η ≤ 1 → 0 < ps →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1/2 ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ p₀ : ℕ, 0 < p₀ ∧
    ∀ (p j : ℕ) (σ d : ℝ), 0 < p → p₀ ∣ p → 0 < j → 0 < σ → p*j*d = σ →
      ∃ E : Set ((ℕ → ℝ) × ℝ), MeasurableSet E ∧
        (∀ z, DependsOn (fun g => (g, z) ∈ E) (Iio (R*(N*p*j)))) ∧
        (∀ z, gaussLaw.real {g | (g, z) ∈ E} ≤
          15*√ps*Real.exp (-(|z|/√(R*N*σ)))) ∧
        (∀ g z, (g, z) ∈ E →
          ∃ x < R*(N*p*j), Near (2*δ*√(R*N*σ)) (fun x => z + path d g x) x) ∧
        ∀ (g u : ℕ → ℝ) (z : ℝ), (g, z) ∉ E → (∀ x ≤ R*(N*p*j), |u x| ≤ 2*δ*√(R*N*σ)) →
          ∀ i < R, Close d (η*σ)
            (zer (fun x => z + path d g x - u x) 1 (i*(N*p*j)) ((i+1)*(N*p*j)))
            (zer (fun x => z + path d g x) j (i*(N*p*j)) ((i+1)*(N*p*j)))

/-- The mean number of visited blocks, (4.1). The constant does not depend on N or R. -/
def LemV : Prop := ∀ (N R p j : ℕ) (σ d δ z : ℝ), 0 < N → 0 < R → 0 < p → 0 < j → 0 < σ →
  p*j*d = σ → 0 < δ → δ ≤ 1/(2*√R) →
    ∫ g, XV d (2*δ*√(R*N*σ)) R (N*p*j) g z ∂gaussLaw ≤
      28*√(R*N*σ)*Real.exp (-(|z|/√(R*N*σ)))

end OracleCount.PriceLimit
