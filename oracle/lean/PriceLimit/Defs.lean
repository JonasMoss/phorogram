module

public import PriceLaw.Slope
public import SharpCount.MeshCost

/-! # The limit of the price of a bin: definitions

The plan is `oracle/notes/price-law-lean.md`. W is the path `path d g` on a mesh of width d, and all
lengths are numbers of cells. A curve is any function u on the mesh points. `zer e j p q` is the
set of contacts of e = W - u with zero, seen on every j-th mesh point, together with p and q.
`mrg s d Z p q` is the least cost of thinning Z at price s per bin, and `locT` is the local time of
W - u at zero, on blocks of b cells. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

/-! ### Costs -/

/-- Cost per cell of a bin: squared noise, squared bias, and the price s of the bin. -/
def pcst (s d : ℝ) (W : ℕ → ℝ) (i j x : ℕ) : ℝ := cst d W i j x + s / ((j:ℝ) - i)

/-- Squared bias and price per cell of a bin. -/
def pen (s d : ℝ) (i j _x : ℕ) : ℝ := d * (wid d i j ^ 2 / 12) + s / ((j:ℝ) - i)

/-- Cubes of the gaps of Z between p and q, over 12. -/
def cub (d : ℝ) (Z : Finset ℕ) (p q : ℕ) : ℝ := tot (pen 0 d) Z p q

/-- Least cost of thinning Z between p and q: bias and price of a subset, minus the bias of Z. -/
def mrg (s d : ℝ) (Z : Finset ℕ) (p q : ℕ) : ℝ :=
  Z.powerset.inf' ⟨∅, Finset.empty_mem_powerset Z⟩
    (fun K => tot (pen s d) (insert p (insert q K)) p q) - cub d Z p q

/-- Contacts of e with zero between p and q, on the mesh points divisible by j, with p and q. -/
def zer (e : ℕ → ℝ) (j p q : ℕ) : Finset ℕ :=
  insert p (insert q ((Finset.Ico p q).filter fun x => j ∣ x ∧ e x * e (x+j) ≤ 0))

/-- The remainder in Lemmas A2 and A3, for a partition of cost F. -/
def rem (ζ θ d : ℝ) (W : ℕ → ℝ) (m : ℕ) (F : ℝ) : ℝ :=
  50 * ζ * (F + m*d) + 16/ζ^2 * ((m*d/ζ + 1) * θ +
    (∑ x ∈ Finset.range m, (W (x+1) - W x)^4) / θ + d * F)

/-! ### Curves and local times -/

/-- Energy of u on the cells p, …, q-1. -/
def ene (d : ℝ) (u : ℕ → ℝ) (p q : ℕ) : ℝ := ∑ x ∈ Finset.Ico p q, (u (x+1) - u x)^2 / d

/-- Energy at most Λ per unit length on m cells. -/
def Curve (d Λ : ℝ) (m : ℕ) (u : ℕ → ℝ) : Prop := ene d u 0 m ≤ Λ * (m*d)

/-- The function h(x) = E (|g| - |x|)₊, which is E|x+g| - |x|. -/
def hat (x : ℝ) : ℝ := ∫ z, max (|z| - |x|) 0 ∂gaussianReal 0 1

/-- Local time of e at zero, computed from the starts of the blocks of b cells. -/
def locT (d : ℝ) (b m : ℕ) (e : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m/b), √(b*d) * hat (e (i*b) / √(b*d))

/-! ### Statements that hold for most paths -/

/-- Q m g holds outside a measurable set of small probability, for all large multiples m of some
number. The bad set is chosen before anything that Q quantifies over. -/
def Sure (Q : ℕ → (ℕ → ℝ) → Prop) : Prop := ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 0 < D ∧
  ∀ᶠ m in atTop, D ∣ m → ∃ B : Set (ℕ → ℝ), MeasurableSet B ∧ gaussLaw.real B ≤ ε ∧
    ∀ g, g ∉ B → Q m g

/-! ### The four inputs of the limit -/

/-- Lemma A2: the optimum at price s is below the cost of any partition π plus the cost of thinning
the contacts of W with its interpolation. -/
def LemA2 : Prop := ∀ (s d ζ θ : ℝ) (W : ℕ → ℝ) (m : ℕ) (π : Finset ℕ), 0 ≤ s → s ≤ 1 → 0 < d →
  0 < ζ → ζ ≤ 1 → 0 < θ → θ ≤ 1 → 1 ≤ m*d → 0 ∈ π → m ∈ π →
  best (pcst s d W) 0 m ≤ tot (cst d W) π 0 m +
    mrg s d (zer (fun x => W x - Itp d W π x) 1 0 m) 0 m +
    rem ζ θ d W m (tot (cst d W) π 0 m)

/-- Lemma A3: the free optimum is below the priced cost of any partition π minus the cost of
thinning the contacts of W with its interpolation. -/
def LemA3 : Prop := ∀ (s d ζ θ : ℝ) (W : ℕ → ℝ) (m : ℕ) (π : Finset ℕ), 0 ≤ s → 0 < d →
  0 < ζ → ζ ≤ 1 → 0 < θ → θ ≤ 1 → 1 ≤ m*d → 0 ∈ π → m ∈ π →
  best (cst d W) 0 m ≤ tot (pcst s d W) π 0 m -
    mrg s d (zer (fun x => W x - Itp d W π x) 1 0 m) 0 m +
    rem ζ θ d W m (tot (cst d W) π 0 m)

/-- Lemma C: local times on two scales are close, for all curves at once. The constants τ₁, A₀ and
C depend on Λ only. -/
def LemC (Λ : ℝ) : Prop := ∃ τ₁ A₀ C : ℝ, 0 < τ₁ ∧ 0 < A₀ ∧ 0 < C ∧
  (∀ (d : ℝ) (b : ℕ), 0 < d → 0 < b → b*d ≤ τ₁ → Sure fun m g => ∀ u, Curve d Λ m u →
    ∀ i : ℕ, 4^i*b*d < 1 → locT d (4^i*b) m (fun x => path d g x - u x) ≤ A₀ * (m*d) ∧
      ∀ i' ≤ i, |locT d (4^i'*b) m (fun x => path d g x - u x) -
        locT d (4^i*b) m (fun x => path d g x - u x)| ≤ C * (4^i*b*d)^(1/20:ℝ) * (m*d)) ∧
  ∀ q : ℕ, 2 ≤ q → ∃ τ₂ C' : ℝ, 0 < τ₂ ∧ 0 < C' ∧ ∀ (d : ℝ) (b : ℕ), 0 < d → 0 < b →
    q*b*d ≤ τ₂ → Sure fun m g => ∀ u, Curve d Λ m u →
      |locT d b m (fun x => path d g x - u x) - locT d (q*b) m (fun x => path d g x - u x)| ≤
        C' * (q*b*d)^(1/20:ℝ) * (m*d)

/-- Lemma F: for all curves at once the cost of thinning the contacts is `a N p` times the local
time. The price is σ³, the coarse mesh is σ/p, the fine mesh is σ/(pj), and a block has length
RNσ. The numbers N, R, p₀ and σ₀ are chosen before p, σ and j. -/
def LemF (a : ℕ → ℕ → ℝ) (Λ : ℝ) : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ (N R p₀ : ℕ) (σ₀ : ℝ), 0 < N ∧ 0 < R ∧ 0 < p₀ ∧ 0 < σ₀ ∧
    ∀ (p j : ℕ) (σ d : ℝ), 0 < p → p₀ ∣ p → 0 < j → 0 < σ → σ ≤ σ₀ → p*j*d = σ →
      Sure fun m g => ∀ u, Curve d Λ m u →
        |mrg (σ^3) d (zer (fun x => path d g x - u x) 1 0 m) 0 m / σ^(5/2:ℝ) -
          a N p * locT d (R*N*p*j) m (fun x => path d g x - u x)| ≤ ε * (m*d)

/-- The conclusion of section 5 for prices whose ratio is n³ with n = q 4^k. -/
def LemG : Prop := ∀ (ε : ℝ) (Q : ℕ), 0 < ε → 2 ≤ Q → ∃ σ₀ : ℝ, 0 < σ₀ ∧
  ∀ (σ : ℝ) (q k : ℕ), 0 < σ → Q ≤ q → q ≤ 4*Q → (q*4^k:ℕ)*σ ≤ σ₀ →
    Budget.priceP (((q*4^k:ℕ)*σ)^3) - sharpC ≤
      (1 + ((q*4^k:ℕ):ℝ)^(5/2:ℝ)) * (Budget.priceP (σ^3) - sharpC) +
        ε * ((q*4^k:ℕ)*σ)^(5/2:ℝ)

end OracleCount.PriceLimit
