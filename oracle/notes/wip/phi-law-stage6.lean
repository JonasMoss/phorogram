import PhiFinite.Corollary
import SharpCount

/-! # Statements for stage 6 of `oracle/notes/phi-law-finite.md`: Proposition 5, section 8

Scratch file. All proofs are `sorry`. The final theorem is `kinks_agree : KinksAgree`.

Two notations meet here. `SharpCount.Mesh` has a path W = `path δ g`, partitions π, the cost
`tot (cst δ W) π p q`, the least cost `best (cst δ W) p q` and the slope `Slp δ W π x` at a cell x.
Its slope is `slope g i j / √δ`, so the units of `kinkSum` and `Slp` are the same.

The chains of the two meshes δ = pd and δ' = p'd are partitions of the common mesh d, by k ↦ pk.
Their paths are `groupSum p g` and `groupSum p' g` for one path g on the mesh d.

Part A: chains and slopes on cells, on every path. Part B: pins, on every path. Part C: the means,
Step 2. Part D: the excess, Step 3, and the conclusion. The last theorem uses A, C, D and
`short_kinks_rare`. B is only a proposal for the proof of C. There one block at a time is enough,
with `pin_local` in place of `pin_all`, `excess_sum` and `good_cells`. But `pin_replace` is needed
in stage 9 as it stands.

Two simplifications against the note. (1) Long bins are counted by their cost (`long_blocks`), with
blocks of length about λ² for bins of length λ. So Lemma 2a and "nearly optimal" are not needed.
(2) In `chain_mean` the new chain is a chain on a fixed coarse mesh. So the price of the penalty in
Lemma 1 is not needed. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (path cst tot best lo hi wid Slp cellSlope second Flat FlatAt)

/-! ## Definitions. The first three are those of the file for stage 10 -/

def chain (δ e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) : Finset ℕ :=
  pts (finCost δ e (wall δ e S M g) g) M

def beta (δ e : ℝ) (S : Set ℕ) (M : ℕ) : ℝ :=
  (∫ g, kinkSum δ g (chain δ e S M g) (fun _ _ _ => True) ∂gaussLaw) / (δ * M)

def KinksAgree : Prop :=
  ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (δ δ' : ℝ) (a a' : ℕ), 0 < δ → δ ≤ δ₀ → 0 < δ' → δ' ≤ δ₀ → 0 < a → 0 < a' →
      δ * a = δ' * a' → ∃ L : ℝ, ∀ (M M' : ℕ) (S S' : Set ℕ), Even M → Even M' →
        δ * M = δ' * M' → L ≤ δ * M → (∀ k ∈ S, Odd k) → (∀ k ∈ S', Odd k) →
          |beta δ e S M - beta δ' e S' M'| ≤ ε

/-- The chain P of the mesh pd as a partition of the mesh d. -/
def spread (p : ℕ) (P : Finset ℕ) : Finset ℕ := P.image (p * ·)

/-- A partition of the cells 0, …, m-1. -/
def Part (π : Finset ℕ) (m : ℕ) : Prop := 0 ∈ π ∧ m ∈ π ∧ ∀ k ∈ π, k ≤ m

/-- T(π): the variation of the mean slopes on the J intervals of H cells. -/
def cellVar (δ : ℝ) (W : ℕ → ℝ) (π : Finset ℕ) (H J : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (J-1),
    |cellSlope δ W π ((k+1)*H) H - cellSlope δ W π (k*H) H| / (H * δ)

/-- The sum over J intervals of the differences of the mean slopes of two partitions. -/
def cellDiff (δ : ℝ) (W : ℕ → ℝ) (π π' : Finset ℕ) (H J : ℕ) : ℝ :=
  ∑ k ∈ Finset.range J, |cellSlope δ W π (k*H) H - cellSlope δ W π' (k*H) H| / (H * δ)

/-- The points in C can be used as pins for π: they are even, the path is flat around them up to the
distance Λ, the bins of π near them are not long, and their neighbourhoods are disjoint. G is the
guard, Gδ ≤ γ. -/
def Pinned (δ γ : ℝ) (G Λ : ℕ) (W : ℕ → ℝ) (π : Finset ℕ) (m : ℕ) (C : Finset ℕ) : Prop :=
  ∀ c ∈ C, Even c ∧ Λ ≤ c ∧ c + Λ ≤ m ∧ (∀ x, c ≤ x + Λ → x ≤ c + Λ → Flat δ W γ c x) ∧
    c ≤ lo π (c-G) + Λ ∧ hi π (c+G-1) ≤ c + Λ ∧ ∀ c' ∈ C, c < c' → c + 2*Λ ≤ c'

/-! ## Part A. Chains, grouping, slopes on cells. Every path -/

theorem chain_part (δ e : ℝ) (S : Set ℕ) {M : ℕ} (hM : 0 < M) (g : ℕ → ℝ) :
    Part (chain δ e S M g) M := by
  sorry

theorem spread_part {p : ℕ} (hp : 0 < p) {P : Finset ℕ} {M : ℕ} (h : Part P M) :
    Part (spread p P) (p*M) := by
  sorry

/-- The kinks do not change if the chain is seen on the finer mesh. -/
theorem spread_kink {d : ℝ} (hd : 0 < d) {p : ℕ} (hp : 0 < p) (g : ℕ → ℝ) (P : Finset ℕ) :
    kinkSum d g (spread p P) (fun _ _ _ => True) =
      kinkSum (p*d) (groupSum p g) P (fun _ _ _ => True) := by
  sorry

theorem spread_short {d : ℝ} (hd : 0 < d) {p : ℕ} (hp : 0 < p) (ρ : ℝ) (g : ℕ → ℝ)
    (P : Finset ℕ) : shortKink d ρ g (spread p P) = shortKink (p*d) ρ (groupSum p g) P := by
  sorry

/-- The cost of the optimal chain, without penalty, tax and site costs. -/
theorem spread_cost {d e : ℝ} (hd : 0 < d) (he : 0 < e) {p : ℕ} (hp : 0 < p) (S : Set ℕ) {M : ℕ}
    (hM : 0 < M) (g : ℕ → ℝ) :
    tot (cst d (path d g)) (spread p (chain (p*d) e S M (groupSum p g))) 0 (p*M) ≤
      opt (finCost (p*d) e (wall (p*d) e S M (groupSum p g)) (groupSum p g)) M := by
  sorry

/-- β as a mean over the paths on the finer mesh. -/
theorem beta_group {d : ℝ} (hd : 0 < d) {p : ℕ} (hp : 0 < p) (e : ℝ) (S : Set ℕ) (M : ℕ) :
    beta (p*d) e S M =
      (∫ g, kinkSum d g (spread p (chain (p*d) e S M (groupSum p g))) (fun _ _ _ => True)
        ∂gaussLaw) / (d * (p*M : ℕ)) := by
  sorry

/-- By Lemma 1 |κ| ≤ 3λ/2, and the sum of the λ is at most 2ℓ. -/
theorem chain_kink_le {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) {S : Set ℕ}
    (hS : ∀ k ∈ S, Odd k) (M : ℕ) (g : ℕ → ℝ) :
    kinkSum δ g (chain δ e S M g) (fun _ _ _ => True) ≤ 3 * (δ * M) := by
  sorry

/-- So `beta` is a mean of an integrable function, and 0 ≤ β ≤ 3. -/
theorem beta_bound {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) {S : Set ℕ}
    (hS : ∀ k ∈ S, Odd k) (M : ℕ) : 0 ≤ beta δ e S M ∧ beta δ e S M ≤ 3 := by
  sorry

theorem chain_kink_measurable (δ e : ℝ) (S : Set ℕ) (M : ℕ) :
    Measurable fun g => kinkSum δ g (chain δ e S M g) (fun _ _ _ => True) := by
  sorry

/-- **Step 1, first half.** Averages have less variation. -/
theorem cells_le_kink {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) {π : Finset ℕ} {m H J : ℕ} (hH : 0 < H)
    (h : Part π m) (hJ : J*H ≤ m) :
    cellVar δ (path δ g) π H J ≤ kinkSum δ g π (fun _ _ _ => True) := by
  sorry

/-- **Step 1, second half.** A knot with two bins of at least 3H cells is seen by the cells. -/
theorem kink_le_cells {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) {π : Finset ℕ} {m H J : ℕ} (hH : 0 < H)
    (h : Part π m) (hJ : m < J*H + H) :
    kinkSum δ g π (fun _ _ _ => True) ≤
      cellVar δ (path δ g) π H J + shortKink δ (3 * (H * δ)) g π := by
  sorry

theorem cellVar_near (δ : ℝ) (hδ : 0 < δ) (W : ℕ → ℝ) (π π' : Finset ℕ) (H J : ℕ) :
    |cellVar δ W π H J - cellVar δ W π' H J| ≤ 2 * cellDiff δ W π π' H J := by
  sorry

/-! ## Part B. Pins. Every path -/

section
variable {δ γ : ℝ} {W : ℕ → ℝ} {π : Finset ℕ} {G Λ m : ℕ}

/-- **Lemma P.** The knots of π strictly between lo π (c-G) and hi π (c+G-1) are replaced by c and
at most two even points. The proof is that of `pin_cut` with η = 0. -/
theorem pin_replace {s c : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (hγ : 0 < γ) (hγ1 : γ ≤ 1/64)
    (hG : γ/2 ≤ G*δ) (hG1 : G*δ ≤ γ) (hs : s ∈ π) (hm : m ∈ π) (h1 : s + G ≤ c) (h2 : c + G ≤ m)
    (hc : Even c)
    (hf : ∀ x, lo π (c-G) ≤ x → x ≤ hi π (c+G-1) → Flat δ W γ c x) :
    ∃ π' : Finset ℕ, c ∈ π' ∧ (∀ k ∈ π', k ∈ π ∨ Even k) ∧
      (∀ k, k ≤ lo π (c-G) ∨ hi π (c+G-1) ≤ k → (k ∈ π' ↔ k ∈ π)) ∧
      (∀ i j, Next π' i j → Next π i j ∨ γ/2 ≤ δ * ((j:ℝ) - i)) ∧
      tot (cst δ W) π' s m ≤ tot (cst δ W) π s m + 6*γ := by
  sorry

/-- All pins at once, by induction over C. -/
theorem pin_all (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (hγ : 0 < γ) (hγ1 : γ ≤ 1/64) (hG : γ/2 ≤ G*δ)
    (hG1 : G*δ ≤ γ) (hGΛ : G ≤ Λ) (hπ : Part π m) {C : Finset ℕ} (hC : Pinned δ γ G Λ W π m C) :
    ∃ π' : Finset ℕ, Part π' m ∧ C ⊆ π' ∧ (∀ k ∈ π', k ∈ π ∨ Even k) ∧
      (∀ k, (∀ c ∈ C, k ≤ lo π (c-G) ∨ hi π (c+G-1) ≤ k) → (k ∈ π' ↔ k ∈ π)) ∧
      (∀ i j, Next π' i j → Next π i j ∨ γ/2 ≤ δ * ((j:ℝ) - i)) ∧
      tot (cst δ W) π' 0 m ≤ tot (cst δ W) π 0 m + 6*γ*C.card := by
  sorry

/-- The excesses between pairs of knots add up to at most the whole excess. -/
theorem excess_sum {F : ℕ → ℕ → ℕ → ℝ} (hπ : Part π m) (I : Finset ℕ) (P Q : ℕ → ℕ)
    (h1 : ∀ i ∈ I, P i ∈ π ∧ Q i ∈ π ∧ P i ≤ Q i) (h2 : ∀ i ∈ I, ∀ j ∈ I, i < j → Q i ≤ P j) :
    ∑ i ∈ I, (tot F π (P i) (Q i) - best F (P i) (Q i)) ≤ tot F π 0 m - best F 0 m := by
  sorry

/-- **The slopes on the good cells.** P i and Q i are the pins of the block i, Y i is a set of
first points of cells between them, at most n of them. -/
theorem good_cells (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (hγ : 0 < γ) (hγ1 : γ ≤ 1/64) (hG : γ/2 ≤ G*δ)
    (hG1 : G*δ ≤ γ) (hGΛ : G ≤ Λ) {π' : Finset ℕ} (hπ : Part π m) (hπ' : Part π' m)
    (I : Finset ℕ) (P Q : ℕ → ℕ) (hPQ : ∀ i ∈ I, P i + 2*Λ ≤ Q i)
    (hQP : ∀ i ∈ I, ∀ j ∈ I, i < j → Q i + 2*Λ ≤ P j)
    (hC : Pinned δ γ G Λ W π m (I.image P ∪ I.image Q))
    (hC' : Pinned δ γ G Λ W π' m (I.image P ∪ I.image Q)) {H n : ℕ} (Y : ℕ → Finset ℕ)
    (hY : ∀ i ∈ I, ∀ y ∈ Y i, P i + Λ ≤ y ∧ y + H + Λ ≤ Q i) (hn : ∀ i ∈ I, (Y i).card ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    2*t * ∑ i ∈ I, ∑ y ∈ Y i, |cellSlope δ W π y H - cellSlope δ W π' y H| ≤
      ∑ i ∈ I, ∑ y ∈ Y i, second δ W t y H (P i) (Q i) +
        n * (tot (cst δ W) π 0 m + tot (cst δ W) π' 0 m - 2 * best (cst δ W) 0 m +
          24*γ*I.card) := by
  sorry

/-- The number of the blocks of B cells that meet a bin of length at least r. A bin of length L
costs at least L³/12 and meets at most L/(Bδ) + 2 blocks. -/
theorem long_blocks (hδ : 0 < δ) (hπ : Part π m) {B n : ℕ} (hB : 0 < B) (hn : n*B ≤ m) {r : ℝ}
    (hr : 0 < r) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < n ∧ ∃ x, i*B ≤ x ∧ x < (i+1)*B ∧ r ≤ wid δ (lo π x) (hi π x)) :
    (I.card : ℝ) ≤ 12 * (1 / (r^2 * (B*δ)) + 2 / r^3) * tot (cst δ W) π 0 m := by
  sorry

/-- The other cells, by Cauchy and Schwarz. -/
theorem rest_cells (hδ : 0 < δ) (W : ℕ → ℝ) (π : Finset ℕ) {X : Finset ℕ} (hX : ∀ x ∈ X, x < m) :
    ∑ x ∈ X, δ * |Slp δ W π x| ≤ √(δ * X.card) * √(tot (cst δ W) π 0 m) := by
  sorry

end

/-! ## Part C. Step 2, the means -/

/-- **Step 2.** Two partitions with a small mean excess have nearly the same mean slopes. They are
any functions of the path. A bounds the mean cost and x the mean excess, per unit length. -/
theorem slopes_agree : ∀ ϑ r₁ A : ℝ, 0 < ϑ → 0 < r₁ → r₁ ≤ 1 → 0 < A →
    ∃ x δ₀ L : ℝ, 0 < x ∧ 0 < δ₀ ∧
    ∀ (δ : ℝ) (m H : ℕ) (π π' : (ℕ → ℝ) → Finset ℕ), 0 < δ → δ ≤ δ₀ → r₁/2 ≤ H*δ → H*δ ≤ r₁ →
      L ≤ δ*m → (∀ g, Part (π g) m) → (∀ g, Part (π' g) m) →
      (∀ P, MeasurableSet {g | π g = P}) → (∀ P, MeasurableSet {g | π' g = P}) →
      Integrable (fun g => tot (cst δ (path δ g)) (π g) 0 m) gaussLaw →
      Integrable (fun g => tot (cst δ (path δ g)) (π' g) 0 m) gaussLaw →
      ∫ g, tot (cst δ (path δ g)) (π g) 0 m ∂gaussLaw ≤ A * (δ*m) →
      ∫ g, tot (cst δ (path δ g)) (π' g) 0 m ∂gaussLaw ≤ A * (δ*m) →
      ∫ g, tot (cst δ (path δ g)) (π g) 0 m ∂gaussLaw -
          ∫ g, best (cst δ (path δ g)) 0 m ∂gaussLaw ≤ x * (δ*m) →
      ∫ g, tot (cst δ (path δ g)) (π' g) 0 m ∂gaussLaw -
          ∫ g, best (cst δ (path δ g)) 0 m ∂gaussLaw ≤ x * (δ*m) →
        Integrable (fun g => cellDiff δ (path δ g) (π g) (π' g) H (m/H)) gaussLaw ∧
          ∫ g, cellDiff δ (path δ g) (π g) (π' g) H (m/H) ∂gaussLaw ≤ ϑ * (δ*m) := by
  sorry

/-! ## Part D. Step 3 and the conclusion -/

theorem best_integrable {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    Integrable (fun g => best (cst δ (path δ g)) 0 m) gaussLaw := by
  sorry

/-- The least cost on every mesh, by the definition of `sharpC`. -/
theorem best_mean_ge {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    sharpC * (δ*m) ≤ ∫ g, best (cst δ (path δ g)) 0 m ∂gaussLaw := by
  sorry

theorem chain_integrable (δ e : ℝ) (hδ : 0 < δ) (he : 0 < e) (S : Set ℕ) (M : ℕ) :
    Integrable (fun g => opt (finCost δ e (wall δ e S M g) g) M) gaussLaw := by
  sorry

/-- **Step 3.** Compare with a chain on the mesh 2qδ, with 2qδ close to a fixed small w. Its points
are even, its cost is near `sharpC` by `mesh_excess_upper` and `gridC_tendsto`, its penalties are at
most eδℓ/(2qδ)², its taxes at most 2√(eδ)ℓ. The rest at the end is one bin. -/
theorem chain_mean : ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ →
    δ ≤ δ₀ → ∃ L : ℝ, ∀ (M : ℕ) (S : Set ℕ), Even M → L ≤ δ*M → (∀ k ∈ S, Odd k) →
      ∫ g, opt (finCost δ e (wall δ e S M g) g) M ∂gaussLaw ≤ (sharpC + ε) * (δ*M) := by
  sorry

/-- **Proposition 5.** -/
theorem kinks_agree : KinksAgree := by
  sorry

end OracleCount.PhiFinite
