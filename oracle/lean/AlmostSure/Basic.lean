module

public import SharpCount.Contents
public import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-! # Shared definitions for the almost sure laws

The proof is in `oracle/notes/almost-sure-lean.md`. The interval [0,1] is cut into few long blocks.
A state on a block is a partition of the block into full bins, where the cells at inner block ends
may be free. The value of a block is the least cost of a state, minus a small price for a count. It
depends on the observations in the block only. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

/-- Number of observations in [l,r). -/
def cnt (w : Batch) (l r : ℝ) : ℕ := countIn (Ico l r) w

/-- The bin [l,r) is full: the gap has no zero in its interior. See (3.1). -/
def Full (w : Batch) (l r : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < cnt w l r → cnt w l (l + k * ((r - l) / cnt w l r)) ≠ k

/-- Finite partitions of [a,b) into half-open bins. -/
structure PartOn (a b : ℝ) (P : Bins) : Prop where
  proper : ∀ e ∈ P, a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ b
  sep : ∀ e ∈ P, ∀ d ∈ P, e = d ∨ e.2 ≤ d.1 ∨ d.2 ≤ e.1
  covers : ∀ t ∈ Ico a b, ∃ e ∈ P, t ∈ Ico e.1 e.2

/-- n times the loss of a bin, for the sample size n. The configuration may have another size. -/
def binCost (f : ℝ → ℝ) (n : ℕ) (w : Batch) (e : ℝ × ℝ) : ℝ :=
  n * ∫ x in e.1..e.2, (f x - cnt w e.1 e.2 / (n * (e.2 - e.1))) ^ 2

/-- n times the loss of the best constant on [l,r). -/
def freeCost (f : ℝ → ℝ) (n : ℕ) (l r : ℝ) : ℝ :=
  n * ∫ x in l..r, (f x - (prim f r - prim f l) / (r - l)) ^ 2

/-- Candidates for a state: bins on [left,right), and free cells on both sides. -/
structure Cells where
  left : ℝ
  right : ℝ
  bins : Bins

/-- A state on the block [a,b). The left end may be free if L holds, the right end if R holds. -/
structure IsState (w : Batch) (a b : ℝ) (L R : Prop) (s : Cells) : Prop where
  le_left : a ≤ s.left
  le_mid : s.left ≤ s.right
  le_right : s.right ≤ b
  eq_left : ¬L → s.left = a
  eq_right : ¬R → s.right = b
  part : PartOn s.left s.right s.bins
  full : ∀ e ∈ s.bins, Full w e.1 e.2

/-- The occupied bins. -/
def occ (w : Batch) (P : Bins) : Bins := P.filter fun e => 0 < cnt w e.1 e.2

def stateCost (f : ℝ → ℝ) (n : ℕ) (w : Batch) (a b : ℝ) (s : Cells) : ℝ :=
  freeCost f n a s.left + freeCost f n s.right b + ∑ e ∈ s.bins, binCost f n w e

/-- The cost minus the price t for the count A. -/
def stateVal (f : ℝ → ℝ) (n : ℕ) (t : ℝ) (A : Batch → Bins → ℝ) (w : Batch) (a b : ℝ)
    (s : Cells) : ℝ :=
  stateCost f n w a b s - t * A w (occ w s.bins)

/-- The value of a block. -/
def blockVal (f : ℝ → ℝ) (n : ℕ) (t : ℝ) (A : Batch → Bins → ℝ) (a b : ℝ) (L R : Prop)
    (w : Batch) : ℝ :=
  ⨅ s : {s // IsState w a b L R s}, stateVal f n t A w a b s.1

/-- Disjoint full occupied bins inside [a,b). -/
structure Good (w : Batch) (a b : ℝ) (P : Bins) : Prop where
  proper : ∀ e ∈ P, a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ b
  sep : ∀ e ∈ P, ∀ d ∈ P, e = d ∨ e.2 ≤ d.1 ∨ d.2 ≤ e.1
  full : ∀ e ∈ P, Full w e.1 e.2
  occ : ∀ e ∈ P, 0 < cnt w e.1 e.2

/-- The counts of all Borel subsets of [a,b). -/
abbrev regionField (a b : ℝ) : MeasurableSpace Batch :=
  MeasurableSpace.comap
    (fun w (S : {S : Set ℝ // MeasurableSet S ∧ S ⊆ Ico a b}) => countIn S.1 w) inferInstance

/-- Move both ends of each bin by the map s. -/
def move (s : ℝ → ℝ) (P : Bins) : Bins := P.image fun e => (s e.1, s e.2)

/-- (A1), (A2) and (A3) for a count on the block [a,b). -/
structure IsCount (a b : ℝ) (A : Batch → Bins → ℝ) : Prop where
  empty : ∀ w, A w ∅ = 0
  lip : ∀ w P Q, Good w a b P → Good w a b Q → |A w P - A w Q| ≤ (symmDiff P Q).card
  shift : ∀ w P, Good w a b P → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ → ℝ,
    (∀ e ∈ P, (e.1 - δ ≤ s e.1 ∧ s e.1 ≤ e.1 ∧ a ≤ s e.1) ∧ e.2 - δ ≤ s e.2 ∧ s e.2 ≤ e.2) →
      A w (move s P) = A w P
  meas : ∀ P : Bins, (∀ e ∈ P, a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ b) →
    Measurable[regionField a b] fun w => A w P

/-! ### Blocks -/

/-- Block ends 0 = z 0 < z 1 < … < z K = 1 with gaps of length at least v. -/
structure IsBlocks (K : ℕ) (z : ℕ → ℝ) (v : ℝ) : Prop where
  pos : 0 < K
  zero : z 0 = 0
  one : z K = 1
  gap : ∀ J < K, z J + v ≤ z (J+1)

/-- The value of the block [z J, z (J+1)) among K blocks. -/
def val (f : ℝ → ℝ) (n : ℕ) (t : ℝ) (A : ℕ → Batch → Bins → ℝ) (K : ℕ) (z : ℕ → ℝ) (J : ℕ)
    (w : Batch) : ℝ :=
  blockVal f n t (A J) (z J) (z (J+1)) (J ≠ 0) (J+1 ≠ K) w

/-- A state on each block. -/
def States (w : Batch) (K : ℕ) (z : ℕ → ℝ) (s : ℕ → Cells) : Prop :=
  ∀ J < K, IsState w (z J) (z (J+1)) (J ≠ 0) (J+1 ≠ K) (s J)

/-- The bins of P inside [a,b). -/
def within (a b : ℝ) (P : Bins) : Bins := P.filter fun e => a ≤ e.1 ∧ e.2 ≤ b

/-- The count of a partition: the sum over the blocks. -/
def total (A : ℕ → Batch → Bins → ℝ) (K : ℕ) (z : ℕ → ℝ) (w : Batch) (B : Bins) : ℝ :=
  ∑ J ∈ Finset.range K, A J w (occ w (within (z J) (z (J+1)) B))

/-- The count zero, for the values without a price. -/
def noCount : ℕ → Batch → Bins → ℝ := fun _ _ _ => 0

/-- Points within v of an inner block end. -/
def edges (K : ℕ) (z : ℕ → ℝ) (v : ℝ) : Set ℝ :=
  ⋃ J ∈ Finset.Ico 1 K, Icc (z J - v) (z J + v)

/-- Number of blocks at sample size n: the integer part of T^{1/5}. -/
def blockNum (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/15:ℝ)⌋₊

/-- Ends of the equal blocks. -/
def ends (n J : ℕ) : ℝ := (J:ℝ) / blockNum n

/-! ### Events -/

/-- All intervals of length at least v have nearly the expected number of observations. -/
def RegAt (f : ℝ → ℝ) (n : ℕ) (v q : ℝ) (w : Batch) : Prop :=
  ∀ l r, 0 ≤ l → r ≤ 1 → v ≤ r - l →
    ((cnt w l r : ℝ) - n * (prim f r - prim f l)) ^ 2 ≤ q * (n * (r - l))

/-- The regular event (4.1), with 1/T = n^{-1/3} and T^{1/25} = n^{1/75}. -/
def RegSample (f : ℝ → ℝ) (n : ℕ) (w : Batch) : Prop :=
  RegAt f n ((n:ℝ)^(-(1/3):ℝ)) ((n:ℝ)^(1/75:ℝ)) w

/-- Failure probability at most C/n². -/
def Sure (f : ℝ → ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
    (sampleLaw f n).real Eᶜ ≤ C / (n:ℝ)^2 ∧ ∀ X ∈ E, P n X

/-- The law of one infinite iid sequence. -/
abbrev seqLaw (f : ℝ → ℝ) : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => densLaw f

/-- The first n observations. -/
def first (n : ℕ) (ω : ℕ → ℝ) : Fin n → ℝ := fun i => ω i

end OracleCount.AlmostSure
