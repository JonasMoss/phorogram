module
public import GridCounts.ConeGaussianRate
import Mathlib.Tactic

/-! # One site for the whole Gaussian lattice

For oracle/notes/ratio-one-general.md, §3, Lemma 1. There are only finitely
many candidates inside a fixed test interval. A site recurring at arbitrarily
large horizons works for every finite fit, hence also for the restrictions
of any optimum on the line.
-/

open Set Filter MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {a u L d t : ℝ} {Y : ℝ → ℝ}

theorem latticeSites_finite (a L d : ℝ) (hu : 0 < u) :
    (latticeSites a u ∩ Icc L (L+d)).Finite := by
  refine ((finite_Icc ⌈(L-a)/u⌉ ⌊(L+d-a)/u⌋).image (fun i : ℤ => a+u*i)).subset ?_
  rintro _ ⟨⟨i,rfl⟩,hl,hr⟩
  refine ⟨i,⟨Int.ceil_le.mpr ((div_le_iff₀ hu).mpr ?_),
    Int.le_floor.mpr ((le_div_iff₀ hu).mpr ?_)⟩,rfl⟩ <;> linarith

/-- All optimal finite fits across the test interval, with no horizon
constraint. The same site must work even if the data choose the targets. -/
def forcesSite (Y : ℝ → ℝ) (a u L d t : ℝ) : Prop :=
  ∀ {price : ℝ} {x : ℕ → ℝ} {n : ℕ}, -(u/10^13) ≤ price → price ≤ 1/10^26 →
    latticeFit Y a u price x n → x 0 ≤ L → L+d ≤ x n →
    ∃ k, 0 < k ∧ k < n ∧ x k = t

def lineSite (Y : ℝ → ℝ) (a u L d : ℝ) : Prop :=
  ∃ t ∈ latticeSites a u, t ∈ Icc L (L+d) ∧ forcesSite Y a u L d t

theorem lineSite_of_horizons (hu : 0 < u)
    (h : ∀ m : ℕ, commonSiteOn Y a u (L-m) (L+d+m) L d) : lineSite Y a u L d := by
  let good := fun (t : ℝ) (m : ℕ) =>
    ∀ {price : ℝ} {x : ℕ → ℝ} {n : ℕ}, -(u/10^13) ≤ price → price ≤ 1/10^26 →
      latticeFit Y a u price x n → L-m ≤ x 0 → x n ≤ L+d+m → x 0 ≤ L → L+d ≤ x n →
      ∃ k, 0 < k ∧ k < n ∧ x k = t
  have hfreq : ∃ᶠ m in atTop, ∃ t ∈ latticeSites a u ∩ Icc L (L+d), good t m := by
    refine (Eventually.of_forall fun m => ?_).frequently
    obtain ⟨t,ht,hI,he⟩ := h m
    exact ⟨t,⟨ht,hI⟩,he⟩
  obtain ⟨t,ht,hw⟩ := (latticeSites_finite a L d hu).frequently_exists.mp hfreq
  refine ⟨t,ht.1,ht.2,?_⟩
  intro price x n hl hp hx hL hR
  obtain ⟨m,hm⟩ := exists_nat_gt (max (L-x 0) (x n-(L+d)))
  obtain ⟨j,hj,hjm⟩ := (hw.and_eventually (eventually_ge_atTop m)).exists
  have hij : (m:ℝ) ≤ j := by exact_mod_cast hjm
  exact hj hl hp hx (by linarith [(max_lt_iff.mp hm).1]) (by linarith [(max_lt_iff.mp hm).2]) hL hR

/-- Every interval of a bi-infinite optimum between two of its knots is
optimal among all partitions with the same endpoints. -/
def optimalLine (S : Set ℝ) (F : ℝ → ℝ → ℝ) (K : Set ℝ) : Prop :=
  (∀ z : ℝ, ∃ l ∈ K, l ≤ z) ∧ (∀ z : ℝ, ∃ r ∈ K, z ≤ r) ∧
    ∀ l ∈ K, ∀ r ∈ K, l < r → ∃ (x : ℕ → ℝ) (n : ℕ),
      x 0 = l ∧ x n = r ∧ BestPath S F x n ∧ K ∩ Icc l r = x '' Iic n

theorem forcesSite.mem_line (h : forcesSite Y a u L d t) (hd : 0 < d)
    {price : ℝ} {K : Set ℝ} (hl : -(u/10^13) ≤ price) (hp : price ≤ 1/10^26)
    (hk : optimalLine (latticeSites a u) (fee Y id price) K) : t ∈ K := by
  obtain ⟨l,hlk,hL⟩ := hk.1 L
  obtain ⟨r,hrk,hR⟩ := hk.2.1 (L+d)
  obtain ⟨x,n,h0,hn,hx,he⟩ := hk.2.2 l hlk r hrk (by linarith)
  obtain ⟨k,_,hk',hkt⟩ := h hl hp (Or.inl hx) (by linarith) (by linarith)
  exact (show t ∈ K ∩ Icc l r from he.symm ▸ (show t ∈ x '' Iic n from ⟨k,hk'.le,hkt⟩)).1

end OracleCount.GridCone
