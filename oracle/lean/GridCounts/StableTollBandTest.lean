module
public import GridCounts.StableTollBandProb
public import GridCounts.StablePinCriterion
public import GridCounts.StableTollBarrierRate
import Mathlib.Tactic

/-! # Testing the paired cut sum on intermediate lengths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Compare with the price gain on one interval of the full route. No
choice of a sample-dependent price is needed for the test.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v P d e D M B : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N : ℕ} {I J : Finset ℕ}
variable {F : ℕ → ℕ → ℝ} {U : ℕ → ℝ} {L n : ℕ}
variable {R u t h ε q ρ η μ c L : ℝ}

def tollPairBand (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K N : ℕ) (v : ℝ) :=
  tollBand j N (tollData S W x (-v)) K N + tollBand j N (tollData S W x v) K N

def tollBandSuccess (n : ℕ) (u h c η ε : ℝ) (p : Path × Path) : Prop :=
  let S := latticeSites 0 u
  let L := (n:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  let K := ⌈c/h⌉₊
  let N := ⌈η*t⌉₊
  ∃ x j, Route S 0 (u*n) x j ∧ BestPath S (fee (linePath p) id 0) x j ∧
    tollPairBand S (linePath p) x j K N (linePrice u h) ≤ h*ε*L*u

/-- The price limit is outside the mesh limit. The two cutoff constants
are chosen before either limit. A single sequence of window sizes suffices. -/
def StableTollBand : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q > (0:ℝ), ∃ᶠ m : ℕ in atTop, ∀ c > (0:ℝ), ∃ η > (0:ℝ),
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      lineLaw.real {p | ¬ tollBandSuccess (m*⌈(m:ℝ)/u⌉₊) u h c η ε p} ≤ 1-q

theorem Route.toll_pair_band (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (W : ℝ → ℝ) (v : ℝ) (hK : 0 < K) (N : ℕ) :
    tollPairBand S W x j K N v ≤
      tollGain S 0 x (fee W id (-v)) j + tollGain S 0 x (fee W id v) j := by
  by_cases h : K ≤ N
  · exact add_le_add (hx.toll_band_bound hs W (-v) hK h).2 (hx.toll_band_bound hs W v hK h).2
  simpa [tollPairBand,tollBand,Finset.Ico_eq_empty_of_le (lt_of_not_ge h).le] using
    add_nonneg (hx.toll_gain_nonneg hs (le_refl j) (fee W id (-v)))
      (hx.toll_gain_nonneg hs (le_refl j) (fee W id v))

theorem Route.toll_pin_gain (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (W : ℝ → ℝ) (D v : ℝ) :
    pinCost S 0 r W D x j v ≤
      tollGain S 0 x (fee W id (-v)) j + tollGain S 0 x (fee W id v) j := by
  unfold pinCost tollGain
  rw [hx.right]
  linarith only [(hx.pin_bounds hs W D (-v)).2,(hx.pin_bounds hs W D v).2]

end OracleCount.GridCone
