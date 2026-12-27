module
public import Penalised.FastSlopeBlockClock
import Mathlib.Tactic

/-! Two global Wiener increment bounds on overlapping windows. No union over the chosen histogram tiles. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockMesh
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock ScanMeshSwap
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}

variable {d : ℝ}

def Modulus (d Z : ℝ) (B : Path) :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ 2 → y ≤ 2 → |x-y| ≤ d → |B x-B y| ≤ 2*Z*√d

def frame (hd : 0 < d) (i : ℕ) : ScanExchange.Cell where
  left := i*d
  right := i*d+2*d
  nonneg := by positivity
  lt := by linarith

def bad (hd : 0 < d) (Z : ℝ) (n : ℕ) :=
  ⋃ i ∈ Finset.range (n+1), {B | ¬oscillation (frame hd i) (Z*√(2*d)) B}

theorem measurable (hd : 0 < d) (Z : ℝ) (n : ℕ) : MeasurableSet (bad hd Z n) :=
  MeasurableSet.biUnion (Finset.finite_toSet (Finset.range (n+1))).countable (fun _ _ => (osc_meas _ _).compl)

theorem tail (hd : 0 < d) (hz : 0 ≤ Z) (n : ℕ) :
    wiener.real (bad hd Z n) ≤ (n+1)*(4*exp (-(1/8)*Z^2)) := by
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ => 4*exp (-(1/8)*Z^2)) fun i _ => ?_).trans_eq ?_)
  · simpa only [frame,add_sub_cancel_left] using single_tail (frame hd i) hz
  simp

theorem good (hd : 0 < d) (hz : 0 ≤ Z) (hn : 2 ≤ n*d) (hs : B ∉ bad hd Z n) :
    Modulus d Z B := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) (hx' : x ≤ 2) (ht : y-x ≤ d) :
      |B x-B y| ≤ 2*Z*√d := by
    let i := ⌊x/d⌋₊
    have hi : (i:ℝ) ≤ x/d := Nat.floor_le (by positivity)
    have hi' : i ≤ n := by
      exact_mod_cast hi.trans ((div_le_iff₀ hd).mpr (hx'.trans hn))
    have hu : x < (i+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
    have hl : i*d ≤ x := (le_div_iff₀ hd).mp hi
    have ho : oscillation (frame hd i) (Z*√(2*d)) B := by
      by_contra h'
      exact hs (mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hi')) h')
    refine (ho x ⟨hl,?_⟩ y ⟨hl.trans hy,?_⟩).trans ?_
    · change x ≤ i*d+2*d
      linarith
    · change y ≤ i*d+2*d
      linarith
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num : √(2:ℝ) ≤ 2) hz)) (sqrt_nonneg _)
  intro x y hx hy hx' hy' ht
  rcases le_total x y with hxy|hyx
  · exact h x y hx hxy hx' (by linarith [(abs_le.mp ht).1])
  rw [abs_sub_comm]
  exact h y x hy hyx hy' (abs_le.mp ht).2

end OracleCount.Penalised.Extreme.Fast.SlopeBlockMesh
