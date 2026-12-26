module

public import PseudoRegular.Interpolation
import Mathlib.Tactic

/-! Rational approximation from the left, preserving equal adjacent widths. -/

open Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {B : Bins}

def down (i : ℕ) (x : ℝ) : ℝ := (⌊x*(i+1:ℕ)⌋ : ℝ)/(i+1:ℕ)

theorem down_bounds (i : ℕ) (x : ℝ) :
    x - 1/((i:ℝ)+1) ≤ down i x ∧ down i x ≤ x := by
  have hi : (0:ℝ) < (i:ℝ)+1 := by positivity
  unfold down
  push_cast
  rw [le_div_iff₀ hi, div_le_iff₀ hi, sub_mul, one_div, inv_mul_cancel₀ hi.ne']
  exact ⟨(Int.sub_one_lt_floor _).le, Int.floor_le _⟩

theorem down_lim (x : ℝ) : Tendsto (fun i => down i x) atTop (𝓝 x) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun i => (down_bounds i x).1) (fun i => (down_bounds i x).2)
  simpa using (tendsto_const_nhds (x := x)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

def shift (B : Bins) (i : ℕ) := warp B (down i)

theorem shift_ends (hb : FreePartition B) (i : ℕ) :
    shift B i 0 = 0 ∧ shift B i 1 = 1 := by
  have h0 : ¬ Interior B 0 := fun ⟨_,h⟩ => lt_irrefl _ (h.bounds hb).1
  have h1 : ¬ Interior B 1 := fun ⟨_,h⟩ => lt_irrefl _ (h.bounds hb).2.1
  unfold shift
  rw [warp_boundary h0, warp_boundary h1]
  simp [down]; positivity

theorem shift_rat (B : Bins) (i : ℕ) (x : ℝ) : ∃ q : ℚ, (q:ℝ) = shift B i x := by
  have aux (y : ℝ) : ∃ q : ℚ, (q:ℝ) = down i y :=
    ⟨(⌊y*(i+1:ℕ)⌋ : ℚ)/(i+1:ℕ), by simp [down]⟩
  unfold shift warp
  split
  · suffices ∀ d : ℝ, ∀ m n : ℕ, ∃ q : ℚ, (q:ℝ) = blend (down i) x d m n from this _ _ _
    intro d m n
    obtain ⟨a,ha⟩ := aux (x-m*d)
    obtain ⟨b,hb⟩ := aux (x+n*d)
    refine ⟨(n*a+m*b)/(m+n), ?_⟩
    unfold blend
    push_cast
    rw [ha,hb]
  · exact aux _

theorem shift_spec (hb : FreePartition B) (x : ℝ) :
    (∀ i, shift B i x ≤ x) ∧ Tendsto (fun i => shift B i x) atTop (𝓝 x) := by
  by_cases hi : Interior B x
  · obtain ⟨d,h⟩ := hi
    have hd := (h.bounds hb).2.2.ne'
    unfold shift
    simp_rw [warp_link hb h, count_step hb (show Interior B x from ⟨d,h⟩) hd]
    suffices ∀ m n : ℕ, 0 < n → (∀ i, blend (down i) x d m n ≤ x) ∧
        Tendsto (fun i => blend (down i) x d m n) atTop (𝓝 x) from this _ _ (Nat.succ_pos _)
    intro m n hn
    have hp : (0:ℝ) < m + (n:ℝ) := by positivity
    have eq : ((n:ℝ)*(x-m*d)+m*(x+n*d))/(m+n) = x := by
      rw [div_eq_iff hp.ne']; ring
    constructor
    · intro i
      refine le_trans ?_ eq.le
      exact div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (down_bounds i _).2 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (down_bounds i _).2 (Nat.cast_nonneg _))) hp.le
    · have hl := (((down_lim (x-m*d)).const_mul (n:ℝ)).add
        ((down_lim (x+n*d)).const_mul (m:ℝ))).div_const ((m:ℝ)+n)
      rw [eq] at hl
      exact hl
  · unfold shift
    simp_rw [warp_boundary hi]
    exact ⟨fun i => (down_bounds i x).2, down_lim x⟩

end OracleCount.PseudoRegular
