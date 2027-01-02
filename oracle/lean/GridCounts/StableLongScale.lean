module
public import GridCounts.StableLong
public import GridCounts.StableReturnWindow
import Mathlib.Tactic

/-! # Counting starts near missed turns at an intermediate scale

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The run length grows by a factor polynomial in d beyond the square root of the width scale. Choose a smaller exceptional fraction in the return bound to absorb this factor.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def longSpan (d : ℕ) := 2^(4*d)*(4*d+1)^4

/-- Mark full runs with no long edge and starts within range of a designated turn. -/
def longExceptions (D : ℝ) (P : ℕ) (U : Finset ℕ) (x : ℕ → ℝ) (j : ℕ) :=
  (shortRuns D P x j) ∪ ((range j).filter fun i => ∃ v ≤ P, i+v ∈ U)

theorem longExceptions_card (D : ℝ) (P : ℕ) (U : Finset ℕ) (x : ℕ → ℝ) (j : ℕ) :
    (longExceptions D P U x j).card ≤ (shortRuns D P x j).card + (P+1)*U.card := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  let I (v : ℕ) := U.image fun k => k-v
  refine (card_le_card (t := (range (P+1)).biUnion I) ?_).trans
    (card_biUnion_le.trans ((sum_le_sum (fun v (_ : v ∈ range (P+1)) =>
      show (I v).card ≤ U.card from card_image_le)).trans ?_))
  · intro i hi
    obtain ⟨v,hv,hmem⟩ := (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨v,mem_range.mpr (Nat.lt_succ_of_le hv),
      mem_image.mpr ⟨i+v,hmem,Nat.add_sub_cancel _ _⟩⟩
  simp

theorem longSpan_bound : ∀ᶠ d : ℕ in atTop, ((longSpan d : ℝ)+1) ≤ 2^(5*d) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ) < 2)).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/626))] with d hd h
  have h₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h₂ : (d:ℝ)^4 ≤ 1/626*2^d := (div_le_iff₀ (by positivity)).mp h
  have h₃ : (4*(d:ℝ)+1)^4+1 ≤ 2^d := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 4*(d:ℝ)+1)
      (show 4*(d:ℝ)+1 ≤ 5*d by linarith) 4
    linarith only [hh,h₂,one_le_pow₀ (n := 4) h₁]
  unfold longSpan
  push_cast
  rw [show 5*d = 4*d+d by omega,pow_add]
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (2:ℝ)^(4*d)),
    one_le_pow₀ (n := 4*d) (by norm_num : (1:ℝ) ≤ 2)]

theorem longSpan_cost {e L t : ℝ} {d : ℕ} (he : 0 < e) (hL : 0 < L) (ht : 0 < t)
    (hd : (longSpan d : ℝ)+1 ≤ 2^(5*d)) :
    ((longSpan d:ℝ)+1)*(e/2^(2*d)*L*t/√((2:ℝ)^(6*d))) ≤ e*L*t := by
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq ?_
  rw [show 6*d = 3*d*2 by omega,pow_mul _ (3*d) 2,sqrt_sq (by positivity),show 5*d = 2*d+3*d by omega,
    pow_add]
  field_simp

end OracleCount.GridCone
