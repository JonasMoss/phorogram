module
public import GridCounts.StableSlideLabels
public import GridCounts.StableLongScale
import Mathlib.Tactic

/-! # A growing distance between returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Allow a polynomial number of slope predictions at depth d. After charging the P+1 starts affected by a disputed knot, the extra factor still fits inside the decay 2^(-d).
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def slideRange (d : ℕ) : ℝ := 2*(4*(d:ℝ)+1)^12

def slideSpan (d : ℕ) := (4*d+1)*longSpan d

theorem slideRange_pos (d : ℕ) : 0 < slideRange d := by unfold slideRange; positivity

theorem longSpan_le_slideSpan (d : ℕ) : longSpan d ≤ slideSpan d :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem slideLabels_card {C : ℝ} (hC : 0 < C) : ((slideLabels C).card:ℝ)+1 ≤ 64*C+72 := by
  let k := ⌈32*C+34⌉
  have hk : 0 < k := Int.ceil_pos.mpr (by positivity)
  have he : ((slideLabels C).card:ℝ) = (k:ℝ)+1-(-k:ℤ) := by
    exact_mod_cast Int.card_Icc_of_le (-k) k (by omega)
  have hk' : (k:ℝ) < 32*C+34+1 := Int.ceil_lt_add_one _
  rw [he,Int.cast_neg]
  linarith only [hk']

theorem slideRange_span {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (longSpan d:ℝ)*(K*((slideLabels (slideRange d)).card+1))/2^(5*d) ≤ ε := by
  let A : ℝ := 200*K*5^16
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_pow_const_div_const_pow_of_one_lt 16 (by norm_num : (1:ℝ) < 2)).eventually
      (ge_mem_nhds (div_pos hε hA))] with d hd h
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hl : 4*(d:ℝ)+1 ≤ 5*d := by linarith only [hd']
  have hc : ((slideLabels (slideRange d)).card:ℝ)+1 ≤ 200*(4*(d:ℝ)+1)^12 := by
    refine (slideLabels_card (slideRange_pos d)).trans ?_
    unfold slideRange
    linarith only [one_le_pow₀ (n:=12) (by linarith only [hd'] : 1 ≤ 4*(d:ℝ)+1)]
  unfold longSpan
  push_cast
  calc
    _ ≤ (2:ℝ)^(4*d)*(4*(d:ℝ)+1)^4*(K*(200*(4*(d:ℝ)+1)^12))/2^(5*d) := by gcongr
    _ = (4*(d:ℝ)+1)^16/2^d*(200*K) := by
      rw [show 5*d = 4*d+d by omega,pow_add]
      field_simp
    _ ≤ (5*(d:ℝ))^16/2^d*(200*K) := by gcongr
    _ = (d:ℝ)^16/2^d*A := by unfold A; rw [mul_pow]; ring
    _ ≤ ε := (le_div_iff₀ hA).mp h

end OracleCount.GridCone
