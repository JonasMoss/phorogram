module
public import GridCounts.LocalSlide
import Mathlib.Tactic

/-! # From small score translations to arbitrary shifts

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Travel along
the first axis and then the second, dividing each segment into
steps of length at most d.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem local_telescope_one {G : ℝ → ℝ} {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d)
    (h : ∀ x t, |t| ≤ d → |G x - G (x+t)| ≤ C) (x y : ℝ) :
    |G x - G y| ≤ C * (1 + |x-y| / d) := by
  let n := ⌊|x-y| / d⌋₊ + 1
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  have hn' : |x-y| / d < (n:ℝ) := by simpa [n] using Nat.lt_floor_add_one (|x-y|/d)
  let t := (y-x) / (n:ℝ)
  have ht : |t| ≤ d := by
    unfold t
    rw [abs_div,abs_of_pos hn,abs_sub_comm,div_le_iff₀ hn,mul_comm]
    exact ((div_lt_iff₀ hd).mp hn').le
  let u := fun i : ℕ => G (x + (i:ℝ)*t)
  have hstep (i : ℕ) : |u i - u (i+1)| ≤ C := by
    unfold u
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact h _ _ ht
  have h0 : u 0 = G x := by simp [u]
  have h1 : u n = G y := by
    unfold u t
    rw [mul_div_cancel₀ _ hn.ne',add_sub_cancel]
  rw [← h0,← h1,← Finset.sum_range_sub']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hstep i).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ hC
  unfold n
  rw [Nat.cast_add,Nat.cast_one,add_comm]
  exact add_le_add_right (Nat.floor_le (by positivity)) _

theorem local_telescope {F : ScorePair → ℝ} {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d)
    (h : ∀ a t, |t| ≤ d → |F a - F (a + (t,0))| ≤ C ∧ |F a - F (a + (0,t))| ≤ C)
    (a b : ScorePair) :
    |F a - F b| ≤ C * (2 + (|a.1 - b.1| + |a.2 - b.2|) / d) := by
  have ha := local_telescope_one (G := fun x => F (x,a.2)) hC hd
    (fun x t ht => by simpa using (h (x,a.2) t ht).1) a.1 b.1
  have hb := local_telescope_one (G := fun y => F (b.1,y)) hC hd
    (fun y t ht => by simpa using (h (b.1,y) t ht).2) a.2 b.2
  exact (abs_sub_le _ (F (b.1,a.2)) _).trans ((add_le_add ha hb).trans_eq (by ring))

end OracleCount.GridCone
