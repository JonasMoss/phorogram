module

public import CountGap.Defs
public import PhiFinite.Rotation
import Mathlib.Tactic

/-! # The cyclic lemma

`brd n x k` is the k-th partial sum of x 0, …, x (n-1) after centring. `oneSign_prob`: for the
Gaussian increments, the bridge has one strict sign at all places at distance at least d from both
ends with probability at most 4d/n. The law is invariant under cyclic shifts, and at most 4d of the
n shifts have this property. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open SharpRisk SharpCount SharpCount.Mesh PhiFinite

/-- The mean of the first n terms. -/
def avg (n : ℕ) (x : ℕ → ℝ) : ℝ := (∑ l ∈ Finset.range n, x l) / n

/-- The partial sums of the centred terms. -/
def brd (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℝ := ∑ l ∈ Finset.range k, x l - k * avg n x

/-- The bridge is positive at distance at least d from both ends. -/
def PosMid (n d : ℕ) (x : ℕ → ℝ) : Prop := ∀ k, d ≤ k → k + d ≤ n → 0 < brd n x k

/-- The bridge has one strict sign at distance at least d from both ends. -/
def OneSign (n d : ℕ) (x : ℕ → ℝ) : Prop := PosMid n d x ∨ PosMid n d fun l => -x l

theorem avg_neg (n : ℕ) (x : ℕ → ℝ) : avg n (fun l => -x l) = -avg n x := by
  simp [avg, neg_div]

theorem brd_neg (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : brd n (fun l => -x l) k = -brd n x k := by
  simp [brd, avg_neg]; ring

theorem brd_succ (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : brd n x (k+1) - brd n x k = x k - avg n x := by
  simp only [brd, Finset.sum_range_succ]; push_cast; ring

theorem brd_measurable (n k : ℕ) : Measurable fun x => brd n x k := by
  unfold brd avg; fun_prop

theorem oneSign_measurable (n d : ℕ) : MeasurableSet {x | OneSign n d x} := by
  have h : MeasurableSet {x | PosMid n d x} := by
    simp only [PosMid, ofPred_forall]
    exact .iInter fun k => .iInter fun _ => .iInter fun _ =>
      measurableSet_lt measurable_const (brd_measurable n k)
  exact h.union (h.preimage (f := fun (x : ℕ → ℝ) l => -x l) (by fun_prop))

/-- At most 2d cyclic shifts are positive away from the ends. -/
private theorem card_pos (x : ℕ → ℝ) {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) (G : Finset ℕ)
    (hG : ∀ s ∈ G, s < n ∧ PosMid n d fun l => x (rot n s l)) : G.card ≤ 2*d := by
  let S (m : ℕ) : ℝ := ∑ l ∈ Finset.range m, (x (l % n) - avg n x)
  have h0 : S n = 0 := by
    have h1 : ∑ l ∈ Finset.range n, x (l % n) = ∑ l ∈ Finset.range n, x l :=
      Finset.sum_congr rfl fun l hl => by rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hl)]
    have h2 : (n:ℝ) ≠ 0 := by positivity
    simp only [S, Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      avg]
    field_simp; ring
  have hper (m : ℕ) : S (m+n) = S m := by
    rw [add_comm m n]
    simp only [S]
    rw [Finset.sum_range_add]
    simp only [Nat.add_mod_left]
    exact (congrArg (· + _) h0).trans (zero_add _)
  have hrot (s k : ℕ) (hk : k ≤ n) : ∑ l ∈ Finset.range k, x (rot n s l) =
      S (s+k) - S s + k * avg n x := by
    simp only [S]
    rw [Finset.sum_range_add, add_sub_cancel_left, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, sub_add_cancel]
    exact Finset.sum_congr rfl fun l hl => by
      rw [rot, ite_eq_left ((Finset.mem_range.1 hl).trans_le hk)]
  have hbrd (s k : ℕ) (hk : k ≤ n) : brd n (fun l => x (rot n s l)) k = S (s+k) - S s := by
    have h2 : (n:ℝ) ≠ 0 := by positivity
    have h1 : avg n (fun l => x (rot n s l)) = avg n x := by
      rw [avg, hrot s n le_rfl, hper]; field_simp; ring
    rw [brd, h1, hrot s k hk]; ring
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp
  set s := G.min' hne
  have hs := hG s (G.min'_mem hne)
  have hsub : G ⊆ Finset.Ico s (s+d) ∪ Finset.Ioo (s+n-d) n := by
    intro t ht
    have h1 : s ≤ t := G.min'_le t ht
    have h2 := hG t ht
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioo]
    by_contra hc
    have h3 := hs.2 (t-s) (by omega) (by omega)
    have h4 := h2.2 (n-(t-s)) (by omega) (by omega)
    rw [hbrd _ _ (by omega), show s+(t-s) = t by omega] at h3
    rw [hbrd _ _ (by omega), show t+(n-(t-s)) = s+n by omega, hper] at h4
    linarith
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Nat.card_Ico, Nat.card_Ioo]
  omega

/-- The bridge has one strict sign at distance at least d from both ends with probability at most
4d/n. -/
theorem oneSign_prob {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) :
    gaussLaw.real {x | OneSign n d x} ≤ 4*d/n := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let F : (ℕ → ℝ) → ℝ := {x | OneSign n d x}.indicator 1
  have hF : Measurable F := measurable_one.indicator (oneSign_measurable n d)
  have hi : Integrable F gaussLaw := (integrable_const (1:ℝ)).indicator (oneSign_measurable n d)
  have h1 (s : ℕ) := comp_moment (rot_injective (k := n) s) hF hi
  have key (x : ℕ → ℝ) : ∑ s ∈ Finset.range n, F (fun l => x (rot n s l)) ≤ 4*d := by
    have h2 := card_pos x hn hd ((Finset.range n).filter fun s => PosMid n d fun l => x (rot n s l))
      fun s hs => by simpa using hs
    have h3 := card_pos (fun l => -x l) hn hd
      ((Finset.range n).filter fun s => PosMid n d fun l => -x (rot n s l))
      fun s hs => by simpa using hs
    have h4 : ∑ s ∈ Finset.range n, F (fun l => x (rot n s l)) =
        ((Finset.range n).filter fun s => OneSign n d fun l => x (rot n s l)).card := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun s _ => by simp [F, indicator_apply]
    have h5 := Finset.card_union_le
      ((Finset.range n).filter fun s => PosMid n d fun l => x (rot n s l))
      ((Finset.range n).filter fun s => PosMid n d fun l => -x (rot n s l))
    rw [← Finset.filter_or] at h5
    have h6 : ((Finset.range n).filter fun s => OneSign n d fun l => x (rot n s l)).card ≤ 4*d := by
      refine (Finset.card_le_card fun s hs => ?_).trans (h5.trans ((add_le_add h2 h3).trans ?_))
      · exact Finset.mem_filter.2 (Finset.mem_filter.1 hs)
      · omega
    rw [h4]; exact_mod_cast h6
  have h2 := integral_mono (integrable_finsetSum _ fun s _ => (h1 s).1)
    (integrable_const (4*d:ℝ)) key
  rw [integral_finsetSum _ fun s _ => (h1 s).1] at h2
  simp only [(h1 _).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, integral_const,
    probReal_univ, one_smul] at h2
  rw [show ∫ x, F x ∂gaussLaw = _ from integral_indicator_one (oneSign_measurable n d)] at h2
  rw [le_div_iff₀ hn']
  linarith

end OracleCount.CountGap
