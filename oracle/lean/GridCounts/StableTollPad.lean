module
public import GridCounts.StableTollCuts
import Mathlib.Tactic

/-! # All lengths and all exact cuts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Clamping both ends makes the sums invariant to shifting a window.
The two pieces of every split then have the same counting convention.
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

/-- Extend an array of interval gains constantly beyond both endpoints. -/
def tollPad (j N a : ℕ) := min (a-N) j

def tollWindows (j N : ℕ) (F : ℕ → ℕ → ℝ) (K : ℕ) :=
  ∑ a ∈ range (N+j), F (tollPad j N a) (tollPad j N (a+K))

def tollSplits (j N : ℕ) (F : ℕ → ℕ → ℝ) (K : ℕ) :=
  let p := tollPad j N
  ∑ i ∈ range K, ∑ a ∈ range (N+j),
    (F (p a) (p (a+K)) - F (p a) (p (a+i)) - F (p (a+i)) (p (a+K)))

theorem tollPad.mono (j N : ℕ) : Monotone (tollPad j N) :=
  fun _ _ h => min_le_min (Nat.sub_le_sub_right h _) le_rfl

theorem tollWindows.shift (hf : ∀ i ≤ j, F i i = 0) (hi : i ≤ K) (hK : K ≤ N) :
    ∑ a ∈ range (N+j), F (tollPad j N (a+i)) (tollPad j N (a+K)) =
      tollWindows j N F (K-i) := by
  let p := tollPad j N
  let G a := F (p a) (p (a+(K-i)))
  have he := sum_range_add G i (N+j)
  rw [Nat.add_comm i (N+j),sum_range_add G (N+j) i] at he
  have h₁ : ∑ a ∈ range i, G a = 0 := by
    refine sum_eq_zero fun a ha => ?_
    have ha' := mem_range.mp ha
    simp [G,p,tollPad,Nat.sub_eq_zero_of_le (by omega : a ≤ N),
      Nat.sub_eq_zero_of_le (by omega : a+(K-i) ≤ N),hf _ (Nat.zero_le _)]
  have h₂ : ∑ a ∈ range i, G (N+j+a) = 0 := by
    refine sum_eq_zero fun a _ => ?_
    unfold G p tollPad
    rw [min_eq_right (by omega : j ≤ N+j+a-N),
      min_eq_right (by omega : j ≤ N+j+a+(K-i)-N),hf j le_rfl]
  rw [h₁,h₂,add_zero,zero_add] at he
  refine Eq.trans ?_ he.symm
  refine sum_congr rfl fun a _ => ?_
  unfold G p
  rw [Nat.add_comm i a,show a+i+(K-i) = a+K by omega]

theorem tollWindows.zero (hf : ∀ i ≤ j, F i i = 0) : tollWindows j N F 0 = 0 :=
  sum_eq_zero fun _ _ => hf _ (min_le_right ..)

theorem tollSplits.eq (hf : ∀ i ≤ j, F i i = 0) (hK : K ≤ N) :
    tollSplits j N F K = ((K:ℝ)-1)*tollWindows j N F K -
      2*∑ i ∈ range K, tollWindows j N F i := by
  let U := tollWindows j N F
  have hs (i) (hi : i ∈ range K) := tollWindows.shift hf (mem_range.mp hi).le hK
  have hsum : (∑ i ∈ range K, U (K-i)) = (∑ i ∈ range K, U i)+U K := by
    have he := sum_range_reflect U (K+1)
    have h₀ : U 0 = 0 := tollWindows.zero hf
    rw [sum_range_succ,sum_range_succ] at he
    simpa only [Nat.add_sub_cancel,Nat.sub_self,h₀,add_zero,Nat.add_sub_cancel_right,
      show ∀ i : ℕ, K+1-1-i = K-i from fun i => by omega] using he
  unfold tollSplits
  dsimp only
  simp_rw [sum_sub_distrib]
  have h' : (∑ i ∈ range K, ∑ a ∈ range (N+j),
      F (tollPad j N (a+i)) (tollPad j N (a+K))) = ∑ i ∈ range K, U (K-i) :=
    sum_congr rfl hs
  rw [h',hsum,sum_const,card_range,nsmul_eq_mul]
  unfold U tollWindows
  ring

def tollData (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (v : ℝ) (a b : ℕ) :=
  tollLocal S W x a b v

theorem Route.toll_diag (hx : Route S 0 r x j) (W : ℝ → ℝ) (v : ℝ) (i : ℕ) (hi : i ≤ j) :
    tollData S W x v i i = 0 := by
  have h := hx.mem i hi
  obtain ⟨y,m,hy,_,he⟩ := mem_routeCosts.mp
    (segment_min (S := S) (by rw [Set.Icc_self]; exact (Set.finite_singleton (x i)).inter_of_right _)
      h h le_rfl (fee W id v)).1
  have hm : m = 0 := by
    by_contra! hm
    have ht := hy.mono (Nat.zero_le m) (le_refl m) (Nat.pos_of_ne_zero hm)
    rw [hy.left,hy.right] at ht
    exact lt_irrefl _ ht
  simp [tollData,tollLocal,← he,hm,pathCost]

theorem Route.toll_data_nonneg (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ha : a ≤ b) (hb : b ≤ j) (W : ℝ → ℝ) (v : ℝ) : 0 ≤ tollData S W x v a b :=
  sub_nonneg.mpr (hx.slide_segment_part hs ha hb (fun _ _ hn => hx.mem _ (hn.trans hb)) _)

theorem Route.toll_data_split (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ha : a ≤ i) (hi : i ≤ b) (hb : b ≤ j) (W : ℝ → ℝ) (v : ℝ) :
    0 ≤ tollData S W x v a b - tollData S W x v a i - tollData S W x v i b := by
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (hx.site (ha.trans (hi.trans hb))).2.1 (hx.site hb).2.2))
  have ht := segmentValue_triangle hf (hx.mem a (ha.trans (hi.trans hb))) (hx.mem _ hb)
    ⟨hx.mem _ (hi.trans hb),hx.mono.monotoneOn (ha.trans (hi.trans hb)) (hi.trans hb) ha,
      hx.mono.monotoneOn (hi.trans hb) hb hi⟩ (fee W id v)
  unfold tollData tollLocal
  linarith only [ht,pathCost_add (fee W id v) x ha hi]

theorem Route.toll_splits_nonneg (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (N K : ℕ) (W : ℝ → ℝ) (v : ℝ) :
    0 ≤ tollSplits j N (tollData S W x v) K :=
  sum_nonneg fun i hi => sum_nonneg fun a _ => hx.toll_data_split hs
    (tollPad.mono j N (Nat.le_add_right a i))
    (tollPad.mono j N (Nat.add_le_add_left (mem_range.mp hi).le a)) (min_le_right ..) _ _

end OracleCount.GridCone
