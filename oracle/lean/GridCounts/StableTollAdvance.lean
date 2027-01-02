module
public import GridCounts.StableTollSliding
import Mathlib.Tactic

/-! # From overlap to an exact cut at any knot

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Move the cut to a nearby wide edge and charge the intervening growth of
prefix savings. Each increment is used at most N times.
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

/-- The extra prefix cost between a proposed cut and the next wide edge,
stopping at the end of the window if necessary. -/
def tollAdvance (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (a K N i : ℕ) (v : ℝ) :=
  tollLocal S W x a (a+min (i+N) K) v - tollLocal S W x a (a+i) v

theorem Route.toll_advance_sum (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (hb : a+K ≤ j) (N : ℕ) (W : ℝ → ℝ) (v : ℝ) :
    ∑ i ∈ range K, tollAdvance S W x a K N i v ≤ N*tollLocal S W x a (a+K) v := by
  let G i := tollLocal S W x a (a+min i K) v
  have he := sum_range_add G N K
  rw [Nat.add_comm N K,sum_range_add G K N] at he
  have hz : 0 ≤ ∑ i ∈ range N, G i := by
    refine sum_nonneg fun i _ => sub_nonneg.mpr ?_
    exact hx.slide_segment_part hs (Nat.le_add_right ..) (by omega)
      (fun n _ hn => hx.mem _ (by omega)) _
  have ht : (∑ i ∈ range N, G (K+i)) = N*tollLocal S W x a (a+K) v := by simp [G]
  have hs' : (∑ i ∈ range K, tollAdvance S W x a K N i v) =
      ∑ i ∈ range K, (G (N+i)-G i) := by
    refine sum_congr rfl fun i hi => ?_
    simp only [G,Nat.add_comm N i,min_eq_left (mem_range.mp hi).le,tollAdvance]
  rw [hs',sum_sub_distrib]
  linarith only [he,hz,ht]

theorem Route.toll_pin_sum (_hx : Route S 0 r x j) (_hs : (S ∩ Icc 0 r).Finite)
    (_hb : a+K ≤ j) (hi : i < K) (W : ℝ → ℝ) (v : ℝ) :
    pinToll S (x a) (x (a+i)) (x (a+K)) (fee W id v) =
      tollLocal S W x a (a+K) v - tollLocal S W x a (a+i) v -
        tollLocal S W x (a+i) (a+K) v := by
  unfold pinToll tollLocal
  linarith only [pathCost_add (fee W id v) x (Nat.le_add_right a i) (by omega : a+i ≤ a+K)]

theorem Route.toll_pin_le_advance (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (hb : a+K ≤ j) (hi : i < K) (N : ℕ) (W : ℝ → ℝ) (v : ℝ) :
    pinToll S (x a) (x (a+i)) (x (a+K)) (fee W id v) ≤
      tollAdvance S W x a K N i v + tollLocal S W x a (a+K) v := by
  have h₁ : 0 ≤ tollLocal S W x (a+i) (a+K) v :=
    sub_nonneg.mpr (hx.slide_segment_part hs (by omega) hb
      (fun n _ hn => hx.mem _ (hn.trans hb)) _)
  have h₂ : 0 ≤ tollLocal S W x a (a+min (i+N) K) v :=
    sub_nonneg.mpr (hx.slide_segment_part hs (Nat.le_add_right ..) (by omega)
      (fun n _ hn => hx.mem _ (by omega)) _)
  rw [hx.toll_pin_sum hs hb hi]
  unfold tollAdvance
  linarith only [h₁,h₂]

theorem Route.toll_pin_good (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (hb : a+K ≤ j) (hi : i < K) (hP : 0 < P)
    (hwide : ∀ l ∉ J, l+N ≤ j → ∃ f, l ≤ f ∧ f < l+N ∧ e ≤ x (f+1)-x f)
    (ha : a ∉ tollOverlapFails S W x j K v P e) (hj : a+i ∉ J) :
    pinToll S (x a) (x (a+i)) (x (a+K)) (fee W id v) ≤
      tollAdvance S W x a K N i v + P := by
  rw [hx.toll_pin_sum hs hb hi]
  unfold tollAdvance
  rcases le_total K (i+N) with h|h
  · rw [min_eq_right h]
    have h₁ : 0 ≤ tollLocal S W x (a+i) (a+K) v :=
      sub_nonneg.mpr (hx.slide_segment_part hs (by omega) hb
        (fun n _ hn => hx.mem _ (hn.trans hb)) _)
    linarith only [h₁,hP]
  rw [min_eq_left h]
  obtain ⟨f,hl,hr,he⟩ := hwide _ hj (by omega)
  have ho : tollOverlap S W x a f (a+K) v ≤ P := le_of_not_gt fun hn =>
    ha (mem_filter.mpr ⟨mem_range.mpr (by omega),hb,f,by omega,by omega,he,hn⟩)
  have h₁ := hx.toll_local_mono hs (le_refl a) (by omega : a ≤ f+1)
    (by omega : f+1 ≤ a+(i+N)) (by omega) W v
  have h₂ := hx.toll_local_mono hs hl (by omega : f ≤ a+K) le_rfl hb W v
  unfold tollOverlap at ho
  linarith only [h₁,h₂,ho]

end OracleCount.GridCone
