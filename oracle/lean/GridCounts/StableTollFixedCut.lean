module
public import GridCounts.StableTollAdvance
import Mathlib.Tactic

/-! # Paying for the exceptional windows at each cut position

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Outside two small sets the correction uses nearby width. Charge full
local savings on the exceptions using the sliding bound.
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

def tollFull (j K : ℕ) := (range j).filter fun a => a+K ≤ j

def tollCuts (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K : ℕ) (v : ℝ) :=
  ∑ a ∈ tollFull j K, ∑ i ∈ range K, pinToll S (x a) (x (a+i)) (x (a+K)) (fee W id v)

theorem Route.toll_full (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (W : ℝ → ℝ) (v : ℝ) (K : ℕ) :
    ∑ a ∈ tollFull j K, tollLocal S W x a (a+K) v ≤
      (K:ℝ)*tollGain S 0 x (fee W id v) j := by
  have ht := hx.toll_sweep hs W v (K:=K) (f:=fun a => min (a+K) j)
    (fun a ha => ⟨le_min (Nat.le_add_right ..) ha.le,le_rfl⟩)
  refine le_trans ?_ ht
  refine (sum_congr rfl (g:=fun a => tollLocal S W x a (min (a+K) j) v)
    (fun a ha => by rw [min_eq_left (mem_filter.mp ha).2])).le.trans ?_
  refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun a ha _ => sub_nonneg.mpr ?_
  exact hx.slide_segment_part hs (le_min (Nat.le_add_right ..) (mem_range.mp ha).le)
    (min_le_right ..) (fun n _ hn => hx.mem _ (hn.trans (min_le_right ..))) _

theorem tollTotal.fixed_cut (h : tollTotal S W x j D v d) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hg : tollGain S 0 x (fee W id v) j ≤ D*B) (hK : 0 < K)
    (hi : i < K) (hP : 0 < P)
    (hwide : ∀ l ∉ J, l+N ≤ j → ∃ f, l ≤ f ∧ f < l+N ∧ e ≤ x (f+1)-x f)
    (hex : ((tollOverlapFails S W x j K v P e).card:ℝ) + J.card ≤ M) :
    ∑ a ∈ tollFull j K, pinToll S (x a) (x (a+i)) (x (a+K)) (fee W id v) ≤
      (∑ a ∈ tollFull j K, tollAdvance S W x a K N i v) +
        (j*P + ((K+1:ℝ)*(d*|v|) + M*(K*B))) := by
  let A := tollFull j K
  let F := tollOverlapFails S W x j K v P e
  let U := A.filter fun a => a ∈ F ∨ a+i ∈ J
  have hcard : (U.card:ℝ) ≤ M := by
    have hsub : U ⊆ F ∪ J.image (·-i) := by
      intro a ha
      rcases (mem_filter.mp ha).2 with h'|h'
      · exact mem_union_left _ h'
      exact mem_union_right _ (mem_image.mpr ⟨a+i,h',by simp⟩)
    exact (Nat.cast_le.mpr ((card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _)))).trans (by rwa [Nat.cast_add])
  let W₀ a := tollLocal S W x a (a+K) v
  have hcharge : (∑ a ∈ A, if a ∈ F ∨ a+i ∈ J then W₀ a else 0) ≤
      (K+1:ℝ)*(d*|v|) + M*(K*B) := by
    rw [← sum_filter]
    exact (h.sliding hx hs hd hB hg hK (I:=U)
      (fun _ ha => (mem_filter.mp (mem_filter.mp ha).1).2)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard (by positivity)))
  have hsize : (∑ _a ∈ A, P) ≤ j*P := by
    rw [sum_const,nsmul_eq_mul]
    have hc : A.card ≤ j := (card_le_card (filter_subset ..)).trans_eq (card_range j)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hP.le
  refine le_trans ?_ (add_le_add le_rfl (add_le_add hsize hcharge))
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  have hb := (mem_filter.mp ha).2
  split
  · exact (hx.toll_pin_le_advance hs hb hi N W v).trans
      (add_le_add le_rfl (le_add_of_nonneg_left hP.le))
  rename_i hn
  obtain ⟨ha,hj⟩ := not_or.mp hn
  rw [add_zero]
  exact hx.toll_pin_good hs hb hi hP hwide ha hj

theorem tollTotal.cuts (h : tollTotal S W x j D v d) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hg : tollGain S 0 x (fee W id v) j ≤ D*B) (hK : 0 < K) (hP : 0 < P)
    (hwide : ∀ l ∉ J, l+N ≤ j → ∃ f, l ≤ f ∧ f < l+N ∧ e ≤ x (f+1)-x f)
    (hex : ((tollOverlapFails S W x j K v P e).card:ℝ) + J.card ≤ M) :
    tollCuts S W x j K v ≤ N*(K*tollGain S 0 x (fee W id v) j) +
      K*(j*P + ((K+1:ℝ)*(d*|v|) + M*(K*B))) := by
  unfold tollCuts
  rw [sum_comm]
  refine (sum_le_sum fun i hi => h.fixed_cut hx hs hd hB hg hK (mem_range.mp hi)
    hP hwide hex).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hx.toll_full hs W v K) (Nat.cast_nonneg N))
  rw [mul_sum]
  exact sum_le_sum fun a ha => hx.toll_advance_sum hs (mem_filter.mp ha).2 N W v

end OracleCount.GridCone
