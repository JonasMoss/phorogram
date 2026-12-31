module
public import GridCounts.StableTollCoreCriterion
public import GridCounts.StableTollMixture
import Mathlib.Tactic

/-! # Charging the exceptional lengths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The full gain controls the cost at each exceptional length after
dividing by its squared length. This bound is independent of length.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v h u M B ε q R η : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N n : ℕ} {I : Finset ℕ} {g : ℕ → ℝ}

/-- Index i denotes length i+1. The weights multiply normalized costs. -/
def tollWeighted (j : ℕ) (F : ℕ → ℕ → ℝ) (I : Finset ℕ) (g : ℕ → ℝ) :=
  ∑ i ∈ I, g i * (tollCore j F (i+1)/(i+1:ℝ)^2)

theorem Route.toll_core_bound (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (W : ℝ → ℝ) (v : ℝ) (s : ℕ) :
    tollCore j (tollData S W x v) s ≤ tollGain S 0 x (fee W id v) j * s^2 := by
  let G := tollGain S 0 x (fee W id v) j
  calc
    _ ≤ ∑ a ∈ tollFull j s, ∑ _i ∈ range s, tollLocal S W x a (a+s) v := by
      refine sum_le_sum fun a ha => sum_le_sum fun i hi => ?_
      have hb := (mem_filter.mp ha).2
      have hi' : a+i ≤ a+s := Nat.add_le_add_left (mem_range.mp hi).le _
      exact (sub_le_self _ (hx.toll_data_nonneg hs hi' hb W v)).trans
        (sub_le_self _ (hx.toll_data_nonneg hs (Nat.le_add_right ..) (hi'.trans hb) W v))
    _ = s * ∑ a ∈ tollFull j s, tollLocal S W x a (a+s) v := by
      simp_rw [sum_const,card_range,nsmul_eq_mul,mul_sum]
    _ ≤ s * (s * G) := mul_le_mul_of_nonneg_left (hx.toll_full hs W v s) (Nat.cast_nonneg s)
    _ = _ := by unfold G; ring

theorem Route.toll_weighted (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (hB : 0 < B) (hh : 0 < h) (hu : 0 < u) (hε : 0 < ε)
    (hg : ∀ i ∈ I, 0 ≤ g i) (hm : ∑ i ∈ I, g i ≤ M)
    (hc : tollGain S 0 x (fee W id v) j ≤ B*(2*h)*u)
    (P : ℕ → Prop) (hp : ∑ i ∈ I, (if P i then 0 else g i) ≤ ε/(4*B)*M)
    (ht : ∀ i ∈ I, P i → tollCuts S W x j (i+1) v ≤ ε/2*h*u*(i+1:ℝ)^2) :
    tollWeighted j (tollData S W x v) I g ≤ ε*M*h*u := by
  calc
    _ ≤ ∑ i ∈ I, (g i * (ε/2*h*u) + (if P i then 0 else g i) * (B*(2*h)*u)) := by
      refine sum_le_sum fun i hi => ?_
      split
      · rename_i h'
        rw [zero_mul,add_zero,hx.toll_core_eq hs W v]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (ht i hi h')) (hg i hi)
      refine le_add_of_nonneg_of_le (mul_nonneg (hg i hi) (by positivity)) ?_
      refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr ?_) (hg i hi)
      have h₁ := hx.toll_core_bound hs W v (i+1)
      rw [Nat.cast_add,Nat.cast_one] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    _ ≤ M*(ε/2*h*u) + ε/(4*B)*M*(B*(2*h)*u) := by
      rw [sum_add_distrib,← sum_mul,← sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hm (by positivity))
        (mul_le_mul_of_nonneg_right hp (by positivity))
    _ = _ := by field_simp; ring

end OracleCount.GridCone
