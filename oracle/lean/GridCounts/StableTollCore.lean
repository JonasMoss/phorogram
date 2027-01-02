module
public import GridCounts.StableTollBandCriterion
import Mathlib.Tactic

/-! # Full sliding intervals versus clamped intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A window running past either endpoint incurs only a cost that also
occurs inside the first or the last N knots.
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
variable {R u t h ε q ρ η μ c L : ℝ}
variable {f : ℕ → ℕ} {s : ℕ}

def tollPart (F : ℕ → ℕ → ℝ) (a i b : ℕ) := F a b - F a i - F i b

def tollCore (j : ℕ) (F : ℕ → ℕ → ℝ) (s : ℕ) :=
  ∑ a ∈ tollFull j s, ∑ i ∈ range s, tollPart F a (a+i) (a+s)

def tollCapped (F : ℕ → ℕ → ℝ) (f : ℕ → ℕ) (a b : ℕ) := F (f a) (f b)

theorem Route.toll_core_eq (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (W : ℝ → ℝ) (v : ℝ) (s : ℕ) :
    tollCore j (tollData S W x v) s = tollCuts S W x j s v := by
  refine sum_congr rfl fun a ha => sum_congr rfl fun i hi => ?_
  exact (hx.toll_pin_sum hs (mem_filter.mp ha).2 (mem_range.mp hi) W v).symm

theorem tollCore.eq (F : ℕ → ℕ → ℝ) (j N s : ℕ) :
    let p := tollPad j N
    tollCore j F s = ∑ i ∈ range s, ∑ a ∈ range (N+j),
      if N ≤ a ∧ a+s ≤ N+j then tollPart F (p a) (p (a+i)) (p (a+s)) else 0 := by
  intro p
  unfold tollCore tollFull
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [sum_filter,sum_range_add]
  symm
  rw [sum_eq_zero (s:=range N) (by
    intro a ha
    rw [ite_eq_right (by have := mem_range.mp ha; omega)]),zero_add]
  refine sum_congr rfl fun a ha => ?_
  have ha' := mem_range.mp ha
  by_cases h : a+s ≤ j
  · rw [ite_eq_left (by omega),ite_eq_left h]
    unfold p tollPad
    rw [min_eq_left (by omega : N+a-N ≤ j),min_eq_left (by omega : N+a+i-N ≤ j),
      min_eq_left (by omega : N+a+s-N ≤ j),show N+a-N = a by omega,
      show N+a+i-N = a+i by omega,show N+a+s-N = a+s by omega]
  rw [ite_eq_right (by omega),ite_eq_right h]

theorem tollCore.compare
    (hf : ∀ a i b, a ≤ i → i ≤ b → b ≤ j → 0 ≤ tollPart F a i b) (hs : s ≤ N) :
    let L := tollCapped F (fun a => min a N)
    let R := tollCapped F (fun a => max a (j-N))
    tollCore j F s ≤ tollSplits j N F s ∧
      tollSplits j N F s ≤ tollCore j F s + tollSplits j N L s + tollSplits j N R s := by
  intro L R
  let p := tollPad j N
  let Z (G : ℕ → ℕ → ℝ) i a := tollPart G (p a) (p (a+i)) (p (a+s))
  have hn (i) (hi : i ∈ range s) (a : ℕ) :
      0 ≤ Z F i a ∧ 0 ≤ Z L i a ∧ 0 ≤ Z R i a := by
    have h₁ : p a ≤ p (a+i) := tollPad.mono j N (Nat.le_add_right ..)
    have h₂ : p (a+i) ≤ p (a+s) := tollPad.mono j N (Nat.add_le_add_left (mem_range.mp hi).le a)
    have h₃ : p (a+s) ≤ j := min_le_right ..
    exact ⟨hf _ _ _ h₁ h₂ h₃,hf _ _ _ (min_le_min h₁ (le_refl N))
      (min_le_min h₂ le_rfl) ((min_le_left ..).trans h₃),
      hf _ _ _ (max_le_max h₁ (le_refl (j-N))) (max_le_max h₂ le_rfl) (max_le h₃ (Nat.sub_le ..))⟩
  let core i a := if N ≤ a ∧ a+s ≤ N+j then Z F i a else 0
  rw [tollCore.eq F j N s]
  constructor
  · refine sum_le_sum fun i hi => sum_le_sum fun a _ => ?_
    change core i a ≤ Z F i a
    unfold core
    split
    · exact le_rfl
    exact (hn i hi a).1
  simp only [tollSplits]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  change Z F i a ≤ core i a + Z L i a + Z R i a
  obtain ⟨_,hl,hr⟩ := hn i hi a
  have hi' := mem_range.mp hi
  unfold core
  split
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hl) hr
  rename_i h
  rw [zero_add]
  by_cases hN : a < N
  · refine le_add_of_le_of_nonneg (le_of_eq ?_) hr
    simp only [Z,L,tollCapped,tollPart]
    have HP (b : ℕ) (hb : b ≤ a+s) : min (p b) N = p b := by
      unfold p tollPad
      omega
    rw [HP a (by omega),HP (a+i) (by omega),HP _ le_rfl]
  refine le_add_of_nonneg_of_le hl (le_of_eq ?_)
  simp only [Z,R,tollCapped,tollPart]
  have HP (b : ℕ) (hb : a ≤ b) : max (p b) (j-N) = p b := by
    unfold p tollPad
    omega
  rw [HP a le_rfl,HP (a+i) (by omega),HP _ (by omega)]

end OracleCount.GridCone
