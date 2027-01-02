module
public import GridCounts.StableTollInterior
import Mathlib.Tactic

/-! # Measuring concentrated savings by block increments

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Trim gain near the left end and after an assigned cut. An upper
bound on any group of block increments uses just its two outer ends.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {G : ℕ → ℝ} {j K i a b d m n : ℕ} {C : ℝ}
variable {S : Set ℝ} {l r v H D e : ℝ} {x : ℕ → ℝ} {W : ℝ → ℝ}

def tollRise (G : ℕ → ℝ) (j K i : ℕ) :=
  G (tollBlock j K (i+1)) - G (tollBlock j K i)

def tollHeavy (G : ℕ → ℝ) (j K d a : ℕ) (C : ℝ) :=
  (range (j/K)).filter fun i => d < tollBlock j K (i+1) ∧ tollBlock j K i < a ∧
    C*K < tollRise G j K i

theorem tollRise.sum {I : Finset ℕ}
    (hm : ∀ a b, a ≤ b → b ≤ j → G a ≤ G b)
    (hI : I ⊆ range (j/K)) (hab : a ≤ b) (hb : b ≤ j)
    (hi : ∀ i ∈ I, a ≤ tollBlock j K i ∧ tollBlock j K (i+1) ≤ b) :
    ∑ i ∈ I, tollRise G j K i ≤ G b - G a := by
  let B := tollBlock j K
  let F (i : ℕ) := min (G b) (max (G a) (G (B i)))
  have hf : ∀ i, F i ≤ F (i+1) := by
    intro i
    have he := hm (B i) (B (i+1)) (by unfold B tollBlock; gcongr; omega) (min_le_right ..)
    exact min_le_min le_rfl (max_le_max le_rfl he)
  calc
    _ = ∑ i ∈ I, (F (i+1)-F i) := by
      refine sum_congr rfl fun i h => ?_
      have hs : B i ≤ B (i+1) := by unfold B tollBlock; gcongr; omega
      obtain ⟨hl,hr⟩ := hi i h
      have hd (k : ℕ) (hl : a ≤ B k) (hr : B k ≤ b) : F k = G (B k) := by
        unfold F
        rw [max_eq_right (hm _ _ hl (hr.trans hb)),min_eq_right (hm _ _ hr hb)]
      rw [hd i hl (hs.trans hr),hd (i+1) (hl.trans hs) hr]
      rfl
    _ ≤ ∑ i ∈ range (j/K), (F (i+1)-F i) :=
      sum_le_sum_of_subset_of_nonneg hI (fun i _ _ => sub_nonneg.mpr (hf i))
    _ ≤ _ := by
      rw [sum_range_sub]
      exact sub_le_sub (min_le_left ..) (le_min (hm _ _ hab hb) (le_max_left ..))

theorem Route.toll_heavy (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hK : 0 < K) (hC : 0 ≤ C) (ha : a ≤ j) (hd : d ≤ j) (W : ℝ → ℝ) (v : ℝ) :
    let G := tollGain S l x (fee W id v)
    G a ≤ (G j - tollBarrierTail S l W x j K v (C*K)) + G d +
      ∑ i ∈ tollHeavy G j K d a C, tollRise G j K i := by
  intro G
  let B := tollBlock j K
  let F (i : ℕ) := min (G (B i)) (G d) + max (G (B i)) (G a)
  have hm (p q : ℕ) (h : p ≤ q) (h' : q ≤ j) : G p ≤ G q := hx.toll_gain_mono hs h h' _
  have h₀ (k : ℕ) (hk : k ≤ j) : 0 ≤ G k := by
    have hh := (hx.tollPrefix_min hs (P:=∅) (by simp [viaSites]) hk (fee W id v)).2
    rw [tollPrefix_empty] at hh
    exact sub_nonneg.mpr hh
  have hfull : B (j/K) = j := min_eq_right ((Nat.lt_mul_div_succ j hK).le.trans_eq (Nat.mul_comm _ _))
  have hF : F (j/K) - F 0 ≤ G d + G j - G a := by
    unfold F
    rw [hfull,max_eq_left (hm _ _ ha le_rfl)]
    exact sub_le_sub (add_le_add_left (min_le_right ..) _)
      ((le_add_of_nonneg_left (le_min (h₀ _ (min_le_right ..)) (h₀ _ hd))).trans' (le_max_right ..))
  have hh : tollBarrierTail S l W x j K v (C*K) -
      ∑ i ∈ tollHeavy G j K d a C, tollRise G j K i ≤ F (j/K) - F 0 := by
    unfold tollBarrierTail tollHeavy
    rw [sum_filter,← sum_sub_distrib,← sum_range_sub F]
    refine sum_le_sum fun i hi => ?_
    have hstep : B i ≤ B (i+1) := by unfold B tollBlock; gcongr; omega
    have ht := hm _ _ hstep (min_le_right ..)
    have hmin := min_le_min ht (le_refl (G d))
    have hmax := max_le_max ht (le_refl (G a))
    have hf : 0 ≤ F (i+1)-F i := sub_nonneg.mpr (add_le_add hmin hmax)
    have hb : i*K ≤ B (i+2) := by
      refine le_min (by gcongr; omega) ?_
      exact (Nat.mul_le_mul_right K i.le_succ).trans (tollBlock.start hi hK)
    have he : tollBarrier S l W x j K i v ≤ tollRise G j K i :=
      sub_le_self _ (sub_nonneg.mpr (hx.slide_segment_part hs hb
        (min_le_right ..) (fun n _ hn => hx.mem _ (hn.trans (min_le_right ..))) _))
    have hle : max 0 (tollBarrier S l W x j K i v - C*K) ≤ G (B (i+1)) - G (B i) :=
      max_le (sub_nonneg.mpr ht) ((sub_le_self _ (by positivity)).trans he)
    split
    · exact (sub_nonpos.mpr hle).trans hf
    rename_i hn
    rw [sub_zero]
    rcases le_or_gt (B (i+1)) d with hl|hl
    · have h₁ := hm _ _ hl hd
      unfold F
      rw [min_eq_left h₁,min_eq_left (ht.trans h₁)]
      linarith only [hle,hmax]
    rcases le_or_gt a (B i) with hr|hr
    · have h₁ := hm _ _ hr (min_le_right ..)
      unfold F
      rw [max_eq_left h₁,max_eq_left (h₁.trans ht)]
      linarith only [hle,hmin]
    exact max_le hf ((sub_nonpos.mpr (he.trans (le_of_not_gt fun h => hn ⟨hl,hr,h⟩))).trans hf)
  linarith only [hh,hF]

end OracleCount.GridCone
