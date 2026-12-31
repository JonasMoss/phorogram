module
public import GridCounts.StableTollSelect
public import GridCounts.StableTollTotalProb
import Mathlib.Tactic

/-! # Keep expensive disjoint intervals of positive total length

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the terminal bound to pay for the combined length of all
doubled intervals. Discard those admitting a large local improvement.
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

def tollPatch (S : Set ℝ) (l : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K s p : ℕ) (v C : ℝ) :=
  tollRadius (tollGain S l x (fee W id v)) j K s p C ∧
    tollLocal S W x (s-2*p) (s+2*p) v ≤ C*p/2

def tollPatches (S : Set ℝ) (l : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K : ℕ) (v C M : ℝ) :=
  ∃ (I : Finset ℕ) (s p : ℕ → ℕ),
    tollFamily I (fun i => s i-2*p i) (fun i => s i+2*p i) j ∧
    (∀ i ∈ I, tollPatch S l W x j K (s i) (p i) v C) ∧ M < ∑ i ∈ I, (p i:ℝ)

theorem tollTotal.single (h : tollTotal S W x j D v e)
    (hab : a < b) (hb : b ≤ j) (hl : (↑(b-a):ℝ) ≤ D) :
    tollLocal S W x a b v ≤ e*|v| := by
  have hi : tollFamily {0} (fun _ : ℕ => a) (fun _ => b) j := by simp [tollFamily,hab,hb]
  simpa using h _ _ _ hi (by simpa using hl)

theorem Route.toll_patch_filter {M : ℝ} {I : Finset ℕ} {s p : ℕ → ℕ}
    (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite) (hC : 0 < C)
    (ht : tollTotal S W x j D v e)
    (hg : 4*tollGain S l x (fee W id v) j ≤ C*D)
    (hdis : tollFamily I (fun i => s i-2*p i) (fun i => s i+2*p i) j)
    (hR : ∀ i ∈ I, tollRadius (tollGain S l x (fee W id v)) j K (s i) (p i) C)
    (hb : C*M + 2*(e*|v|) < C*∑ i ∈ I, (p i:ℝ)) :
    tollPatches S l W x j K v C M := by
  let G := tollGain S l x (fee W id v)
  let L i := s i-2*p i
  let U i := s i+2*p i
  have hm (a b) (hab : a ≤ b) (hb : b ≤ j) : G a ≤ G b := hx.toll_gain_mono hs hab hb _
  have h₀ : 0 ≤ G 0 := by
    have hh := (hx.tollPrefix_min hs (P:=∅) (by simp [viaSites]) (Nat.zero_le _) (fee W id v)).2
    rw [tollPrefix_empty] at hh
    exact sub_nonneg.mpr hh
  have hlen : ∑ i ∈ I, (↑(U i-L i):ℝ) ≤ D := by
    apply le_of_mul_le_mul_left _ hC
    refine le_trans ?_ hg
    have hs' : ∑ i ∈ I, (G (U i) - G (L i)) ≤ G j := hdis.sum G hm h₀
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs' (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨_,hl,hr,hd,_⟩ := hR i hi
    have he : U i - L i = 4*p i := by unfold U L; omega
    rw [he,Nat.cast_mul,Nat.cast_ofNat]
    change C*p i < G (s i+p i) - G (s i-p i) at hd
    have h₁ := hm (L i) (s i-p i) (by unfold L; omega) (by omega)
    have h₂ := hm (s i+p i) (U i) (by unfold U; omega) hr
    linarith only [hd,h₁,h₂]
  let P (i : ℕ) := tollLocal S W x (L i) (U i) v ≤ C*p i/2
  have hbad : C*(∑ i ∈ I with ¬ P i, (p i:ℝ)) ≤ 2*(e*|v|) := by
    have hsum := ht (I.filter fun i => ¬P i) L U (hdis.subset (filter_subset ..))
      ((sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun i _ _ => Nat.cast_nonneg (α:=ℝ) (U i-L i))).trans hlen)
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun i hi => by
      have h : C*p i/2 < tollLocal S W x (L i) (U i) v := lt_of_not_ge (mem_filter.mp hi).2
      linarith only [h]
  refine ⟨I.filter P,s,p,hdis.subset (filter_subset ..),
    fun i hi => ⟨hR i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩,?_⟩
  rw [← sum_filter_add_sum_filter_not I P] at hb
  exact lt_of_mul_lt_mul_left (by linarith only [hb,hbad]) hC.le

end OracleCount.GridCone
