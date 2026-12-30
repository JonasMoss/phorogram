module
public import GridCounts.StableTollPatchPair
import Mathlib.Tactic

/-! # Choose the last maximizer of adjusted savings

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
This horizon is common to every start up to the chosen endpoint.
Suppressing competitors at other endpoints cannot move the maximizer.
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
variable {p s : ℕ} {y : ℕ → ℝ}

/-- Last maximizer of the prefix savings after subtracting a fixed
charge per reference edge. -/
def tollPeak (G : ℕ → ℝ) (j : ℕ) (c : ℝ) (i b : ℕ) :=
  i ≤ b ∧ b ≤ j ∧ ∀ k, i ≤ k → k ≤ j →
    G k - c*k ≤ G b - c*b ∧ (b < k → G k - c*k < G b - c*b)

theorem tollPeak.exists (G : ℕ → ℝ) (c : ℝ) (hi : i ≤ j) :
    ∃ b, tollPeak G j c i b := by
  let F (a : ℕ) := G a - c*a
  let I := Finset.Icc i j
  obtain ⟨a,ha,hm⟩ := exists_max_image I F (show I.Nonempty from ⟨i,mem_Icc.mpr ⟨le_rfl,hi⟩⟩)
  let T := I.filter fun k => F a ≤ F k
  have hn : T.Nonempty := ⟨a,mem_filter.mpr ⟨ha,le_rfl⟩⟩
  let b := T.max' hn
  obtain ⟨hb,hb'⟩ := mem_filter.mp (show b ∈ T from max'_mem T hn)
  obtain ⟨hi',hj'⟩ := mem_Icc.mp hb
  refine ⟨b,hi',hj',?_⟩
  intro k hl hr
  have hk : k ∈ I := mem_Icc.mpr ⟨hl,hr⟩
  refine ⟨(hm k hk).trans hb',?_⟩
  exact fun h => lt_of_not_ge fun he =>
    h.not_ge (le_max' T k (mem_filter.mpr ⟨hk,hb'.trans he⟩))

theorem tollPeak.eq {c : ℝ} (h : tollPeak G j c i a) (h' : tollPeak G j c i b) : a = b := by
  obtain ⟨h₁,h₂⟩ := h.2.2 b h'.1 h'.2.1
  obtain ⟨h₃,h₄⟩ := h'.2.2 a h.1 h.2.1
  exact le_antisymm (le_of_not_gt fun h => (h₄ h).not_ge h₁)
    (le_of_not_gt fun h => (h₂ h).not_ge h₃)

theorem tollPeak.later {c : ℝ} (h : tollPeak G j c i b) (ha : i ≤ a) (hab : a ≤ b) :
    tollPeak G j c a b :=
  ⟨hab,h.2.1,fun k hk => h.2.2 k (ha.trans hk)⟩

theorem tollPeak.restrict {c : ℝ} {F : ℕ → ℝ} (h : tollPeak G j c i b)
    (hle : ∀ k, i ≤ k → k ≤ j → F k ≤ G k) (he : F b = G b) :
    tollPeak F j c i b := by
  refine ⟨h.1,h.2.1,?_⟩
  intro k hl hr
  obtain ⟨h₁,h₂⟩ := h.2.2 k hl hr
  rw [he]
  exact ⟨(sub_le_sub (hle _ hl hr) le_rfl).trans h₁,
    fun h => (sub_le_sub (hle _ hl hr) le_rfl).trans_lt (h₂ h)⟩

theorem tollPeak.family {I : Finset ℕ} {f : ℕ → ℕ} {c : ℝ}
    (hi : ∀ b ∈ I, f b < b ∧ tollPeak G j c (f b) b) :
    tollFamily I f id j := by
  have hlt {a b} (ha : a ∈ I) (hb : b ∈ I) (h : a < b) : a < f b := by
    have h₁ := (hi a ha).2
    have h₂ := (hi b hb).2
    by_contra! hn
    exact h.ne ((h₁.later h₁.1 le_rfl).eq (h₂.later hn h.le))
  refine ⟨fun b hb => ⟨(hi b hb).1,(hi b hb).2.2.1⟩,?_⟩
  intro a ha b hb hn
  exact (lt_or_gt_of_ne hn).imp (hlt ha hb) (hlt hb ha)

def tollStrong (G : ℕ → ℝ) (j K : ℕ) (C : ℝ) :=
  (range j).filter fun i => ∃ b, tollPeak G j (C/8) i b ∧ i < b ∧
    C/8*↑(b-i) + C*K/2 < G b - G i

theorem tollPatch.strong (h : tollPatch S l W x j K s p v C)
    (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite) (hC : 0 < C) (hK : 0 < K)
    (hi : s-2*p ≤ i) (hi' : i ≤ s-p) :
    i ∈ tollStrong (tollGain S l x (fee W id v)) j K C := by
  let G := tollGain S l x (fee W id v)
  obtain ⟨⟨hk,hl,hr,hg,_⟩,_⟩ := h
  obtain ⟨b,hb⟩ := tollPeak.exists G (C/8) (show i ≤ j by omega)
  have hm : G i ≤ G (s-p) := hx.toll_gain_mono hs hi' (by omega) _
  have h₁ := (hb.2.2 (s+p) (by omega) (by omega)).1
  rw [Nat.cast_add] at h₁
  have h₂ : (s:ℝ) ≤ i+2*p := by exact_mod_cast (show s ≤ i+2*p by omega)
  have hb' := hb.1
  have he : C/8*↑(b-i) + C*K/2 < G b - G i := by
    rw [Nat.cast_sub hb']
    change C*p < G (s+p) - G (s-p) at hg
    linarith only [hm,hg,h₁,mul_le_mul_of_nonneg_left h₂ hC.le,
      mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hk) hC.le,
      mul_pos hC (Nat.cast_pos (α:=ℝ) |>.mpr (hK.trans_le hk))]
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),b,hb,?_,he⟩
  exact lt_of_le_of_ne hb' fun h => by
    rw [h,sub_self] at he
    exact he.not_ge (by simp; positivity)

end OracleCount.GridCone
