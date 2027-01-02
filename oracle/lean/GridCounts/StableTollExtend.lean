module
public import GridCounts.StableTollCover
import Mathlib.Tactic

/-! # Extending the toll intervals at both ends

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Split the saving into two parts according to where the controlling
increment occurs. The part strictly to the right of the interval needs
only one copy of T, as the extra cut can pay for the entire overlap.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {X : Set ℝ} {G T f b : ℝ → ℝ} {l r : ℝ} {A : Finset ℝ}

theorem sum_toll_right (hg : MonotoneOn G X) (ht : MonotoneOn T X)
    (hl : l ∈ X) (hr : r ∈ X) (hlr : l ≤ r)
    (hs : ∀ z ∈ A, z ∈ X ∧ b z ∈ X ∧ l ≤ z ∧ z ≤ b z ∧ b z ≤ r)
    (hd : ∀ z ∈ A, ∀ y ∈ A, z < y → b z ≤ y)
    (hf : ∀ z ∈ A, f z ≤ G (b z) - G z)
    (hc : ∀ z ∈ A, 0 < f z → ∃ d ∈ X, b z ≤ d ∧ d ≤ r ∧
      G d - G (b z) + f z ≤ T d - T (b z)) :
    ∑ z ∈ A, f z ≤ T r - T l := by
  suffices ∀ t ∈ X, l ≤ t → t ≤ r → ∑ z ∈ A, f z ≤ T r - T t + (G t - G l) by
    simpa using this l hl le_rfl hlr
  induction A using Finset.induction_on_min generalizing l with
  | empty =>
    intro t htm hlt htr
    rw [sum_empty]
    exact add_nonneg (sub_nonneg.mpr (ht htm hr htr)) (sub_nonneg.mpr (hg hl htm hlt))
  | @insert z A hz ih =>
    intro t htm hlt htr
    have hza := mem_insert_self z A
    have hmem : ∀ y ∈ A, y ∈ insert z A := fun _ h => mem_insert_of_mem h
    obtain ⟨hx,hb,hlz,hzb,hbr⟩ := hs z hza
    have hi := ih hb hbr (fun y hy => ⟨(hs y (hmem y hy)).1,(hs y (hmem y hy)).2.1,
        hd z hza y (hmem y hy) (hz y hy),(hs y (hmem y hy)).2.2.2⟩)
      (fun y hy w hw => hd y (hmem y hy) w (hmem w hw))
      (fun y hy => hf y (hmem y hy)) (fun y hy => hc y (hmem y hy))
    rw [sum_insert (fun h => lt_irrefl z (hz z h))]
    rcases le_total (b z) t with hbt|htb
    · linarith only [hi t htm hbt htr, hf z hza, hg hl hx hlz]
    rcases le_or_gt (f z) 0 with h₀|h₀
    · linarith only [hi (b z) hb le_rfl hbr,h₀,ht htm hb htb,hg hl htm hlt]
    obtain ⟨d,hd,hbd,hdr,hcov⟩ := hc z hza h₀
    linarith only [hi d hd hbd hdr,hcov,ht htm hb htb,hg hl htm hlt]

theorem sum_toll_extend (hg : MonotoneOn G X) (ht : MonotoneOn T X)
    (ht₀ : ∀ t ∈ X, 0 ≤ T t) (hl : l ∈ X) (hr : r ∈ X) (hlr : l ≤ r)
    (hs : ∀ z ∈ A, z ∈ X ∧ b z ∈ X ∧ l ≤ z ∧ z ≤ b z ∧ b z ≤ r)
    (hd : ∀ z ∈ A, ∀ y ∈ A, z < y → b z ≤ y)
    (hf : ∀ z ∈ A, f z ≤ G (b z) - G z)
    (hc : ∀ z ∈ A, 0 < f z → ∃ a ∈ X, ∃ d ∈ X, a ≤ z ∧ b z ≤ d ∧ d ≤ r ∧
      G z - G a + f z + (G d - G (b z)) ≤ T d - T a) :
    ∑ z ∈ A, f z ≤ 3 * T r := by
  choose! a ha using hc
  let g (z : ℝ) := if z ∈ A ∧ 0 < f z then
    min (f z) (max 0 (T (b z) - T (a z) - (G z - G (a z)))) else 0
  have h₁ : ∑ z ∈ A, g z ≤ 2 * T r := by
    refine sum_toll_cover (b:=b) hg ht ht₀ hr (fun z hz =>
      ⟨(hs z hz).1,(hs z hz).2.1,(hs z hz).2.2.2⟩) hd ?_ ?_
    · intro z hz
      unfold g
      split
      · exact (min_le_left _ _).trans (hf z hz)
      exact sub_nonneg.mpr (hg (hs z hz).1 (hs z hz).2.1 (hs z hz).2.2.2.1)
    intro z hz hpos
    unfold g at hpos ⊢
    split at hpos
    · rename_i h
      rw [ite_eq_left h]
      obtain ⟨ham,d,_,haz,_⟩ := ha z h.1 h.2
      refine ⟨_,ham,haz,?_⟩
      have hp := (lt_min_iff.mp hpos).2
      rw [max_eq_right ((lt_max_iff.mp hp).resolve_left (lt_irrefl _)).le]
      linarith only [min_le_right (f z) (T (b z) - T (a z) - (G z - G (a z)))]
    exact (lt_irrefl _ hpos).elim
  have h₂ : ∑ z ∈ A, (f z - g z) ≤ T r - T l := by
    refine sum_toll_right hg ht hl hr hlr hs hd ?_ ?_
    · intro z hz
      refine (sub_le_self _ ?_).trans (hf z hz)
      unfold g
      split
      · exact le_min (by rename_i h; exact h.2.le) (le_max_left _ _)
      exact le_rfl
    intro z hz hp
    unfold g at hp ⊢
    split at hp
    · rename_i h
      rw [ite_eq_left h]
      obtain ⟨_,d,hd,_,hbd,hdr,hc⟩ := ha z h.1 h.2
      refine ⟨d,hd,hbd,hdr,?_⟩
      rw [min_eq_right ((min_lt_iff.mp (sub_pos.mp hp)).resolve_left (lt_irrefl _)).le]
      linarith only [hc,le_max_right 0 (T (b z) - T (a z) - (G z - G (a z)))]
    rename_i h
    exact (h ⟨hz,by simpa using hp⟩).elim
  rw [sum_sub_distrib] at h₂
  linarith only [h₁,h₂,ht₀ l hl]

end OracleCount.GridCone
