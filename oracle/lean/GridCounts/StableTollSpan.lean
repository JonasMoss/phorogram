module
public import GridCounts.StableTollExtend
public import GridCounts.StableTollSum
import Mathlib.Tactic

/-! # Moving both the forced knot and the prefix endpoint

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Allow a larger interval [a,d] around [z,b] whenever no coarse site is
strictly inside [a,d]. The candidate [z,b] is always included.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def tollSpans (P : Finset ℝ) (x : ℕ → ℝ) (j : ℕ) (z b : ℝ) :=
  let X := (range (j+1)).image x
  (X ×ˢ X).filter fun e => e.1 ≤ z ∧ b ≤ e.2 ∧ ∀ p ∈ P, p ≤ e.1 ∨ e.2 ≤ p

def tollSpan (S : Set ℝ) (l : ℝ) (P : Finset ℝ) (x : ℕ → ℝ) (j : ℕ)
    (F : ℝ → ℝ → ℝ) (z b : ℝ) :=
  (insert (pinToll S l z b F)
    ((tollSpans P x j z b).image (fun e => pinToll S l e.1 e.2 F))).min' (insert_nonempty _ _)

variable {S : Set ℝ} {l r a d z b : ℝ} {P A : Finset ℝ} {x : ℕ → ℝ} {j : ℕ}
  {F : ℝ → ℝ → ℝ}

theorem tollSpan_le : tollSpan S l P x j F z b ≤ pinToll S l z b F :=
  min'_le _ _ (mem_insert_self _ _)

theorem tollSpan_le_return (ha : UsesSite x j a) (hd : UsesSite x j d) (haz : a ≤ z)
    (hbd : b ≤ d) (hg : ∀ p ∈ P, p ≤ a ∨ d ≤ p) :
    tollSpan S l P x j F z b ≤ pinToll S l a d F := by
  have hm {s : ℝ} (h : UsesSite x j s) : s ∈ (range (j+1)).image x := by
    obtain ⟨i,hi,rfl⟩ := h
    exact mem_image_of_mem x (mem_range.mpr (Nat.lt_succ_of_le hi))
  have he : (a,d) ∈ tollSpans P x j z b :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hm ha,hm hd⟩,haz,hbd,hg⟩
  exact min'_le _ _ (mem_insert_of_mem
    (mem_image_of_mem (fun e : ℝ × ℝ => pinToll S l e.1 e.2 F) he))

theorem tollSpan_witness (h : tollSpan S l P x j F z b < pinToll S l z b F) :
    ∃ a d, UsesSite x j a ∧ UsesSite x j d ∧ a ≤ z ∧ b ≤ d ∧
      (∀ p ∈ P, p ≤ a ∨ d ≤ p) ∧ pinToll S l a d F = tollSpan S l P x j F z b := by
  have hm : tollSpan S l P x j F z b ∈ insert (pinToll S l z b F)
      ((tollSpans P x j z b).image (fun e => pinToll S l e.1 e.2 F)) := min'_mem _ _
  obtain ⟨⟨a,d⟩,ha,he⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left h.ne)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_filter.mp ha
  have hx {s : ℝ} (hs : s ∈ (range (j+1)).image x) : UsesSite x j s := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),rfl⟩
  exact ⟨a,d,hx (mem_product.mp h₁).1,hx (mem_product.mp h₁).2,h₂,h₃,h₄,he⟩

theorem tollSpan_le_floor (hb : UsesSite x j b) :
    tollSpan S l P x j F z b ≤ tollFloor S l P x j F z b := by
  rcases lt_or_ge (tollFloor S l P x j F z b) (pinToll S l z b F) with h|h
  · obtain ⟨a,ha,haz,hg,he⟩ := tollFloor_witness h
    exact (tollSpan_le_return ha hb haz le_rfl hg).trans_eq he
  exact tollSpan_le.trans h

theorem Route.tollSpan_nonneg (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hz : UsesSite x j z) (hb : UsesSite x j b) (hzb : z ≤ b)
    (P : Finset ℝ) (F : ℝ → ℝ → ℝ) : 0 ≤ tollSpan S l P x j F z b := by
  rcases lt_or_ge (tollSpan S l P x j F z b) (pinToll S l z b F) with h|h
  · obtain ⟨a,d,ha,hd,haz,hbd,_,he⟩ := tollSpan_witness h
    exact ((hx.tollFloor_nonneg hs ha hd (haz.trans (hzb.trans hbd)) P F).trans
      tollFloor_le).trans_eq he
  exact ((hx.tollFloor_nonneg hs hz hb hzb P F).trans tollFloor_le).trans h

theorem Route.toll_span_sum (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hp : viaSites P x j) (ha : viaSites A x j) (F : ℝ → ℝ → ℝ) :
    (∑ z ∈ A, (pinToll S l z (pinNext A r z) F - tollSpan S l P x j F z (pinNext A r z))) ≤
      3 * (pathCost F x 0 j - tollPrefix S l P F r) := by
  have hr : UsesSite x j r := ⟨j,le_rfl,hx.right⟩
  have he : tollSaving S l P x j F r = pathCost F x 0 j - tollPrefix S l P F r := by
    simpa only [hx.right] using (hx.tollSaving_at (P:=P) (F:=F) le_rfl)
  have hm (z) (h : z ∈ A) : UsesSite x j (pinNext A r z) ∧ z ≤ pinNext A r z := by
    rcases pinNext_mem A r z with h₁|⟨h₁,h₂⟩
    · rw [h₁]
      obtain ⟨i,hi,rfl⟩ := ha z h
      exact ⟨hr,(hx.site hi).2.2⟩
    exact ⟨ha _ h₁,h₂.le⟩
  rw [← he]
  refine sum_toll_extend (b:=pinNext A r)
    (hx.tollSaving_mono hs (P:=∅) (by simp [viaSites]) F)
    (hx.tollSaving_mono hs hp F) ?_ ⟨0,Nat.zero_le _,hx.left⟩ hr ((hx.site le_rfl).2.1.trans_eq hx.right)
    (fun z h => ⟨ha z h,(hm z h).1,by obtain ⟨i,hi,rfl⟩ := ha z h; exact (hx.site hi).2.1,
      (hm z h).2,pinNext_le (.inl rfl)⟩)
    (fun _ _ _ hy hlt => pinNext_le (.inr ⟨hy,hlt⟩)) ?_ ?_
  · rintro _ ⟨i,hi,rfl⟩
    rw [hx.tollSaving_at hi]
    exact sub_nonneg.mpr (hx.tollPrefix_min hs hp hi F).2
  · intro z h
    obtain ⟨hb,hzb⟩ := hm z h
    exact (sub_le_self _ (hx.tollSpan_nonneg hs (ha z h) hb hzb P F)).trans
      (hx.tollSaving_free hs (ha z h) hb hzb F)
  · intro z h hd
    obtain ⟨a,d,ha',hd,haz,hbd,hgap,heq⟩ := tollSpan_witness (sub_pos.mp hd)
    refine ⟨a,ha',d,hd,haz,hbd,?_,?_⟩
    · obtain ⟨i,hi,rfl⟩ := hd
      exact (hx.site hi).2.2
    obtain ⟨hb,hzb⟩ := hm z h
    have hext := hx.tollPrefix_extend hs hp ha' hd (haz.trans (hzb.trans hbd)) hgap F
    have hfree := hx.tollSaving_free hs (ha z h) hb hzb F
    rw [← heq]
    simp only [tollSaving,tollPrefix_empty,pinToll] at hfree ⊢
    linarith only [hext,hfree]

end OracleCount.GridCone
