module
public import GridCounts.StableTollFloor
import Mathlib.Tactic

/-! # A uniform bound on the total decrease of the tolls

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Charge the decrease at each site to the saving between the minimizing
return and the next site. The free saving already spent before the site
can be subtracted, so overlapping returns cost at most a factor of two.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r z b : ℝ} {P A : Finset ℝ} {x : ℕ → ℝ} {j : ℕ}

theorem Route.tollFloor_nonneg (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hz : UsesSite x j z) (hb : UsesSite x j b) (hzb : z ≤ b)
    (P : Finset ℝ) (F : ℝ → ℝ → ℝ) : 0 ≤ tollFloor S l P x j F z b := by
  have h₀ (a) (ha : UsesSite x j a) (haz : a ≤ z) : 0 ≤ pinToll S l a b F := by
    obtain ⟨i,hi,rfl⟩ := ha
    obtain ⟨k,hk,rfl⟩ := hb
    have hl : l ∈ S := hx.left ▸ hx.mem _ (Nat.zero_le _)
    exact sub_nonneg.mpr (segmentValue_triangle (hs.subset (Set.inter_subset_inter_right _
      (Set.Icc_subset_Icc le_rfl (hx.site hk).2.2))) hl (hx.mem k hk)
        ⟨hx.mem i hi,(hx.site hi).2.1,haz.trans hzb⟩ F)
  rcases lt_or_ge (tollFloor S l P x j F z b) (pinToll S l z b F) with h|h
  · obtain ⟨a,ha,haz,_,he⟩ := tollFloor_witness h
    exact (h₀ a ha haz).trans_eq he
  exact (h₀ z hz le_rfl).trans h

theorem Route.toll_drop_sum (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hp : viaSites P x j) (ha : viaSites A x j) (F : ℝ → ℝ → ℝ) :
    (∑ z ∈ A, (pinToll S l z (pinNext A r z) F - tollFloor S l P x j F z (pinNext A r z))) ≤
      2 * (pathCost F x 0 j - tollPrefix S l P F r) := by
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
  refine sum_toll_cover (b:=pinNext A r)
    (hx.tollSaving_mono hs (P:=∅) (by simp [viaSites]) F)
    (hx.tollSaving_mono hs hp F) ?_ hr
    (fun z h => ⟨ha z h,(hm z h).1,(hm z h).2,pinNext_le (.inl rfl)⟩)
    (fun _ _ _ hy hlt => pinNext_le (.inr ⟨hy,hlt⟩)) ?_ ?_
  · rintro _ ⟨i,hi,rfl⟩
    rw [hx.tollSaving_at hi]
    exact sub_nonneg.mpr (hx.tollPrefix_min hs hp hi F).2
  · intro z h
    obtain ⟨hb,hzb⟩ := hm z h
    exact (sub_le_self _ (hx.tollFloor_nonneg hs (ha z h) hb hzb P F)).trans
      (hx.tollSaving_free hs (ha z h) hb hzb F)
  · intro z h hd
    obtain ⟨a,ha',haz,hgap,heq⟩ := tollFloor_witness (sub_pos.mp hd)
    refine ⟨a,ha',haz,?_⟩
    obtain ⟨hb,hzb⟩ := hm z h
    have hext := hx.tollPrefix_extend hs hp ha' hb (haz.trans hzb) hgap F
    have hfree := hx.tollSaving_free hs (ha z h) hb hzb F
    rw [← heq]
    simp only [tollSaving,tollPrefix_empty,pinToll] at hfree ⊢
    linarith only [hext,hfree]

end OracleCount.GridCone
