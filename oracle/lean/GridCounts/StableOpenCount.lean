module
public import GridCounts.StableOpenCross
public import GridCounts.StableSeparation
import Mathlib.Tactic

/-! # Counting all crossing bins against one optimum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
An edge touching a marked site can be charged to that site.
There are at most two such charges per site. Away from the sites,
each unresolved crossing pays from the competing edge itself.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {l r h s D γ : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m n : ℕ}

theorem Route.lowSites_le (hx : Route S l r x j) (hy : Route S l r y m) (W : ℝ → ℝ) (h : ℝ) :
    ((lowSites W h x j y m).card:ℝ) ≤
      ((missedKnots x j y m).card:ℝ) - (heightOff W h x j y m).card := by
  have hc := hx.heightOff_sub hy W h
  rw [← Nat.cast_sub (card_le_card hc),← card_sdiff_of_subset hc]
  exact Nat.cast_le.mpr card_image_le

theorem crossSites_le (W : ℝ → ℝ) (h D : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :
    (crossSites W h D x j y m).card ≤ (lowSites W h x j y m).card +
      (lowSites W h y m x j).card + (longBins x j D).card + (longBins x j D).card :=
  (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_image_le)) card_image_le)

theorem Route.crossing_cover (hx : Route S l r x j) (hy : Route S l r y m)
    (hb : BestPath S (fee W id 0) x j) (hf : (S ∩ Icc l r).Finite)
    (hh : 0 < h) (hD : 0 < D) (hs : 0 < s) (hsD : s*D^3 ≤ h^2) :
    crossingBins W x j y m ⊆ longBins y m D ∪ hitBins (crossSites W h D x j y m) y m ∪
      crossBins W s (D^2) x j y m ∪
        (range m).filter fun n => h^2/D ≤ edgeExcess S l (fee W id 0) (y n) (y (n+1)) := by
  intro n hn
  obtain ⟨hn,i,hi,hc⟩ := mem_filter.mp hn
  have hn' := mem_range.mp hn
  by_cases hL : D < y (n+1)-y n
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn,hL⟩)))
  by_cases hN : n ∈ hitBins (crossSites W h D x j y m) y m
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hN))
  have ho {z} (hz : z ∈ crossSites W h D x j y m) (hv : z ∈ Icc (y n) (y (n+1))) : False :=
    hN (mem_filter.mpr ⟨hn,z,hz,hv⟩)
  have h₁ (v) (hv : v ≤ j) (hl : y n < x v) (hr : x v < y (n+1)) :
      h ≤ |W (x v) - splitChord W (x v) (y n) (y (n+1))| := by
    exact le_of_not_ge fun he => ho (mem_union_left _ (mem_union_left _ (mem_union_left _
      (hx.lowSites_mem hy hv hn' hl hr he)))) ⟨hl.le,hr.le⟩
  have h₂ (v) (hv : v ≤ m) (hz : y v ∈ Icc (y n) (y (n+1))) (hl : x i < y v) (hr : y v < x (i+1)) :
      h ≤ |W (y v) - splitChord W (y v) (x i) (x (i+1))| := by
    exact le_of_not_ge fun he => ho (mem_union_left _ (mem_union_left _ (mem_union_right _
      (hy.lowSites_mem hx hv hi hl hr he)))) hz
  have hx' : x i ∈ Icc (y n) (y (n+1)) ∨ x (i+1) ∈ Icc (y n) (y (n+1)) → x (i+1) - x i ≤ D := by
    intro h'
    by_contra! hlt
    have hi' : i ∈ longBins x j D := mem_filter.mpr ⟨mem_range.mpr hi,hlt⟩
    rcases h' with h'|h'
    · exact ho (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,hi',rfl⟩))) h'
    exact ho (mem_union_right _ (mem_image.mpr ⟨i,hi',rfl⟩)) h'
  have hg := hc.charge hf (hx.left ▸ hx.mem 0 (Nat.zero_le _)) (hx.site hi.le) (hx.site hi)
    (hy.site hn'.le) (hy.site hn') hh hD hs hsD hx' (not_lt.mp hL)
    (by rintro z (rfl|rfl); exact h₁ i hi.le; exact h₁ (i+1) hi)
    (by
      rintro z (rfl|rfl)
      · exact h₂ n hn'.le ⟨le_rfl,(hy.inc _ hn').le⟩
      · exact h₂ (n+1) hn' ⟨(hy.inc _ hn').le,le_rfl⟩)
  rw [hx.edgeExcess_zero hf hb hi,zero_add] at hg
  rcases hg with hg|hg
  · exact mem_union_left _ (mem_union_right _ (mem_crossBins.mpr ⟨hn',i,hi,hg⟩))
  exact mem_union_right _ (mem_filter.mpr ⟨hn,hg⟩)

theorem turnNear.crossing_count (hy : turnNear S l r γ W y m) (hx : Route S l r x j)
    (hb : BestPath S (fee W id 0) x j) (hf : (S ∩ Icc l r).Finite)
    (hh : 0 < h) (hD : 0 < D) (hs : 0 < s) (hsD : s*D^3 ≤ h^2) :
    ((crossingBins W x j y m).card:ℝ) ≤ (longBins y m D).card +
      2*((crossSites W h D x j y m).card:ℝ) +
      (crossBins W s (D^2) x j y m).card + γ/(h^2/D) := by
  let T := (range m).filter fun n => h^2/D ≤ edgeExcess S l (fee W id 0) (y n) (y (n+1))
  have h₁ : (T.card:ℝ) ≤ γ/(h^2/D) := by
    rw [le_div_iff₀ (by positivity),← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum fun n hn => (mem_filter.mp hn).2).trans ?_
    exact (hy.1.edgeExcess_bound hf _ (I := T)
      (fun n hn => mem_range.mp (mem_filter.mp hn).1)).trans (sub_le_iff_le_add'.mpr hy.2)
  have hn := hy.1.hitBins_le (crossSites W h D x j y m)
  have h₃ := (card_le_card (hx.crossing_cover hy.1 hb hf hh hD hs hsD)).trans
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add le_rfl hn)) le_rfl)) le_rfl))
  refine le_trans ?_ (add_le_add le_rfl h₁)
  exact_mod_cast h₃

end OracleCount.GridCone
