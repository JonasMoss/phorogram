module

public import StringTree.Tree
public import TautString.Tube
import Mathlib.Tactic

/-! # The tree of a sample is finite

`up_exists`: for S(x) = share of the observations below x there is a full tree on every bin, with
finitely many cuts, and it takes the leftmost lowest point each time. `down_exists` is the same for
minus the share of the observations up to x, which is the case of a decreasing density. -/

open Set
@[expose] public section
namespace OracleCount.StringTree
open TautString

variable {S : ℝ → ℝ} {a c x y : ℝ} {n : ℕ}

/-- If lowest points can be found in a finite set P, there is a full tree with cuts in P. -/
theorem full_exists (P : Finset ℝ) (hP : ∀ a c, a < c → ¬ Done S a c → ∀ y ∈ Icc a c,
    ∃ z ∈ Icc a c, (z = a ∨ z = c ∨ z ∈ P) ∧ S z - chord S a c z ≤ S y - chord S a c y ∧
      (z ≤ y ∨ S z - chord S a c z < S y - chord S a c y)) (h : a < c) :
    ∃ cs, Tree (FirstLowest S) (Done S) a cs c := by
  classical
  induction hN : (P.filter fun z => z ∈ Ioo a c).card using Nat.strong_induction_on
    generalizing a c with
  | _ N ih =>
  by_cases hd : Done S a c
  · exact ⟨[], .leaf h hd⟩
  let g : ℝ → ℝ := fun z => S z - chord S a c z
  let M : Finset ℝ := (insert a (insert c P)).filter fun z => z ∈ Icc a c
  have hM {z : ℝ} (hz : z ∈ Icc a c) (hz' : z = a ∨ z = c ∨ z ∈ P) : z ∈ M := by
    simp only [M, Finset.mem_filter, Finset.mem_insert]; exact ⟨hz', hz⟩
  obtain ⟨u, hu, hu2⟩ := M.exists_min_image g ⟨a, hM ⟨le_rfl, h.le⟩ (.inl rfl)⟩
  obtain ⟨x, hx, hx2⟩ := (M.filter fun z => g z = g u).exists_min_image id
    ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨hxM, hxu⟩ := Finset.mem_filter.mp hx
  have hle : ∀ y ∈ Icc a c, g x ≤ g y := fun y hy => by
    obtain ⟨z, hz, hz1, hz2, -⟩ := hP a c h hd y hy
    rw [hxu]; exact (hu2 z (hM hz hz1)).trans hz2
  have hlt : g x < 0 := by
    simp only [Done, not_forall, not_le] at hd
    obtain ⟨y, hy, hy2⟩ := hd
    exact (hle y hy).trans_lt (sub_neg.mpr hy2)
  obtain ⟨hx3, hx4⟩ := Finset.mem_filter.mp hxM
  have hxa : x ≠ a := by rintro rfl; simp [g, chord_left] at hlt
  have hxc : x ≠ c := by rintro rfl; simp [g, chord_right h] at hlt
  have hxI : x ∈ Ioo a c := ⟨lt_of_le_of_ne hx4.1 hxa.symm, lt_of_le_of_ne hx4.2 hxc⟩
  have hxP : x ∈ P := by
    simp only [Finset.mem_insert, hxa, hxc, false_or] at hx3; exact hx3
  have hfirst : ∀ y ∈ Ico a x, g x < g y := by
    intro y hy
    have hyI : y ∈ Icc a c := ⟨hy.1, hy.2.le.trans hx4.2⟩
    by_contra! hc
    obtain ⟨z, hz, hz1, hz2, hz3⟩ := hP a c h hd y hyI
    have h1 := hle z hz
    rcases hz3 with h2 | h2
    · have h3 : g z = g u := by rw [← hxu]; exact le_antisymm (hz2.trans hc) h1
      have := hx2 z (Finset.mem_filter.mpr ⟨hM hz hz1, h3⟩)
      simp only [id] at this
      linarith [hy.2]
    · exact absurd (h2.trans_le hc) h1.not_gt
  have hcard {a' c' : ℝ} (h1 : a ≤ a') (h2 : c' ≤ c) (h3 : x ∉ Ioo a' c') :
      (P.filter fun z => z ∈ Ioo a' c').card < N := by
    rw [← hN]
    refine Finset.card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩
    · simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, h1.trans_lt hz.2.1, hz.2.2.trans_le h2⟩
    · exact h3 (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hxP, hxI⟩))).2
  obtain ⟨l, hl⟩ := ih _ (hcard le_rfl hxI.2.le fun h => h.2.false) hxI.1 rfl
  obtain ⟨r, hr⟩ := ih _ (hcard hxI.1.le le_rfl fun h => h.1.false) hxI.2 rfl
  exact ⟨l ++ x :: r, .cut hxI ⟨⟨sub_neg.mp hlt, hle⟩, hfirst⟩ hl hr⟩

/-- The full tree of the empirical distribution function, for increasing f. -/
theorem up_exists (X : Fin n → ℝ) (h : a < c) :
    ∃ cs, Tree (FirstLowest (loCdf X)) (Done (loCdf X)) a cs c := by
  classical
  refine full_exists (Finset.univ.image X) (fun a c h hd y hy => ?_) h
  -- the next observation from y on
  obtain ⟨z, hz, hz2⟩ := (insert c ((Finset.univ.image X).filter fun z => z ∈ Icc y c)).exists_min_image
    id ⟨c, Finset.mem_insert_self _ _⟩
  have hzI : z ∈ Icc y c := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨hy.2, le_rfl⟩
    · exact (Finset.mem_filter.mp hz).2
  have hzP : z = c ∨ z ∈ Finset.univ.image X :=
    (Finset.mem_insert.mp hz).imp id fun hz => (Finset.mem_filter.mp hz).1
  have e : loCdf X z = loCdf X y := by
    unfold loCdf; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : X i < y
    · rw [ite_eq_left h1, ite_eq_left (h1.trans_le hzI.1)]
    rw [ite_eq_right h1, ite_eq_right]
    intro h2
    have := hz2 (X i) (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), not_lt.mp h1, h2.le.trans hzI.2⟩))
    simp only [id] at this
    linarith
  have hk : 0 < (loCdf X c - loCdf X a) / (c - a) := by
    refine div_pos (sub_pos.mpr (lt_of_le_of_ne (loCdf_mono X h.le) fun h1 => hd fun w hw => ?_))
      (sub_pos.mpr h)
    rw [chord, h1]; simp only [sub_self, zero_div, zero_mul, add_zero]
    rw [← h1]; exact loCdf_mono X hw.1
  refine ⟨z, ⟨hy.1.trans hzI.1, hzI.2⟩, .inr hzP, ?_⟩
  rw [e]; unfold chord
  rcases hzI.1.eq_or_lt with h1 | h1
  · subst h1; exact ⟨le_rfl, .inl le_rfl⟩
  · have := mul_lt_mul_of_pos_left (sub_lt_sub_right h1 a) hk
    exact ⟨by linarith, .inr (by linarith)⟩

/-- The full tree for decreasing f. -/
theorem down_exists (X : Fin n → ℝ) (h : a < c) :
    ∃ cs, Tree (FirstLowest fun x => -upCdf X x) (Done fun x => -upCdf X x) a cs c := by
  classical
  refine full_exists (Finset.univ.image X) (fun a c h _ y hy => ?_) h
  -- the last observation up to y
  obtain ⟨z, hz, hz2⟩ := (insert a ((Finset.univ.image X).filter fun z => z ∈ Icc a y)).exists_max_image
    id ⟨a, Finset.mem_insert_self _ _⟩
  have hzI : z ∈ Icc a y := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨le_rfl, hy.1⟩
    · exact (Finset.mem_filter.mp hz).2
  have hzP : z = a ∨ z ∈ Finset.univ.image X :=
    (Finset.mem_insert.mp hz).imp id fun hz => (Finset.mem_filter.mp hz).1
  have e : upCdf X z = upCdf X y := by
    unfold upCdf; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : X i ≤ z
    · rw [ite_eq_left h1, ite_eq_left (h1.trans hzI.2)]
    rw [ite_eq_right h1, ite_eq_right]
    intro h2
    have := hz2 (X i) (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hzI.1.trans (not_le.mp h1).le, h2⟩))
    simp only [id] at this
    exact h1 this
  have hk : (-upCdf X c - -upCdf X a) / (c - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [upCdf_mono X h.le]) (sub_pos.mpr h).le
  refine ⟨z, ⟨hzI.1, hzI.2.trans hy.2⟩, hzP.imp id .inr, ?_, .inl hzI.2⟩
  simp only [chord, e]
  have := mul_le_mul_of_nonpos_left (sub_le_sub_right hzI.2 a) hk
  linarith

end OracleCount.StringTree
