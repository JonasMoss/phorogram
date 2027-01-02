module

public import PseudoRegular.ThinCutCount
import Mathlib.Tactic

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {A D Z : Set ℝ} {B X Y : Bins} {a b s : ℝ} {r : Bool}

theorem ThinCover.outer_left (h : ThinCover (A ∪ D) B) (ha : IsGreatest A a)
    (hb : IsLeast D b) (hab : a ≤ b) (hx : ThinBoundary B a) :
    ThinCover A (B.filter fun e => e.2 ≤ a) := by
  have hm (x : ℝ) (h1 : x ∈ A ∪ D) (h2 : x ≤ a) : x ∈ A := by
    rcases h1 with h1|h1
    · exact h1
    exact (le_antisymm h2 (hab.trans (hb.2 h1))).symm ▸ ha.1
  constructor
  · intro e he
    obtain ⟨he,h1⟩ := Finset.mem_filter.mp he
    obtain ⟨h2,h3,h4⟩ := h.knots _ he
    exact ⟨h2,hm _ h3 (h2.le.trans h1),hm _ h4 h1⟩
  · exact fun _ he _ hf => h.sep _ (Finset.mem_filter.mp he).1 _ (Finset.mem_filter.mp hf).1
  intro x hu y hv t ht ht'
  obtain ⟨e,he,h1,h2⟩ := h.covers x (Or.inl hu) y (Or.inl hv) t ht ht'
  exact ⟨e, Finset.mem_filter.mpr ⟨he,(hx e he).resolve_right
    (not_le.mpr (h1.trans_lt (ht'.trans_le (ha.2 hv))))⟩,h1,h2⟩

theorem ThinCover.outer_right (h : ThinCover (A ∪ D) B) (ha : IsGreatest A a)
    (hb : IsLeast D b) (hab : a ≤ b) (hx : ThinBoundary B b) :
    ThinCover D (B.filter fun e => b ≤ e.1) := by
  have hm (x : ℝ) (h1 : x ∈ A ∪ D) (h2 : b ≤ x) : x ∈ D := by
    rcases h1 with h1|h1
    · exact (le_antisymm h2 ((ha.2 h1).trans hab)) ▸ hb.1
    exact h1
  constructor
  · intro e he
    obtain ⟨he,h1⟩ := Finset.mem_filter.mp he
    obtain ⟨h2,h3,h4⟩ := h.knots _ he
    exact ⟨h2,hm _ h3 h1,hm _ h4 (h1.trans h2.le)⟩
  · exact fun _ he _ hf => h.sep _ (Finset.mem_filter.mp he).1 _ (Finset.mem_filter.mp hf).1
  intro x hu y hv t ht ht'
  obtain ⟨e,he,h1,h2⟩ := h.covers x (Or.inr hu) y (Or.inr hv) t ht ht'
  exact ⟨e, Finset.mem_filter.mpr ⟨he,(hx e he).resolve_left
    (not_le.mpr ((hb.2 hu).trans_lt (ht.trans_lt h2)))⟩,h1,h2⟩

theorem ThinCover.cubes_subset (h : ThinCover Z B) (hs : X ⊆ B) : thinCubes X ≤ thinCubes B :=
  Finset.sum_le_sum_of_subset_of_nonneg hs fun e he _ =>
    div_nonneg (pow_nonneg (sub_nonneg.mpr (h.knots _ he).1.le) _) (by norm_num)

theorem ThinCover.outer_cubes (h : ThinCover (A ∪ D) B) (ha : IsGreatest A a)
    (hb : IsLeast D b) (hab : a ≤ b) (hx : ThinBoundary B a) (hy : ThinBoundary B b) :
    thinCubes (B.filter fun e => e.2 ≤ a) + thinCubes (B.filter fun e => b ≤ e.1) +
      (b-a)^3/12 ≤ thinCubes B := by
  let L := B.filter fun e => e.2 ≤ a
  let R := B.filter fun e => b ≤ e.1
  have hs : L ∪ R ⊆ B := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← thinCubes_union (h.outer_disjoint hab)]
  rcases hab.eq_or_lt with heq|hlt
  · rw [show (b-a)^3/12 = 0 by rw [heq]; simp, add_zero]
    exact h.cubes_subset hs
  obtain ⟨e,he,h1,h2⟩ := h.covers a (Or.inl ha.1) b (Or.inr hb.1) a le_rfl hlt
  have hl := le_antisymm h1 ((hx e he).resolve_left h2.not_ge)
  have hr : e.2 = b := by
    refine le_antisymm ((hy e he).resolve_right (h1.trans_lt hlt).not_ge) ?_
    exact hb.2 (((h.knots _ he).2.2 : e.2 ∈ A ∨ e.2 ∈ D).resolve_left
      (fun hm => h2.not_ge (ha.2 hm)))
  have ht : (a,b) ∈ B := by rw [← hl, ← hr]; exact he
  have hne : (a,b) ∉ L ∪ R := by simp [L,R,hlt.not_ge]
  have ht' := h.cubes_subset (Finset.insert_subset ht hs)
  rw [thinCubes,Finset.sum_insert hne] at ht'
  exact (add_comm _ _).le.trans ht'

theorem thinRaw_cut_lower (r : Bool) (hs : 0 ≤ s) (hA : IsCompact A) (hD : IsCompact D)
    (ha : IsGreatest A a) (hb : IsLeast D b) (hab : a ≤ b) :
    thinRaw r s A + thinRaw r s D + (b-a)^3/12 - 7*s ≤ thinRaw r s (A ∪ D) := by
  refine le_thinRaw (hA.union hD) fun B h => ?_
  obtain ⟨X,hX,hx,_,hc1,hn1⟩ := h.insert_boundary r (a := a) (Or.inl ha.1)
  obtain ⟨Y,hY,hy,hp,hc2,hn2⟩ := hX.insert_boundary r (a := b) (Or.inr hb.1)
  have hl := thinRaw_le (r := r) hs (hY.outer_left ha hb hab (hp a hx))
  have hr := thinRaw_le (r := r) hs (hY.outer_right ha hb hab hy)
  have hc := hY.outer_cubes ha hb hab (hp a hx) hy
  have hn := (hY.outer_count r hab).trans (show thinCount r Y + 1 ≤ thinCount r B + 7 by omega)
  have hn' : ((thinCount r (Y.filter fun e => e.2 ≤ a)) : ℝ) +
      thinCount r (Y.filter fun e => b ≤ e.1) ≤ thinCount r B + (7 : ℝ) := by exact_mod_cast hn
  linarith only [hl,hr,hc,hc1,hc2,mul_le_mul_of_nonneg_left hn' hs]

end OracleCount.PseudoRegular
