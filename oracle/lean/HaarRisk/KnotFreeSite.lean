module

public import HaarRisk.KnotFreeMiss
import Mathlib.Tactic

/-! # A predetermined site with room to move

See oracle/notes/knot-stein.md, "Three peaks force a movable cut".
A site only depends on the original partition. Its adjacent bins survive
any changes outside the block that do not change the knots inside. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free
variable {a δ L l r u : ℝ} {B C : Bins}

def Same (a δ : ℝ) (B C : Bins) : Prop :=
  ∀ t, a ≤ t → t ≤ a+26*δ → (IsKnot B t ↔ IsKnot C t)

theorem Same.bin {d : ℝ} (h : Same a d B C) (hB : Valid δ L B) (hC : Valid δ L C)
    (hl : a ≤ l) (hr : r ≤ a+26*d) (he : (l,r) ∈ B) : (l,r) ∈ C := by
  obtain ⟨hl0,hlr,hrL⟩ := hB.1.proper _ he
  change 0 ≤ l at hl0
  change l < r at hlr
  change r ≤ L at hrL
  have hkl := (h l hl (hlr.le.trans hr)).mp (left_knot hB.1 he)
  have hkr := (h r (hl.trans hlr.le) hr).mp (right_knot hB.1 he)
  obtain ⟨⟨x,y⟩,hxy,ht⟩ := hC.1.covers l ⟨hl0,hlr.trans_le hrL⟩
  have hx : x = l := ht.1.eq_or_lt.resolve_right fun hlt => ht.2.not_ge (hkl _ hxy hlt)
  subst x
  have hy : y ≤ r := hkr _ hxy hlr
  have hky := (h y (hl.trans ht.2.le) (hy.trans hr)).mpr (right_knot hC.1 hxy)
  rw [← hy.antisymm (hky _ he ht.2)]
  exact hxy

private theorem predecessor (hB : Valid δ L B) (hu : 0 ≤ u) (hl : l ≤ L)
    (hul : u < l) (hu' : IsKnot B u) (hl' : IsKnot B l) :
    ∃ x, u ≤ x ∧ (x,l) ∈ B := by
  have hD := inside hB.1 hu hl hu' hl'
  obtain ⟨e,he,_⟩ := hD.covers u ⟨le_rfl,hul⟩
  obtain ⟨⟨x,y⟩,hv,hmax⟩ := Finset.exists_max_image (insideBins B u l)
    (fun t => t.2) ⟨e,he⟩
  obtain ⟨hx,hxy,hy⟩ := hD.proper _ hv
  have heq : y = l := by
    refine hy.eq_or_lt.resolve_right fun hlt => ?_
    obtain ⟨t,ht,hyt⟩ := hD.covers y ⟨hx.trans hxy.le,hlt⟩
    exact hyt.2.not_ge (hmax _ ht)
  subst y
  exact ⟨x,hx,(Finset.mem_filter.mp hv).1⟩

private theorem gap (hd : 0 < δ) (hB : Valid δ L B) (hl : 0 ≤ l) (hr : r ≤ L)
    (hkl : IsKnot B l) (hkr : IsKnot B r) (hlo : 59*δ/8 ≤ r-l) (hhi : r-l ≤ 61*δ/8) :
    ∃ x y, (x,y) ∈ B ∧ l ≤ x ∧ y ≤ r ∧ δ+δ/20 ≤ y-x := by
  let D := insideBins B l r
  have hs : D ⊆ B := Finset.filter_subset _ _
  have hD := inside hB.1 hl hr hkl hkr
  have ht : (∑ e ∈ D, (e.2-e.1)) = r-l := telescope hD (by linarith) (fun t => t)
  have hw := Finset.sum_le_sum (s := D) (fun e he => hB.2 e (hs he))
  rw [Finset.sum_const, nsmul_eq_mul, ht] at hw
  have hcard : D.card ≤ 7 := by
    by_contra! hc
    have hc' : (8:ℝ) ≤ D.card := by exact_mod_cast hc
    linarith [mul_le_mul_of_nonneg_right hc' hd.le]
  by_contra! h
  have hsum := Finset.sum_le_sum (s := D) (g := fun _ => δ+δ/20)
    (f := fun e => e.2-e.1) (by
      rintro ⟨x,y⟩ he
      obtain ⟨hx,_,hy⟩ := hD.proper _ he
      exact (h _ _ (hs he) hx hy).le)
  rw [Finset.sum_const,nsmul_eq_mul,ht] at hsum
  linarith [mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ 7 by exact_mod_cast hcard) hd.le]

def Hit (B : Bins) (δ c : ℝ) : Prop := ∃ t, IsKnot B t ∧ |t-c| < δ/16

theorem site (hd : 0 < δ) (ha : 0 ≤ a) (hb : a+26*δ ≤ L) (hB : Valid δ L B)
    (hh : ∀ c, Center a δ c → Hit B δ c) :
    ∃ s : Site a δ, (s.l,s.x) ∈ B ∧ (s.x,s.r) ∈ B := by
  obtain ⟨u,hku,hu⟩ := hh _ (Or.inl rfl)
  obtain ⟨l,hkl,hl⟩ := hh _ (Or.inr (Or.inl rfl))
  obtain ⟨r,hkr,hr⟩ := hh _ (Or.inr (Or.inr rfl))
  obtain ⟨hu₁,hu₂⟩ := abs_lt.mp hu
  obtain ⟨hl₁,hl₂⟩ := abs_lt.mp hl
  obtain ⟨hr₁,hr₂⟩ := abs_lt.mp hr
  obtain ⟨x,y,hxy,hx,hy,hg⟩ := gap hd hB (by linarith) (by linarith)
    hkl hkr (by linarith) (by linarith)
  have hkx : IsKnot B x := left_knot hB.1 hxy
  obtain ⟨v,hv,hvx⟩ := predecessor hB (by linarith) (by linarith) (by linarith) hku hkx
  exact ⟨⟨v,x,y,by linarith,hB.2 _ hvx,hg,by linarith⟩,hvx,hxy⟩

end OracleCount.Knot.Free
