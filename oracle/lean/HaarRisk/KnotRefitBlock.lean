module

public import HaarRisk.KnotFree
import Mathlib.Tactic

/-! # A successful block forces a width away from the reference

See oracle/notes/knot-noise.md, "A uniform gap for independent refitting".
Reuse the three peaks of the free-score argument. Two successive peaks
are 7.5 reference widths apart. The change here never increases the count,
so it works at every nonnegative price and every feasible floor. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free.Refit
variable {a d δ L p : ℝ} {B C : Bins} {Y : ℝ → ℝ}

def Regular (d w : ℝ) := 24*d/25 ≤ w ∧ w ≤ 26*d/25

def EvenBlock (a d : ℝ) (B : Bins) :=
  ∀ e ∈ B, e.1 < a+26*d → a < e.2 → Regular d (e.2-e.1)

private theorem counts {l r : ℝ} (h : EvenBlock a d B) (hB : Valid δ L B)
    (ha : 0 ≤ a) (hb : a+26*d ≤ L) (hl : a ≤ l) (hr : r ≤ a+26*d)
    (hlt : l < r) (hkl : IsKnot B l) (hkr : IsKnot B r) :
    let k : ℝ := (insideBins B l r).card
    k*(24*d/25) ≤ r-l ∧ r-l ≤ k*(26*d/25) := by
  let D := insideBins B l r
  have hD := inside hB.1 (ha.trans hl) (hr.trans hb) hkl hkr
  have hw (e) (he : e ∈ D) : Regular d (e.2-e.1) := by
    obtain ⟨h1,h2,h3⟩ := hD.proper _ he
    exact h _ (Finset.mem_filter.mp he).1 ((h2.trans_le h3).trans_le hr) ((hl.trans h1).trans_lt h2)
  have ht : (∑ e ∈ D, (e.2-e.1)) = r-l := telescope hD hlt.le id
  have h1 := Finset.sum_le_sum (fun e he => (hw e he).1)
  have h2 := Finset.sum_le_sum (fun e he => (hw e he).2)
  rw [Finset.sum_const,nsmul_eq_mul,ht] at h1 h2
  exact ⟨h1,h2⟩

private theorem missed (hd : 0 < d) (h : EvenBlock a d B) (hB : Valid δ L B)
    (ha : 0 ≤ a) (hb : a+26*d ≤ L) : ∃ c, Center a d c ∧ ¬ Hit B d c := by
  by_contra! H
  obtain ⟨l,hkl,hx⟩ := H _ (Or.inl rfl)
  obtain ⟨r,hkr,hy⟩ := H _ (Or.inr (Or.inl rfl))
  obtain ⟨h1,h2⟩ := abs_lt.mp hx
  obtain ⟨h3,h4⟩ := abs_lt.mp hy
  obtain ⟨hx',hy'⟩ := counts h hB ha hb (by linarith : a ≤ l) (by linarith : r ≤ a+26*d)
    (by linarith) hkl hkr
  rcases Nat.lt_or_ge (insideBins B l r).card 8 with h|h
  · have hc : ((insideBins B l r).card:ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ h
    linarith [mul_le_mul_of_nonneg_right hc hd.le]
  · have hc : (8:ℝ) ≤ (insideBins B l r).card := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hc hd.le]

/-- The edits are confined to the block even if other blocks have already changed. -/
theorem improve (hd : 0 < d) (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : a+26*d ≤ L)
    (hB : Valid δ L B) (h : EvenBlock a d B) (hs : Success Y a d 12)
    (hC : Valid δ L C) (same : Same a d B C) :
    ∃ E, Valid δ L E ∧ score Y p C + 1/d ≤ score Y p E ∧
      ∀ t, t ≤ a ∨ a+26*d ≤ t → (IsKnot E t ↔ IsKnot C t) := by
  obtain ⟨c,hc,hmiss⟩ := missed hd h hB ha hb
  obtain ⟨hc1,hc2⟩ := center_inside hd hc
  obtain ⟨⟨l,x⟩,hl,hx⟩ := hB.1.covers (c-11*d/10) ⟨by linarith,by linarith⟩
  obtain ⟨⟨y,r⟩,hr,hy⟩ := hB.1.covers (c+11*d/10) ⟨by linarith,by linarith⟩
  change l ≤ _ ∧ _ < x at hx
  change y ≤ _ ∧ _ < r at hy
  have hl' : x-l ≤ 26*d/25 := (h _ hl (by dsimp; linarith) (by dsimp; linarith)).2
  have hr' : r-y ≤ 26*d/25 := (h _ hr (by dsimp; linarith) (by dsimp; linarith)).2
  have hδ : δ ≤ x-l := hB.2 _ hl
  have hkl := left_knot hB.1 hl
  have hkr := right_knot hB.1 hr
  let D := insideBins B l r
  have hD : Piece l r D := inside hB.1 (by linarith) (by linarith) hkl hkr
  have hlt : l < r := by linarith
  have hcount : (2:ℝ) ≤ D.card := by
    have ht := (counts h hB ha hb (by linarith : a ≤ l) (by linarith : r ≤ a+26*d)
      hlt hkl hkr).2
    change r-l ≤ (D.card:ℝ)*(26*d/25) at ht
    apply le_of_mul_le_mul_right _ hd
    linarith
  have hsub : D ⊆ B := Finset.filter_subset _ _
  have hsub' : D ⊆ C := by
    rintro ⟨u,v⟩ he
    obtain ⟨hu,_,hv⟩ := hD.proper _ he
    exact same.bin hB hC ((show a ≤ l by linarith).trans hu)
      (hv.trans (show r ≤ a+26*d by linarith)) (hsub he)
  have quiet (t : ℝ) (ht : l ≤ t) (ht' : t ≤ r) (hk : IsKnot D t) :
      |flat Y a t| ≤ 1 := by
    apply hs.quiet c hc t _ (abs_le.mpr ⟨by linarith, by linarith⟩)
    apply le_of_not_gt
    intro hbad
    refine hmiss ⟨t,?_,hbad⟩
    intro e he hlt'
    by_cases he' : e ∈ D
    · exact hk _ he' hlt'
    rcases outside hB.1 hsub hD (Finset.mem_sdiff.mpr ⟨he,he'⟩) hlt with h1|h1
    · exact h1.trans ht
    · exact (hlt'.not_ge (ht'.trans h1)).elim
  have hmax := quiet_score (show 0 < 24*d/25 by positivity) (le_refl (0:ℝ)) hD (by
    intro e he
    obtain ⟨h1,h2,h3⟩ := hD.proper _ he
    exact (h _ (hsub he) (by linarith) (by linarith)).1) hlt (by linarith) quiet
  have hsD : score (flat Y a) p D ≤ 25/d-2*p := by
    have he : 24/(24*d/25) = 25/d := by field_simp
    rw [he] at hmax
    simp only [score,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,sub_zero] at hmax ⊢
    linarith only [hmax, mul_le_mul_of_nonneg_right hcount hp]
  have hmin := peak_score hd (by norm_num : (2:ℝ) < 12) (by linarith : d ≤ c-l)
    (by linarith : d ≤ r-c) (by linarith) (by linarith) (hs.peak c hc)
    (quiet _ le_rfl hlt.le (fun e he h' => (h'.not_ge (hD.proper _ he).1).elim))
    (quiet _ hlt.le le_rfl (fun e he _ => (hD.proper _ he).2.2)) p
  have hnew := pair_piece (by linarith : l < c) (by linarith : c < r)
  obtain ⟨E,hE,hsc,hout,_⟩ := change hC hsub' hD hnew
    (pair_width (by linarith) (by linarith)) (by linarith) (by linarith) hlt Y p
  refine ⟨E,hE,?_,fun t ht => hout t (by rcases ht with ht|ht; exact Or.inl (by linarith); exact Or.inr (by linarith))⟩
  rw [score_flat hnew hlt.le Y p a,score_flat hD hlt.le Y p a] at hsc
  have hgain : 25/d + 1/d ≤ 2*(12-2)^2/(3*d) := by field_simp; linarith
  linarith only [hsD,hmin,hgain,hsc]

end OracleCount.Knot.Free.Refit
