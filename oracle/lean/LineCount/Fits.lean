module

public import LineCount.Basic
import Mathlib.Tactic

/-! # Fits in J between knots

`NearIn.replace` is `LineNear.replace` for bins in J. `cut_fit` adds a knot at a given point. The
loss grows by at most the squared count errors of the two new bins over their lengths. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {J S : Set ℝ} {B C D : Bins} {a b l r v τ κ : ℝ}

/-- Between two knots all patches that contain the bins of a near fit are near optimal. -/
theorem NearIn.replace (h : NearIn J f X τ B) (hJ : IsUpperSet J) (hf : Integrable f)
    (hf2 : Integrable fun x => f x ^ 2) (hab : a < b) (haJ : a ∈ J) (ha : IsKnot B a)
    (hb : IsKnot B b) (hC : Patch (fun _ => True) a b C) (hIC : insideBins B a b ⊆ C)
    (hD : Patch (fun _ => True) a b D) : lossOf f X C ≤ lossOf f X D + τ := by
  let I := insideBins B a b
  have hB := h.1.1
  have hI {e : ℝ × ℝ} : e ∈ I ↔ e ∈ B ∧ a ≤ e.1 ∧ e.2 ≤ b := Finset.mem_filter
  have hout {e : ℝ × ℝ} (he : e ∈ B \ I) : e.2 ≤ a ∨ b ≤ e.1 := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
    by_contra! h3
    exact h2 (hI.mpr ⟨h1, not_lt.mp fun h4 => (ha e h1 h4).not_gt h3.1, hb e h1 h3.2⟩)
  have hfit : LineFit X (B \ I ∪ D) := by
    constructor
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact hB.proper e (Finset.mem_sdiff.mp he).1
      · exact (hD.proper e he).2.1
    · intro e he d hd
      rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hd with hd | hd
      · exact hB.sep e (Finset.mem_sdiff.mp he).1 d (Finset.mem_sdiff.mp hd).1
      · have h1 := hD.proper d hd
        exact .inr ((hout he).imp (fun h => h.trans h1.1) fun h => h1.2.2.trans h)
      · have h1 := hD.proper e he
        exact .inr ((hout hd).symm.imp (fun h => h1.2.2.trans h) fun h => h.trans h1.1)
      · exact hD.sep e he d hd
    · intro k
      obtain ⟨e, he, hk⟩ := hB.covers k
      by_cases hei : e ∈ I
      · have h1 := hI.mp hei
        obtain ⟨d, hd, hk'⟩ := hD.covers (X k) ⟨h1.2.1.trans hk.1, hk.2.trans_le h1.2.2⟩
        exact ⟨d, Finset.mem_union_right _ hd, hk'⟩
      · exact ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hei⟩), hk⟩
  have hfitJ : FitIn J X (B \ I ∪ D) := by
    refine ⟨hfit, fun e he => ?_⟩
    rcases Finset.mem_union.mp he with he | he
    · exact h.1.2 e (Finset.mem_sdiff.mp he).1
    · exact hJ (hD.proper e he).1 haJ
  have hdis : Disjoint (B \ I) D := by
    refine Finset.disjoint_left.mpr fun e he hd => ?_
    have h1 := hD.proper e hd
    rcases hout he with h2 | h2 <;> linarith
  have h1 := h.2 _ hfitJ
  have hs : ∑ e ∈ B, binValue f X e.1 e.2 =
      ∑ e ∈ B \ I, binValue f X e.1 e.2 + ∑ e ∈ I, binValue f X e.1 e.2 :=
    (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
  rw [hB.loss_eq hf hf2, hfit.loss_eq hf hf2, Finset.sum_union hdis, hs] at h1
  have h2 : ∑ e ∈ C, binValue f X e.1 e.2 = ∑ e ∈ I, binValue f X e.1 e.2 := by
    refine (Finset.sum_subset hIC fun c hc hcI => ?_).symm
    have h3 : sampleMass X c.1 c.2 = 0 := by
      have h4 : ¬ 0 < sampleMass X c.1 c.2 := fun h5 => by
        obtain ⟨i, hi⟩ := sampleMass_pos.mp h5
        obtain ⟨e, he, hk⟩ := hB.covers i
        have hc' := hC.proper c hc
        have heI : e ∈ I := meetBins_inside ha hb (mem_meetBins.mpr
          ⟨he, i, hk, hc'.1.trans hi.1, hi.2.trans_le hc'.2.2⟩)
        rcases hC.sep c hc e (hIC heI) with h6 | h6 | h6
        · exact hcI (h6 ▸ heI)
        · linarith [hi.2, hk.1]
        · linarith [hi.1, hk.2]
      exact le_antisymm (not_lt.mp h4) (by rw [sampleMass_card]; positivity)
    rw [binValue, h3]; simp
  rw [hC.lossOf_eq hab.le hf hf2, hD.lossOf_eq hab.le hf hf2, h2]
  linarith

/-- The bins between two knots, completed by bins without observations. -/
theorem exists_patch (hB : LineFit X B) (hab : a ≤ b) :
    ∃ C, Patch (fun _ => True) a b C ∧ insideBins B a b ⊆ C := by
  have hI {e : ℝ × ℝ} : e ∈ insideBins B a b ↔ e ∈ B ∧ a ≤ e.1 ∧ e.2 ≤ b := Finset.mem_filter
  obtain ⟨C, hC, hIC, -⟩ := fill (B := insideBins B a b) hab
    (fun e he => ⟨(hI.mp he).2.1, hB.proper e (hI.mp he).1, (hI.mp he).2.2⟩)
    (fun e he d hd => hB.sep e (hI.mp he).1 d (hI.mp hd).1)
  exact ⟨C, hC, hIC⟩

/-- The occupied bins of such a patch are the occupied bins between the knots. -/
theorem occupied_patch (hB : LineFit X B) (ha : IsKnot B a) (hb : IsKnot B b)
    (hC : Patch (fun _ => True) a b C) (hIC : insideBins B a b ⊆ C) {e : ℝ × ℝ}
    (ho : 0 < sampleMass X e.1 e.2) : e ∈ C ↔ e ∈ insideBins B a b := by
  refine ⟨fun hc => ?_, fun h => hIC h⟩
  obtain ⟨i, hi⟩ := sampleMass_pos.mp ho
  obtain ⟨e', he, hk⟩ := hB.covers i
  have hc' := hC.proper e hc
  have heI : e' ∈ insideBins B a b := meetBins_inside ha hb (mem_meetBins.mpr
    ⟨he, i, hk, hc'.1.trans hi.1, hi.2.trans_le hc'.2.2⟩)
  rcases hC.sep e hc e' (hIC heI) with h6 | h6 | h6
  · exact h6 ▸ heI
  · linarith [hi.2, hk.1]
  · linarith [hi.1, hk.2]

/-! ### One more knot -/

/-- The cost of one more knot is at most the squared count errors over the lengths. -/
theorem split_cost (hf : Integrable f) (X : Fin n → ℝ) (hlv : l < v) (hvr : v < r) :
    binValue f X l v + binValue f X v r - binValue f X l r ≤
      massErr f X l v ^ 2/(v-l) + massErr f X v r ^ 2/(r-v) := by
  have hii (s t : ℝ) : IntervalIntegrable f volume s t := hf.intervalIntegrable
  have e1 {s t : ℝ} (h : s ≤ t) : ∫ x in Ico s t, f x = prim f t - prim f s := by
    rw [prim, prim, intervalIntegral.integral_interval_sub_left (hii _ _) (hii _ _),
      intervalIntegral.integral_of_le h, integral_Ico_eq_integral_Ioc]
  have ha : 0 < v - l := sub_pos.mpr hlv
  have hb : 0 < r - v := sub_pos.mpr hvr
  unfold binValue massErr
  rw [e1 hlv.le, e1 hvr.le, e1 (hlv.trans hvr).le, ← sampleMass_split X hlv.le hvr.le,
    show r - l = (v-l)+(r-v) by ring, show prim f r - prim f l =
      (prim f v - prim f l) + (prim f r - prim f v) by ring]
  generalize prim f v - prim f l = p
  generalize prim f r - prim f v = q
  generalize sampleMass X l v = s
  generalize sampleMass X v r = t
  generalize v - l = x at *
  generalize r - v = y at *
  have h1 : 0 ≤ (p*y - q*x)^2/(x*y*(x+y)) + (s+t-(p+q))^2/(x+y) := by positivity
  have h2 : (s-p)^2/x + (t-q)^2/y - ((s^2-2*s*p)/x + (t^2-2*t*q)/y -
      ((s+t)^2-2*(s+t)*(p+q))/(x+y)) =
      (p*y - q*x)^2/(x*y*(x+y)) + (s+t-(p+q))^2/(x+y) := by
    field_simp; ring
  linarith

/-- Number of bins with a property. -/
def number (p : ℝ × ℝ → Prop) (B : Bins) : ℕ := (B.filter p).card

theorem number_split (p : ℝ × ℝ → Prop) (B : Bins) (l v r : ℝ) :
    number p (splitBin B l v r) ≤ number p B + 2 ∧
      number p B ≤ number p (splitBin B l v r) + 2 := by
  unfold number splitBin
  constructor
  · rw [Finset.filter_insert, Finset.filter_insert]
    have h1 : ((B.erase (l,r)).filter p).card ≤ (B.filter p).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have h2 (e : ℝ × ℝ) (A : Bins) : (if p e then insert e A else A).card ≤ A.card + 1 := by
      split_ifs
      · exact Finset.card_insert_le _ _
      · omega
    have h3 := h2 (l,v) (if p (v,r) then insert (v,r) ((B.erase (l,r)).filter p)
      else (B.erase (l,r)).filter p)
    have h4 := h2 (v,r) ((B.erase (l,r)).filter p)
    omega
  · have h1 : B.filter p ⊆ insert (l,r)
        ((insert (l,v) (insert (v,r) (B.erase (l,r)))).filter p) := by
      intro e he
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
      by_cases h : e = (l,r)
      · exact Finset.mem_insert.mpr (.inl h)
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, h2⟩)
        simp [h, h1]
    have := (Finset.card_le_card h1).trans (Finset.card_insert_le _ _)
    omega

/-- The cost of a knot at v is at most κ for all bins in J around v. -/
def CutOK (J : Set ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (v κ : ℝ) : Prop :=
  ∀ l r, l ∈ J → l < v → v < r → massErr f X l v ^ 2/(v-l) + massErr f X v r ^ 2/(r-v) ≤ κ

/-- **One more knot** at v. -/
theorem cut_fit (hB : FitIn J X B) (hJ : IsUpperSet J) (hf : Integrable f)
    (hf2 : Integrable fun x => f x ^ 2) (hκ : 0 ≤ κ) (hv : CutOK J f X v κ) :
    ∃ B', FitIn J X B' ∧ IsKnot B' v ∧ (∀ x, IsKnot B x → IsKnot B' x) ∧
      (∀ x, x ≠ v → IsKnot B' x → IsKnot B x) ∧
      lineLoss f X B' ≤ lineLoss f X B + κ ∧
      (∀ e ∈ B, e.2 ≤ v ∨ v ≤ e.1 → e ∈ B') ∧
      ∀ p : ℝ × ℝ → Prop, number p B' ≤ number p B + 2 ∧ number p B ≤ number p B' + 2 := by
  by_cases h : IsKnot B v
  · exact ⟨B, hB, h, fun _ h => h, fun _ _ h => h, by linarith,
      fun e he _ => he, fun p => ⟨by omega, by omega⟩⟩
  unfold IsKnot at h
  push Not at h
  obtain ⟨⟨l, r⟩, he, hl, hr⟩ := h
  dsimp only at hl hr
  have hfit := hB.1.split he hl hr
  refine ⟨splitBin B l v r, ⟨hfit, fun e he' => ?_⟩, ?_, fun x hx => ?_, fun x hxv hx => ?_,
    ?_, fun e he' h => ?_,
    fun p => number_split p B l v r⟩
  · simp only [splitBin, Finset.mem_insert] at he'
    rcases he' with rfl | rfl | h
    · exact hB.2 (l,r) he
    · exact hJ hl.le (hB.2 (l,r) he)
    · exact hB.2 e (Finset.mem_erase.mp h).2
  · exact (hfit.isKnot (show (l,v) ∈ _ by simp [splitBin])).2
  · intro e he' hlt
    simp only [splitBin, Finset.mem_insert] at he'
    rcases he' with rfl | rfl | h
    · exact hr.le.trans (hx (l,r) he hlt)
    · exact hx (l,r) he (hl.trans hlt)
    · exact hx e (Finset.mem_erase.mp h).2 hlt
  · intro e he' hlt
    by_contra! hlt'
    by_cases h : e = (l,r)
    · subst h
      rcases lt_or_gt_of_ne hxv with h1 | h1
      · exact (hx (l,v) (by simp [splitBin]) hlt).not_gt h1
      · exact (hx (v,r) (by simp [splitBin]) h1).not_gt hlt'
    · exact (hx e (by simp [splitBin, h, he']) hlt).not_gt hlt'
  · have h1 := hB.1.split_loss hf hf2 he hl hr
    have h2 := split_cost hf X hl hr
    have h3 := hv l r (hB.2 _ he) hl hr
    linarith
  · have : e ≠ (l,r) := by
      rintro rfl
      rcases h with h | h <;> dsimp only at h <;> linarith
    simp [splitBin, this, he']

theorem meets_eq_number (X : Fin n → ℝ) (B : Bins) (S : Set ℝ) :
    meets X B S = number (fun e => ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ S) B := by
  unfold meets number meetBins
  congr!

/-- Bins outside two knots with an observation meet the complement. -/
theorem number_outside (ha : IsKnot B a) (hb : IsKnot B b) {p : ℝ × ℝ → Prop}
    (hp : ∀ e, p e → 0 < sampleMass X e.1 e.2) :
    number p (insideBins B a b) ≤ number p B ∧
      number p B ≤ number p (insideBins B a b) +
        meets X B (Ico a b)ᶜ := by
  unfold number meets
  refine ⟨Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)), ?_⟩
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro e he
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
  by_cases hin : e ∈ insideBins B a b
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin, h2⟩)
  · obtain ⟨i, hi⟩ := sampleMass_pos.mp (hp e h2)
    refine Finset.mem_union_right _ (mem_meetBins.mpr ⟨h1, i, hi, fun h3 => hin ?_⟩)
    exact meetBins_inside ha hb (mem_meetBins.mpr ⟨h1, i, hi, h3⟩)

end OracleCount.LineCount
