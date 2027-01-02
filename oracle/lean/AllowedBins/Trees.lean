module
public import AllowedBins.Rate
public import Count.FreeCounts
import Mathlib.Tactic

/-! Binary trees of cuts. If every cut leaves at least the share η on both sides, the log
variation of the bins is at most 4(D-1)log(1/η). -/
open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins

/-- A tree of cuts. A node cuts its bin at the fraction p, measured from the left end. -/
inductive CutTree
  | leaf
  | node (p : ℝ) (left right : CutTree)

namespace CutTree

/-- The bins at the leaves, when the root is the bin [l,r). -/
def bins : CutTree → ℝ → ℝ → Bins
  | leaf, l, r => {(l,r)}
  | node p t u, l, r => t.bins l (l+p*(r-l)) ∪ u.bins (l+p*(r-l)) r

/-- Every cut uses a fraction that the menu S offers for its bin. -/
def Uses (S : ℝ × ℝ → Set ℝ) : CutTree → ℝ → ℝ → Prop
  | leaf, _, _ => True
  | node p t u, l, r => p ∈ S (l,r) ∧ t.Uses S l (l+p*(r-l)) ∧ u.Uses S (l+p*(r-l)) r

/-- Every cut leaves at least the share η of the width on both sides. -/
def Balanced (η : ℝ) : CutTree → Prop
  | leaf => True
  | node p t u => (η ≤ p ∧ η ≤ 1-p) ∧ t.Balanced η ∧ u.Balanced η

/-- The pruning relation: s is t with some branches stopped earlier. -/
inductive Prunes : CutTree → CutTree → Prop
  | stop (t : CutTree) : Prunes leaf t
  | keep (p : ℝ) {s s' t t' : CutTree} : Prunes s t → Prunes s' t' → Prunes (node p s s') (node p t t')

def first : CutTree → ℝ → ℝ
  | leaf, h => h
  | node p t _, h => t.first (p*h)
def last : CutTree → ℝ → ℝ
  | leaf, h => h
  | node p _ u, h => u.last ((1-p)*h)
def leftDepth : CutTree → ℕ
  | leaf => 0
  | node _ t _ => t.leftDepth + 1
def rightDepth : CutTree → ℕ
  | leaf => 0
  | node _ _ u => u.rightDepth + 1

variable {η l r x h : ℝ} {t u s : CutTree} {S : ℝ × ℝ → Set ℝ}

theorem Uses.balanced (hS : ∀ e, S e ⊆ Icc η (1-η)) (ht : t.Uses S l r) : t.Balanced η := by
  induction t generalizing l r with
  | leaf => trivial
  | node p t u iht ihu =>
    have := hS _ ht.1
    exact ⟨⟨this.1, by linarith [this.2]⟩, iht ht.2.1, ihu ht.2.2⟩

theorem Prunes.balanced (hs : Prunes s t) (ht : t.Balanced η) : s.Balanced η := by
  induction hs with
  | stop t => trivial
  | keep p _ _ h1 h2 => exact ⟨ht.1, h1 ht.2.1, h2 ht.2.2⟩

theorem cut_in {p : ℝ} (hη : 0 < η) (hp : η ≤ p ∧ η ≤ 1-p) (hlr : l < r) :
    l < l+p*(r-l) ∧ l+p*(r-l) < r := by
  have := sub_pos.2 hlr
  constructor <;> nlinarith [hp.1, hp.2]

/-- The leaves form a partition of [l,r). -/
theorem bins_facts (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) :
    (∀ e ∈ t.bins l r, l ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ r) ∧
    (∀ e ∈ t.bins l r, ∀ g ∈ t.bins l r, e = g ∨ e.2 ≤ g.1 ∨ g.2 ≤ e.1) ∧
    (∀ x ∈ Ico l r, ∃ e ∈ t.bins l r, x ∈ Ico e.1 e.2) := by
  induction t generalizing l r with
  | leaf =>
    simp only [bins, Finset.mem_singleton]
    refine ⟨?_, ?_, fun x hx => ⟨_, rfl, hx⟩⟩
    · rintro e rfl; exact ⟨le_rfl, hlr, le_rfl⟩
    · rintro e rfl g rfl; exact .inl rfl
  | node p t u iht ihu =>
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    obtain ⟨a1, a2, a3⟩ := iht ht.2.1 h1
    obtain ⟨b1, b2, b3⟩ := ihu ht.2.2 h2
    simp only [bins, Finset.mem_union]
    refine ⟨?_, ?_, ?_⟩
    · rintro e (he | he)
      · exact ⟨(a1 e he).1, (a1 e he).2.1, (a1 e he).2.2.trans h2.le⟩
      · exact ⟨h1.le.trans (b1 e he).1, (b1 e he).2.1, (b1 e he).2.2⟩
    · rintro e (he | he) g (hg | hg)
      · exact a2 e he g hg
      · exact .inr (.inl ((a1 e he).2.2.trans (b1 g hg).1))
      · exact .inr (.inr ((a1 g hg).2.2.trans (b1 e he).1))
      · exact b2 e he g hg
    · intro x hx
      rcases lt_or_ge x (l+p*(r-l)) with h | h
      · obtain ⟨e, he, h3⟩ := a3 x ⟨hx.1, h⟩
        exact ⟨e, .inl he, h3⟩
      · obtain ⟨e, he, h3⟩ := b3 x ⟨h, hx.2⟩
        exact ⟨e, .inr he, h3⟩

theorem bins_free (hη : 0 < η) (ht : t.Balanced η) : FreePartition (t.bins 0 1) := by
  obtain ⟨h1, h2, h3⟩ := bins_facts hη ht zero_lt_one
  exact ⟨h1, fun _ _ => ⟨trivial, trivial⟩, h2, h3⟩

theorem bins_disjoint {p : ℝ} (hη : 0 < η) (ht : (node p t u).Balanced η) (hlr : l < r) :
    Disjoint (t.bins l (l+p*(r-l))) (u.bins (l+p*(r-l)) r) := by
  obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
  refine Finset.disjoint_left.2 fun e he he' => ?_
  have a := (bins_facts hη ht.2.1 h1).1 e he
  have b := (bins_facts hη ht.2.2 h2).1 e he'
  linarith

/-- The width of the first bin and of the last bin. -/
theorem ends (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) :
    (∀ e ∈ t.bins l r, e.1 = l → e.2-e.1 = t.first (r-l)) ∧
    (∀ e ∈ t.bins l r, e.2 = r → e.2-e.1 = t.last (r-l)) := by
  induction t generalizing l r with
  | leaf => simp only [bins, Finset.mem_singleton]; constructor <;> rintro e rfl - <;> rfl
  | node p t u iht ihu =>
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    have a1 := (bins_facts hη ht.2.1 h1).1
    have b1 := (bins_facts hη ht.2.2 h2).1
    simp only [bins, Finset.mem_union, first, last]
    constructor
    · rintro e (he | he) h
      · rw [(iht ht.2.1 h1).1 e he h]; congr 1; ring
      · linarith [(b1 e he).1]
    · rintro e (he | he) h
      · linarith [(a1 e he).2.2]
      · rw [(ihu ht.2.2 h2).2 e he h]; congr 1; ring

theorem first_bounds (hη : 0 < η) (ht : t.Balanced η) (hh : 0 < h) :
    0 < t.first h ∧ t.first h ≤ h ∧ log h - log (t.first h) ≤ t.leftDepth*log (1/η) := by
  induction t generalizing h with
  | leaf => simp [first, leftDepth, hh]
  | node p t u iht ihu =>
    have hp : 0 < p := hη.trans_le ht.1.1
    obtain ⟨h1, h2, h3⟩ := iht ht.2.1 (mul_pos hp hh)
    refine ⟨h1, h2.trans (mul_le_of_le_one_left hh.le (by linarith [ht.1.2])), ?_⟩
    rw [log_mul hp.ne' hh.ne'] at h3
    have h4 := log_le_log hη ht.1.1
    simp only [first, leftDepth, one_div, log_inv] at h3 ⊢
    push_cast
    linarith

theorem last_bounds (hη : 0 < η) (ht : t.Balanced η) (hh : 0 < h) :
    0 < t.last h ∧ t.last h ≤ h ∧ log h - log (t.last h) ≤ t.rightDepth*log (1/η) := by
  induction t generalizing h with
  | leaf => simp [last, rightDepth, hh]
  | node p t u iht ihu =>
    have hp : 0 < 1-p := hη.trans_le ht.1.2
    obtain ⟨h1, h2, h3⟩ := ihu ht.2.2 (mul_pos hp hh)
    refine ⟨h1, h2.trans (mul_le_of_le_one_left hh.le (by linarith [ht.1.1])), ?_⟩
    rw [log_mul hp.ne' hh.ne'] at h3
    have h4 := log_le_log hη ht.1.2
    simp only [last, rightDepth, one_div, log_inv] at h3 ⊢
    push_cast
    linarith

theorem card_pos : 0 < (t.bins l r).card := by
  induction t generalizing l r with
  | leaf => simp [bins]
  | node p t u iht ihu => exact iht.trans_le (Finset.card_le_card Finset.subset_union_left)

theorem variation_induct (hη : 0 < η) (hη1 : η ≤ 1) (ht : t.Balanced η) (hlr : l < r) :
    variation (t.bins l r) + (t.leftDepth+t.rightDepth)*log (1/η) ≤
      4*((t.bins l r).card-1)*log (1/η) := by
  have hΛ : 0 ≤ log (1/η) := log_nonneg (by rw [one_div]; exact (one_le_inv₀ hη).2 hη1)
  set Λ := log (1/η) with hΛd
  induction t generalizing l r with
  | leaf =>
    have : l-r ≠ 0 := (sub_neg.2 hlr).ne
    simp [bins, variation, after, leftDepth, rightDepth, Finset.filter_singleton, hlr.ne]
  | node p t u iht ihu =>
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    have i1 := iht ht.2.1 h1
    have i2 := ihu ht.2.2 h2
    have a := (bins_facts hη ht.2.1 h1)
    have b := (bins_facts hη ht.2.2 h2)
    have e1 := (ends hη ht.2.1 h1).2
    have e2 := (ends hη ht.2.2 h2).1
    have dis := bins_disjoint hη ht hlr
    have hp0 : 0 < p := hη.trans_le ht.1.1
    have hq0 : 0 < 1-p := hη.trans_le ht.1.2
    have hw := sub_pos.2 hlr
    have w1 : l+p*(r-l)-l = p*(r-l) := by ring
    have w2 : r-(l+p*(r-l)) = (1-p)*(r-l) := by ring
    rw [w1] at e1
    rw [w2] at e2
    set x := l+p*(r-l)
    set L := t.bins l x
    set Q := u.bins x r
    set c := |log (u.first ((1-p)*(r-l))/t.last (p*(r-l)))| with hc
    have hcb : c ≤ (1+t.rightDepth+u.leftDepth)*Λ := by
      obtain ⟨f1, f2, f3⟩ := first_bounds hη ht.2.2 (mul_pos hq0 hw)
      obtain ⟨g1, g2, g3⟩ := last_bounds hη ht.2.1 (mul_pos hp0 hw)
      have k1 := log_le_log f1 f2
      have k2 := log_le_log g1 g2
      rw [log_mul hq0.ne' hw.ne'] at f3 k1
      rw [log_mul hp0.ne' hw.ne'] at g3 k2
      have k3 := log_le_log hη ht.1.1
      have k4 := log_le_log hη ht.1.2
      have k5 := log_nonpos hp0.le (by linarith)
      have k6 := log_nonpos hq0.le (by linarith)
      have k7 : Λ = -log η := by rw [hΛd, one_div, log_inv]
      have k8 : 0 ≤ (t.rightDepth:ℝ)*Λ := by positivity
      have k9 : 0 ≤ (u.leftDepth:ℝ)*Λ := by positivity
      rw [hc, log_div f1.ne' g1.ne', abs_le]
      constructor <;> linarith
    have hvar : variation (L ∪ Q) ≤ variation L + variation Q + c := by
      unfold variation
      rw [Finset.sum_union dis]
      have s1 (e) (he : e ∈ L) : ∑ g ∈ after (L ∪ Q) e, |log ((g.2-g.1)/(e.2-e.1))| ≤
          ∑ g ∈ after L e, |log ((g.2-g.1)/(e.2-e.1))| + if e.2 = x then c else 0 := by
        unfold after
        rw [Finset.filter_union, Finset.sum_union (dis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        refine add_le_add le_rfl ?_
        split_ifs with hx
        · have hcard : (Q.filter fun g => g.1 = e.2).card ≤ 1 := by
            refine Finset.card_le_one.2 fun y hy z hz => ?_
            obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
            obtain ⟨z1, z2⟩ := Finset.mem_filter.1 hz
            have := (b.1 y y1).2.1
            have := (b.1 z z1).2.1
            rcases b.2.1 y y1 z z1 with h | h | h
            · exact h
            · linarith
            · linarith
          refine (Finset.sum_le_card_nsmul _ _ c fun g hg => ?_).trans ?_
          · obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hg
            rw [e1 e he hx, e2 g g1 (g2.trans hx)]
          · rw [nsmul_eq_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast hcard)
        · refine (Finset.sum_eq_zero fun g hg => ?_).le
          obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hg
          exact absurd (le_antisymm (a.1 e he).2.2 (g2 ▸ (b.1 g g1).1)) hx
      have s2 (e) (he : e ∈ Q) : ∑ g ∈ after (L ∪ Q) e, |log ((g.2-g.1)/(e.2-e.1))| =
          ∑ g ∈ after Q e, |log ((g.2-g.1)/(e.2-e.1))| := by
        congr 1
        unfold after
        rw [Finset.filter_union, Finset.filter_eq_empty_iff.2, Finset.empty_union]
        intro g hg h
        have := a.1 g hg
        have := b.1 e he
        linarith
      have s3 : ∑ e ∈ L, (if e.2 = x then c else 0) ≤ c := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_of_le_one_left (abs_nonneg _) ?_
        have : (L.filter fun e => e.2 = x).card ≤ 1 := by
          refine Finset.card_le_one.2 fun y hy z hz => ?_
          obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
          obtain ⟨z1, z2⟩ := Finset.mem_filter.1 hz
          have := (a.1 y y1).2.1
          have := (a.1 z z1).2.1
          rcases a.2.1 y y1 z z1 with h | h | h
          · exact h
          · linarith
          · linarith
        exact_mod_cast this
      have s4 := Finset.sum_le_sum s1
      rw [Finset.sum_add_distrib] at s4
      rw [Finset.sum_congr rfl s2]
      linarith
    have hcard : ((L ∪ Q).card:ℝ) = L.card + Q.card := by
      rw [Finset.card_union_of_disjoint dis, Nat.cast_add]
    change variation (L ∪ Q) + (((t.leftDepth+1:ℕ):ℝ)+((u.rightDepth+1:ℕ):ℝ))*Λ ≤ 4*((L ∪ Q).card-1)*Λ
    rw [hcard]
    push_cast
    linarith

/-- **Balanced trees have small log variation.** -/
theorem variation_le (hη : 0 < η) (hη1 : η ≤ 1) (ht : t.Balanced η) :
    variation (t.bins 0 1) ≤ 4*((t.bins 0 1).card-1)*log (1/η) := by
  have h1 := variation_induct hη hη1 ht zero_lt_one
  have h2 : 0 ≤ log (1/η) := log_nonneg (by rw [one_div]; exact (one_le_inv₀ hη).2 hη1)
  have h3 : 0 ≤ ((t.leftDepth:ℝ)+t.rightDepth)*log (1/η) := by positivity
  linarith

end CutTree
end OracleCount.AllowedBins
