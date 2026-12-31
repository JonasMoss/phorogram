module
public import Count.FreeCounts
import Mathlib.Tactic

/-! Partitions made by halving. A cell [l,l+h) is halved when `p l h` holds, at most d times in
a row. Everything here is proved by induction on d. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open scoped Classical in
def build (p : ℝ → ℝ → Prop) : ℕ → ℝ → ℝ → Bins
  | 0, l, h => {(l,l+h)}
  | d+1, l, h => if p l h then build p d l (h/2) ∪ build p d (l+h/2) (h/2) else {(l,l+h)}

variable {p : ℝ → ℝ → Prop} {d : ℕ} {l h : ℝ}

theorem build_in (hh : 0 < h) : ∀ e ∈ build p d l h, l ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ l+h := by
  have base : ∀ e ∈ ({(l,l+h)} : Bins), l ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ l+h := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact ⟨le_rfl, by simpa using hh, le_rfl⟩
  induction d generalizing l h with
  | zero => exact base
  | succ d ih =>
    unfold build
    split_ifs with hp
    · intro e he
      have h2 := half_pos hh
      rcases Finset.mem_union.1 he with he | he
      · have := ih h2 (fun e he => by
          rw [Finset.mem_singleton] at he; subst he; exact ⟨le_rfl, by simpa using h2, le_rfl⟩) e he
        exact ⟨this.1, this.2.1, by linarith⟩
      · have := ih h2 (fun e he => by
          rw [Finset.mem_singleton] at he; subst he; exact ⟨le_rfl, by simpa using h2, le_rfl⟩) e he
        exact ⟨by linarith, this.2.1, by linarith⟩
    · exact base

theorem build_disjoint (hh : 0 < h) :
    Disjoint (build p d l (h/2)) (build p d (l+h/2) (h/2)) := by
  refine Finset.disjoint_left.2 fun e he he' => ?_
  have h1 := build_in (half_pos hh) e he
  have h2 := build_in (half_pos hh) e he'
  linarith

theorem build_sum (hh : 0 < h) (hp : p l h) (F : ℝ × ℝ → ℝ) :
    ∑ e ∈ build p (d+1) l h, F e =
      ∑ e ∈ build p d l (h/2), F e + ∑ e ∈ build p d (l+h/2) (h/2), F e := by
  rw [build, ite_eq_left hp, Finset.sum_union (build_disjoint hh)]

theorem build_stop (hp : ¬ p l h) : build p (d+1) l h = {(l,l+h)} := by
  rw [build, ite_eq_right hp]

theorem build_sep (hh : 0 < h) : ∀ e ∈ build p d l h, ∀ g ∈ build p d l h,
    e = g ∨ e.2 ≤ g.1 ∨ g.2 ≤ e.1 := by
  induction d generalizing l h with
  | zero => intro e he g hg; simp only [build, Finset.mem_singleton] at he hg; exact .inl (he.trans hg.symm)
  | succ d ih =>
    unfold build
    split_ifs with hp
    · intro e he g hg
      have h2 := half_pos hh
      rcases Finset.mem_union.1 he with he | he <;> rcases Finset.mem_union.1 hg with hg | hg
      · exact ih h2 e he g hg
      · exact .inr (.inl ((build_in h2 e he).2.2.trans (build_in h2 g hg).1))
      · exact .inr (.inr ((build_in h2 g hg).2.2.trans (build_in h2 e he).1))
      · exact ih h2 e he g hg
    · intro e he g hg; simp only [Finset.mem_singleton] at he hg; exact .inl (he.trans hg.symm)

theorem build_covers (hh : 0 < h) {t : ℝ} (ht : t ∈ Ico l (l+h)) :
    ∃ e ∈ build p d l h, t ∈ Ico e.1 e.2 := by
  induction d generalizing l h with
  | zero => exact ⟨_, Finset.mem_singleton_self _, ht⟩
  | succ d ih =>
    unfold build
    split_ifs with hp
    · have h2 := half_pos hh
      rcases lt_or_ge t (l+h/2) with h' | h'
      · obtain ⟨e, he, h3⟩ := ih h2 ⟨ht.1, h'⟩
        exact ⟨e, Finset.mem_union_left _ he, h3⟩
      · obtain ⟨e, he, h3⟩ := ih h2 (l := l+h/2) ⟨h', by linarith [ht.2]⟩
        exact ⟨e, Finset.mem_union_right _ he, h3⟩
    · exact ⟨_, Finset.mem_singleton_self _, ht⟩

theorem build_free : FreePartition (build p d 0 1) where
  proper e he := by simpa using build_in (p := p) (d := d) zero_lt_one e he
  knots _ _ := ⟨trivial, trivial⟩
  sep := build_sep zero_lt_one
  covers t ht := build_covers zero_lt_one (by simpa using ht)

/-- No cell of the result should have been halved, if short cells never are. -/
theorem build_final {s : ℝ} (hs : ∀ l h, h ≤ s → ¬ p l h) (hd : h/2^d ≤ s) :
    ∀ e ∈ build p d l h, ¬ p e.1 (e.2-e.1) := by
  induction d generalizing l h with
  | zero =>
    intro e he
    rw [build, Finset.mem_singleton] at he
    subst he
    simpa using hs l h (by simpa using hd)
  | succ d ih =>
    have hd' : h/2/2^d ≤ s := by rwa [div_div, ← pow_succ']
    unfold build
    split_ifs with hp
    · intro e he
      rcases Finset.mem_union.1 he with he | he
      · exact ih hd' e he
      · exact ih hd' e he
    · intro e he
      rw [Finset.mem_singleton] at he
      subst he
      simpa using hp

/-- The increment of a path over [s,t] is paid for by the cells that meet it. -/
theorem build_path {G : ℝ → ℝ} {S : ℝ × ℝ → ℝ} (hS : ∀ e, 0 ≤ S e) (hh : 0 < h)
    (hG : ∀ e ∈ build p d l h, ∀ t ∈ Icc e.1 e.2, |G t - G e.1| ≤ S e)
    {s t : ℝ} (hs : l ≤ s) (hst : s ≤ t) (ht : t ≤ l+h) :
    |G t - G s| ≤ ∑ e ∈ (build p d l h).filter (fun e => e.1 < t ∧ s < e.2), 2 * S e := by
  have base : (∀ x ∈ Icc l (l+h), |G x - G l| ≤ S (l,l+h)) → |G t - G s| ≤
      ∑ e ∈ ({(l,l+h)} : Bins).filter (fun e => e.1 < t ∧ s < e.2), 2 * S e := by
    intro hb
    rcases hst.eq_or_lt with rfl | hst'
    · simpa using Finset.sum_nonneg fun e _ => mul_nonneg zero_le_two (hS e)
    rw [Finset.filter_true_of_mem (by
      intro e he; rw [Finset.mem_singleton] at he; subst he
      exact ⟨hs.trans_lt hst', hst'.trans_le ht⟩), Finset.sum_singleton]
    have h1 := abs_le.1 (hb t ⟨hs.trans hst, ht⟩)
    have h2 := abs_le.1 (hb s ⟨hs, hst.trans ht⟩)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  induction d generalizing l h s t with
  | zero => exact base (hG _ (Finset.mem_singleton_self _))
  | succ d ih =>
    by_cases hp : p l h
    swap
    · rw [build_stop hp] at hG ⊢
      exact base (hG _ (Finset.mem_singleton_self _))
    have h2 := half_pos hh
    have hu : build p (d+1) l h = build p d l (h/2) ∪ build p d (l+h/2) (h/2) := by
      rw [build, ite_eq_left hp]
    rw [hu] at hG
    have hl := fun e he => hG e (Finset.mem_union_left _ he)
    have hr := fun e he => hG e (Finset.mem_union_right _ he)
    have nn (A : Bins) : 0 ≤ ∑ e ∈ A, 2 * S e := Finset.sum_nonneg fun e _ => mul_nonneg zero_le_two (hS e)
    have single {l h s t : ℝ} (hs : l ≤ s) (hst : s ≤ t) (ht : t ≤ l+h)
        (hb : ∀ x ∈ Icc l (l+h), |G x - G l| ≤ S (l,l+h)) : |G t - G s| ≤
      ∑ e ∈ ({(l,l+h)} : Bins).filter (fun e => e.1 < t ∧ s < e.2), 2 * S e := by
      rcases hst.eq_or_lt with rfl | hst'
      · simpa using nn _
      rw [Finset.filter_true_of_mem (by
        intro e he; rw [Finset.mem_singleton] at he; subst he
        exact ⟨hs.trans_lt hst', hst'.trans_le ht⟩), Finset.sum_singleton]
      have h1 := abs_le.1 (hb t ⟨hs.trans hst, ht⟩)
      have h2 := abs_le.1 (hb s ⟨hs, hst.trans ht⟩)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [hu, Finset.filter_union, Finset.sum_union
      ((build_disjoint hh).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rcases le_total t (l+h/2) with h3 | h3
    · exact (ih h2 hl hs hst h3 (single hs hst h3)).trans (le_add_of_nonneg_right (nn _))
    rcases le_total (l+h/2) s with h4 | h4
    · have h5 : t ≤ l+h/2+h/2 := by linarith
      exact (ih h2 hr h4 hst h5 (single h4 hst h5)).trans (le_add_of_nonneg_left (nn _))
    have h5 : t ≤ l+h/2+h/2 := by linarith
    have a := ih h2 hl hs h4 le_rfl (single hs h4 le_rfl)
    have b := ih h2 hr le_rfl h3 h5 (single le_rfl h3 h5)
    have c : |G t - G s| ≤ |G (l+h/2) - G s| + |G t - G (l+h/2)| := by
      have := abs_add_le (G (l+h/2) - G s) (G t - G (l+h/2))
      rwa [show G (l+h/2) - G s + (G t - G (l+h/2)) = G t - G s by ring] at this
    refine c.trans (add_le_add (a.trans ?_) (b.trans ?_))
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => mul_nonneg zero_le_two (hS e)
      rw [Finset.mem_filter] at he ⊢
      exact ⟨he.1, he.2.1.trans_le h3, he.2.2⟩
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => mul_nonneg zero_le_two (hS e)
      rw [Finset.mem_filter] at he ⊢
      exact ⟨he.1, he.2.1, h4.trans_lt he.2.2⟩

end OracleCount.AllowedBins
