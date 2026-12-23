module

public import Threshold.PinPaste
import Mathlib.Tactic

/-! # Restricting a partition to an interval

The bins of a partition of [0,1] are cut at y and y'. On the regular event the cost of the new
partition of [y,y') is at most n times the loss on [y,y'), plus an error for each of the at most two
bins that are cut. For this the cut points must not be close to the ends of a cut bin. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount AlmostSure

variable {f : ℝ → ℝ} {a b c d v q y y' : ℝ} {n : ℕ} {B : Bins} {X : Fin n → ℝ}

/-! ### The restriction -/

/-- The bins of B that meet [a,b). -/
def clipSource (a b : ℝ) (B : Bins) : Bins := B.filter fun e => max a e.1 < min b e.2

/-- The nonempty intersections of [a,b) with the bins of B. -/
def clipBins (a b : ℝ) (B : Bins) : Bins := (clipSource a b B).image fun e => (max a e.1, min b e.2)

theorem mem_clip {i : ℝ × ℝ} : i ∈ clipBins a b B ↔
    ∃ e ∈ B, max a e.1 < min b e.2 ∧ (max a e.1, min b e.2) = i := by
  simp only [clipBins, clipSource, Finset.mem_image, Finset.mem_filter, and_assoc]

theorem clip_part (hB : PartOn c d B) (hc : c ≤ a) (hd : b ≤ d) :
    PartOn a b (clipBins a b B) := by
  refine ⟨fun i hi => ?_, fun i hi j hj => ?_, fun x hx => ?_⟩
  · obtain ⟨e, he, h1, rfl⟩ := mem_clip.mp hi
    exact ⟨le_max_left _ _, h1, min_le_left _ _⟩
  · obtain ⟨e, he, h1, rfl⟩ := mem_clip.mp hi
    obtain ⟨e', he', h2, rfl⟩ := mem_clip.mp hj
    rcases hB.sep e he e' he' with h3 | h3 | h3
    · exact Or.inl (by rw [h3])
    · exact Or.inr (Or.inl ((min_le_right _ _).trans (h3.trans (le_max_right _ _))))
    · exact Or.inr (Or.inr ((min_le_right _ _).trans (h3.trans (le_max_right _ _))))
  · obtain ⟨e, he, h1⟩ := hB.covers x ⟨hc.trans hx.1, hx.2.trans_le hd⟩
    have h2 : max a e.1 ≤ x := max_le hx.1 h1.1
    have h3 : x < min b e.2 := lt_min hx.2 h1.2
    exact ⟨_, mem_clip.mpr ⟨e, he, h2.trans_lt h3, rfl⟩, h2, h3⟩

/-- All bins that meet [y,y') begin in [a,b), except for at most one. -/
theorem clip_card (hB : PartOn c d B) (hy : a ≤ y) (hy' : y' ≤ b) :
    (clipBins y y' B).card ≤ (B.filter fun e => a ≤ e.1 ∧ e.1 < b).card + 1 := by
  classical
  have h1 : clipSource y y' B ⊆ (B.filter fun e => a ≤ e.1 ∧ e.1 < b) ∪
      B.filter fun e => e.1 < a ∧ a < e.2 := by
    intro e he
    obtain ⟨he, h2⟩ := Finset.mem_filter.mp he
    obtain ⟨h3, h4⟩ := lt_min_iff.mp h2
    have h5 := (le_max_right y e.1).trans_lt h3
    have h6 := (le_max_left y e.1).trans_lt h4
    rcases le_or_gt a e.1 with h7 | h7
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h7, h5.trans_le hy'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h7, hy.trans_lt h6⟩)
  refine Finset.card_image_le.trans ((Finset.card_le_card h1).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)))
  refine Finset.card_le_one.mpr fun e he e' he' => ?_
  obtain ⟨he, h2, h3⟩ := Finset.mem_filter.mp he
  obtain ⟨he', h4, h5⟩ := Finset.mem_filter.mp he'
  rcases hB.sep e he e' he' with h6 | h6 | h6
  · exact h6
  · linarith
  · linarith

/-! ### The cut points -/

/-- The left cut point is a knot, or its bin goes on for at least v. -/
theorem exists_left (hB : FreePartition B) (hv : 0 < v) (h0 : 0 ≤ a) (h1 : a + v < 1) :
    ∃ y, a + v ≤ y ∧ y ≤ a + 2*v ∧ ∀ e ∈ B, e.1 < y → y < e.2 → y = a + v ∧ y + v ≤ e.2 := by
  obtain ⟨e₀, he₀, h2, h3⟩ := hB.covers (a+v) ⟨by linarith, h1⟩
  by_cases h4 : e₀.2 ≤ a + 2*v
  · refine ⟨e₀.2, h3.le, h4, fun e he h5 h6 => ?_⟩
    have := (hB.proper e₀ he₀).2.1
    rcases hB.sep e he e₀ he₀ with h7 | h7 | h7
    · subst h7; linarith
    · linarith
    · linarith
  · refine ⟨a+v, le_rfl, by linarith, fun e he h5 h6 => ⟨rfl, ?_⟩⟩
    rcases hB.sep e he e₀ he₀ with h7 | h7 | h7
    · subst h7; linarith
    · linarith
    · linarith

/-- The right cut point is a knot, or its bin begins at least v before. -/
theorem exists_right (hB : FreePartition B) (hv : 0 < v) (h0 : 0 ≤ b - v) (h1 : b ≤ 1) :
    ∃ y, b - 2*v ≤ y ∧ y ≤ b - v ∧ ∀ e ∈ B, e.1 < y → y < e.2 → y = b - v ∧ e.1 + v ≤ y := by
  obtain ⟨e₀, he₀, h2, h3⟩ := hB.covers (b-v) ⟨h0, by linarith⟩
  by_cases h4 : b - 2*v ≤ e₀.1
  · refine ⟨e₀.1, h4, h2, fun e he h5 h6 => ?_⟩
    have := (hB.proper e₀ he₀).2.1
    rcases hB.sep e he e₀ he₀ with h7 | h7 | h7
    · subst h7; linarith
    · linarith
    · linarith
  · refine ⟨b-v, by linarith, le_rfl, fun e he h5 h6 => ⟨rfl, ?_⟩⟩
    rcases hB.sep e he e₀ he₀ with h7 | h7 | h7
    · subst h7; linarith
    · linarith
    · linarith

/-! ### The cost -/

theorem loss_int (hf : Continuous f) (hB : FreePartition B) (X : Fin n → ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun x => (histogram X B x - f x)^2) volume a b := by
  refine (hB.integrate X (fun c z => (c - f z)^2) fun c => by fun_prop).1.mono_set ?_
  rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc ha hb

/-- The loss on a part of a bin. -/
theorem loss_part (hB : FreePartition B) (X : Fin n → ℝ) {e : ℝ × ℝ} (he : e ∈ B)
    (h1 : e.1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ e.2) :
    (∫ x in a..b, (histogram X B x - f x)^2) = ∫ x in a..b, (f x - sampleHeight X e.1 e.2)^2 := by
  rw [intervalIntegral.integral_of_le h2, intervalIntegral.integral_of_le h2,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
  simp only [hB.histogram_eq X he ⟨h1.trans hx.1, hx.2.trans_le h3⟩]
  ring

/-- The cost of the restriction to [y,y'). -/
theorem clip_cost (hf : Continuous f) (hn : 0 < n) (hv : 0 < v) (hq : 0 ≤ q)
    (hR : RegAt f n v q (draw n X)) (hB : FreePartition B) (h0 : 0 ≤ y) (hyy : y ≤ y')
    (h1 : y' ≤ 1) (hl : ∀ e ∈ B, e.1 < y → y < e.2 → y + v ≤ e.2)
    (hr : ∀ e ∈ B, e.1 < y' → y' < e.2 → e.1 + v ≤ y')
    (hlr : ∀ e ∈ B, e.1 < y → y' < e.2 → y + v ≤ y') :
    ∑ i ∈ clipBins y y' B, binCost f n (draw n X) i ≤
      n * (∫ x in y..y', (histogram X B x - f x)^2) + 2*q := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hP := clip_part (PartOn.free.mpr hB) h0 h1
  have key : ∀ i ∈ clipBins y y' B, binCost f n (draw n X) i ≤
      n * (∫ x in i.1..i.2, (histogram X B x - f x)^2) + (if i.1 = y then q else 0) +
        (if i.2 = y' then q else 0) := by
    intro i hi
    obtain ⟨e, he, h2, rfl⟩ := mem_clip.mp hi
    have q1 : 0 ≤ if (max y e.1, min y' e.2).1 = y then q else 0 := by split_ifs <;> simp [hq]
    have q2 : 0 ≤ if (max y e.1, min y' e.2).2 = y' then q else 0 := by split_ifs <;> simp [hq]
    have h3 := loss_part (f := f) hB X he (le_max_right y e.1) h2.le (min_le_right y' e.2)
    have hp := hB.proper e he
    by_cases hw : y ≤ e.1 ∧ e.2 ≤ y'
    · have h4 : binCost f n (draw n X) (max y e.1, min y' e.2) =
          n * ∫ x in max y e.1..min y' e.2, (histogram X B x - f x)^2 := by
        rw [h3, max_eq_right hw.1, min_eq_right hw.2, binCost, cnt_draw,
          mul_div_mul_left _ _ hn']
        rfl
      linarith
    · have h4 : v ≤ min y' e.2 - max y e.1 := by
        obtain ⟨h5, h6⟩ := lt_min_iff.mp h2
        have h7 := (le_max_right y e.1).trans_lt h5
        have h8 := (le_max_left y e.1).trans_lt h6
        rcases le_or_gt y e.1 with h9 | h9
        · have h10 : y' < e.2 := not_le.mp fun h => hw ⟨h9, h⟩
          rw [max_eq_right h9, min_eq_left h10.le]
          linarith [hr e he h7 h10]
        · rw [max_eq_left h9.le]
          rcases le_or_gt e.2 y' with h10 | h10
          · rw [min_eq_right h10]; linarith [hl e he h9 h8]
          · rw [min_eq_left h10.le]; linarith [hlr e he h9 h10]
      have h5 := binCost_le hf hn hv hR (h0.trans (le_max_left y e.1))
        ((min_le_left y' e.2).trans h1) h4
      have h6 := freeCost_le_const hf n le_rfl h2.le le_rfl (sampleHeight X e.1 e.2)
      rw [← h3] at h6
      have h7 : q ≤ (if (max y e.1, min y' e.2).1 = y then q else 0) +
          if (max y e.1, min y' e.2).2 = y' then q else 0 := by
        rcases le_or_gt y e.1 with h9 | h9
        · have h10 : y' < e.2 := not_le.mp fun h => hw ⟨h9, h⟩
          rw [ite_eq_left (c := (max y e.1, min y' e.2).2 = y') (min_eq_left h10.le)]
          linarith
        · rw [ite_eq_left (c := (max y e.1, min y' e.2).1 = y) (max_eq_left h9.le)]
          linarith
      linarith
  have one (p : ℝ × ℝ → Prop) [DecidablePred p]
      (hp : ∀ i ∈ clipBins y y' B, ∀ j ∈ clipBins y y' B, p i → p j → i = j) :
      ∑ i ∈ clipBins y y' B, (if p i then q else 0) ≤ q := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : (((clipBins y y' B).filter p).card : ℝ) ≤ 1 := by
      exact_mod_cast Finset.card_le_one.mpr fun i hi j hj => hp i (Finset.mem_filter.mp hi).1 j
        (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    nlinarith
  have s1 := one (fun i => i.1 = y) fun i hi j hj h2 h3 => by
    have h4 := (hP.proper i hi).2.1
    have h5 := (hP.proper j hj).2.1
    rcases hP.sep i hi j hj with h | h | h
    · exact h
    · linarith
    · linarith
  have s2 := one (fun i => i.2 = y') fun i hi j hj h2 h3 => by
    have h4 := (hP.proper i hi).2.1
    have h5 := (hP.proper j hj).2.1
    rcases hP.sep i hi j hj with h | h | h
    · exact h
    · linarith
    · linarith
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hP.sum_integral hyy (loss_int hf hB X h0 hyy h1)]
  linarith

end OracleCount.Threshold
