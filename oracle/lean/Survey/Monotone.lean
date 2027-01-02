import Survey.Attainment
import Survey.Oracle

/-! # Monotone densities

Let `g` be a function that increases, or one that decreases, such as the density itself. The histogram of a sample
that is closest to `g` then does so too, without being asked to. If two neighbouring bins were in the wrong order, one
bin in their place would be closer to `g`.

* `closest_monotone`: this holds in every class of partitions in which neighbouring bins may be joined.
* `joins_partitions`, `joins_atMost`, `joins_edgesIn`: such classes.
* `monotone_free`: so a demand for a monotone histogram costs the oracle nothing, at any sample.
* `monotone_rule`: a rule from the sample alone. It always gives a monotone histogram and has the risk of the oracle for
  every monotone density. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
open OracleCount OracleCount.GeneralPilot
variable {n : ℕ} {f g : ℝ → ℝ} {τ : ℝ} {P : Set Bins} {B : Bins} {X : Sample n} {l m r x : ℝ}

/-- The partition with one bin [l,r) in place of the two bins [l,m) and [m,r). -/
def join (B : Bins) (l m r : ℝ) : Bins := insert (l, r) ((B.erase (l, m)).erase (m, r))

/-- In a partition of the class, two neighbouring bins may be joined. -/
def Joins (P : Set Bins) : Prop := ∀ B ∈ P, ∀ l m r, (l, m) ∈ B → (m, r) ∈ B → join B l m r ∈ P

/-- The partitions of a class whose histogram of this sample increases on [0,1). -/
def increasing (P : Set Bins) (X : Sample n) : Set Bins := {B | B ∈ P ∧ MonotoneOn (hist X B) (Ico 0 1)}

/-- The partitions of a class whose histogram of this sample decreases on [0,1). -/
def decreasing (P : Set Bins) (X : Sample n) : Set Bins := {B | B ∈ P ∧ AntitoneOn (hist X B) (Ico 0 1)}

/-! ## Joining two bins -/

theorem IsPartition.join (h : IsPartition B) (h1 : (l, m) ∈ B) (h2 : (m, r) ∈ B) :
    IsPartition (join B l m r) := by
  have a1 := h.proper _ h1
  have a2 := h.proper _ h2
  simp only at a1 a2
  refine ⟨fun e he => ?_, fun x hx => ?_⟩
  · rcases Finset.mem_insert.1 he with rfl | he
    · exact ⟨a1.1, a1.2.1.trans a2.2.1, a2.2.2⟩
    · exact h.proper e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
  · obtain ⟨e, ⟨he, hxe⟩, hu⟩ := h.cover x hx
    have key : x ∈ Ico l r ↔ e = (l, m) ∨ e = (m, r) := by
      constructor
      · intro hx'
        rcases lt_or_ge x m with hm | hm
        · exact .inl (hu _ ⟨h1, hx'.1, hm⟩).symm
        · exact .inr (hu _ ⟨h2, hm, hx'.2⟩).symm
      · rintro (rfl | rfl)
        · exact ⟨hxe.1, hxe.2.trans a2.2.1⟩
        · exact ⟨a1.2.1.le.trans hxe.1, hxe.2⟩
    by_cases hl : x ∈ Ico l r
    · refine ⟨(l, r), ⟨Finset.mem_insert_self _ _, hl⟩, fun d ⟨hd, hxd⟩ => ?_⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · rfl
      · obtain ⟨h3, hd⟩ := Finset.mem_erase.1 hd
        obtain ⟨h4, hd⟩ := Finset.mem_erase.1 hd
        have := hu d ⟨hd, hxd⟩
        subst this
        rcases key.1 hl with h5 | h5
        · exact absurd h5 h4
        · exact absurd h5 h3
    · have h3 := not_or.1 (mt key.2 hl)
      refine ⟨e, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h3.2, Finset.mem_erase.2 ⟨h3.1, he⟩⟩), hxe⟩,
        fun d ⟨hd, hxd⟩ => ?_⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact absurd hxd hl
      · exact hu d ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd), hxd⟩

theorem card_join (h : IsPartition B) (h1 : (l, m) ∈ B) (h2 : (m, r) ∈ B) : (join B l m r).card < B.card := by
  have h3 : (m, r) ∈ B.erase (l, m) :=
    Finset.mem_erase.2 ⟨fun h4 => (h.proper _ h1).2.1.ne (Prod.ext_iff.1 h4).1.symm, h2⟩
  have h4 := Finset.card_insert_le (l, r) ((B.erase (l, m)).erase (m, r))
  have h5 := Finset.card_erase_lt_of_mem h3
  have h6 := Finset.card_erase_lt_of_mem h1
  unfold join; omega

theorem joins_partitions : Joins partitions := fun _ hB _ _ _ h1 h2 => IsPartition.join hB h1 h2

theorem joins_atMost (K : ℕ) : Joins (atMost K) := fun _ hB _ _ _ h1 h2 =>
  ⟨hB.1.join h1 h2, (card_join hB.1 h1 h2).le.trans hB.2⟩

theorem joins_edgesIn (S : Set ℝ) : Joins (edgesIn S) := fun B hB l m r h1 h2 => by
  refine ⟨hB.1.join h1 h2, fun e he => ?_⟩
  rcases Finset.mem_insert.1 he with rfl | he
  · exact ⟨(hB.2 _ h1).1, (hB.2 _ h2).2⟩
  · exact hB.2 e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))

/-- The height of the histogram on a bin. -/
theorem hist_on (h : IsPartition B) {e : ℝ × ℝ} (he : e ∈ B) (hx : x ∈ Ico e.1 e.2) :
    hist X B x = sampleMass X e.1 e.2 / (e.2 - e.1) := by
  have h0 := h.proper e he
  rw [hist, Finset.sum_eq_single_of_mem e he fun d hd hde => ?_, indicator_of_mem hx, ← count_eq, div_div]
  refine indicator_of_notMem (fun hxd => hde ?_) _
  exact (h.cover x ⟨h0.1.trans hx.1, hx.2.trans_le h0.2.2⟩).unique ⟨hd, hxd⟩ ⟨he, hx⟩

theorem key_real {a b H H₁ H₂ G₁ G₂ c : ℝ} (ha : 0 < a) (hb : 0 < b) (hH : (a + b) * H = a * H₁ + b * H₂)
    (h : H₂ < H₁) (h1 : G₁ ≤ a * c) (h2 : b * c ≤ G₂) :
    (H^2 - H₁^2) * a - 2 * (H - H₁) * G₁ + ((H^2 - H₂^2) * b - 2 * (H - H₂) * G₂) < 0 := by
  have e1 : (a + b) * (H₁ - H) = b * (H₁ - H₂) := by linarith
  have e2 : (a + b) * (H - H₂) = a * (H₁ - H₂) := by linarith
  have p1 : 0 < H₁ - H := pos_of_mul_pos_right (e1 ▸ mul_pos hb (sub_pos.2 h)) (by positivity)
  have p2 : 0 < H - H₂ := pos_of_mul_pos_right (e2 ▸ mul_pos ha (sub_pos.2 h)) (by positivity)
  have q1 := mul_le_mul_of_nonneg_left h1 p1.le
  have q2 := mul_le_mul_of_nonneg_left h2 p2.le
  have e3 : a * (H₁ - H) = b * (H - H₂) := by linarith
  have e4 : (H₁ - H) * (a * c) = (H - H₂) * (b * c) := by linear_combination c * e3
  have e5 : (H^2 - H₁^2) * a + (H^2 - H₂^2) * b = -(a * (H₁ - H)^2 + b * (H - H₂)^2) := by
    linear_combination (-2 * H) * e3
  have : 0 < a * (H₁ - H)^2 + b * (H - H₂)^2 := by positivity
  nlinarith

/-- What joining two bins does to the loss. -/
theorem loss_join (h : IsPartition B) (hg : IntervalIntegrable g volume 0 1) (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume 0 1)
    (h1 : (l, m) ∈ B) (h2 : (m, r) ∈ B) {H H₁ H₂ : ℝ} (e0 : H = sampleMass X l r / (r - l))
    (e1 : H₁ = sampleMass X l m / (m - l)) (e2 : H₂ = sampleMass X m r / (r - m)) :
    loss g (hist X (join B l m r)) = loss g (hist X B) +
      ((H^2 - H₁^2) * (m - l) - 2 * (H - H₁) * ∫ x in l..m, g x) +
      ((H^2 - H₂^2) * (r - m) - 2 * (H - H₂) * ∫ x in m..r, g x) := by
  have a1 := h.proper _ h1
  have a2 := h.proper _ h2
  simp only at a1 a2
  have hj := h.join h1 h2
  have hlr : (l, r) ∈ join B l m r := Finset.mem_insert_self _ _
  let F (c d : ℝ) (x : ℝ) : ℝ := (c^2 - d^2) - 2 * (c - d) * g x
  have hF (c d : ℝ) : IntervalIntegrable (F c d) volume 0 1 := intervalIntegrable_const.sub (hg.const_mul _)
  have hi (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (c d : ℝ) :
      IntervalIntegrable ((Ico a b).indicator (F c d)) volume 0 1 ∧
      ∫ x in (0:ℝ)..1, (Ico a b).indicator (F c d) x = (c^2 - d^2) * (b - a) - 2 * (c - d) * ∫ x in a..b, g x := by
    have hs : Ico a b ⊆ Ico 0 1 := Ico_subset_Ico ha hb
    have hsub : uIcc a b ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at *
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hF c d)).indicator measurableSet_Ico
    · rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
        setIntegral_indicator measurableSet_Ico, inter_eq_right.2 hs, integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_sub (by simp)
          ((hg.mono_set hsub).const_mul _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        smul_eq_mul]
      ring
  obtain ⟨i1, j1⟩ := hi l m a1.1 a1.2.1 a1.2.2 H H₁
  obtain ⟨i2, j2⟩ := hi m r a2.1 a2.2.1 a2.2.2 H H₂
  have hB : IntervalIntegrable (fun x => (hist X B x - g x)^2) volume 0 1 := by
    have hm : MemLp g 2 (volume.restrict (Ioc 0 1)) := by
      refine (memLp_two_iff_integrable_sq ?_).2 ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hg2)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hg).aestronglyMeasurable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have h3 : MemLp (hist X B) 2 (volume.restrict (Ioc 0 1)) := by rw [hist_eq]; exact histogram_memLp X B
    exact (h3.sub hm).integrable_sq
  rw [← j1, ← j2, loss, loss, ← intervalIntegral.integral_add hB i1,
    ← intervalIntegral.integral_add (hB.add i1) i2]
  have hne : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hne] with x hx1 hx
  rw [uIoc_of_le zero_le_one] at hx
  have hx0 : x ∈ Ico (0:ℝ) 1 := ⟨hx.1.le, hx.2.lt_of_ne hx1⟩
  rcases lt_or_ge x l with hl | hl
  · have n1 : x ∉ Ico l m := fun h => hl.not_ge h.1
    have n2 : x ∉ Ico m r := fun h => (hl.trans a1.2.1).not_ge h.1
    obtain ⟨e, ⟨he, hxe⟩, -⟩ := hj.cover x hx0
    have heB : e ∈ B := by
      rcases Finset.mem_insert.1 he with rfl | he
      · exact absurd hxe.1 hl.not_ge
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
    rw [hist_on hj he hxe, hist_on h heB hxe, indicator_of_notMem n1, indicator_of_notMem n2]; ring
  rcases lt_or_ge x m with hm | hm
  · have n2 : x ∉ Ico m r := fun h => hm.not_ge h.1
    rw [hist_on hj hlr ⟨hl, hm.trans a2.2.1⟩, hist_on h h1 ⟨hl, hm⟩, indicator_of_mem (show x ∈ Ico l m from ⟨hl, hm⟩),
      indicator_of_notMem n2]
    simp only [← e0, ← e1, F]; ring
  have n1 : x ∉ Ico l m := fun h => hm.not_gt h.2
  rcases lt_or_ge x r with hr | hr
  · rw [hist_on hj hlr ⟨hl, hr⟩, hist_on h h2 ⟨hm, hr⟩, indicator_of_mem (show x ∈ Ico m r from ⟨hm, hr⟩),
      indicator_of_notMem n1]
    simp only [← e0, ← e2, F]; ring
  · have n2 : x ∉ Ico m r := fun h => hr.not_gt h.2
    obtain ⟨e, ⟨he, hxe⟩, -⟩ := hj.cover x hx0
    have heB : e ∈ B := by
      rcases Finset.mem_insert.1 he with rfl | he
      · exact absurd hxe.2 hr.not_gt
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
    rw [hist_on hj he hxe, hist_on h heB hxe, indicator_of_notMem n1, indicator_of_notMem n2]; ring

/-! ## Increasing and decreasing at once

`s` is 1 for an increasing function and -1 for a decreasing one. -/

/-- `s * g` increases on `A`. -/
def Ordered (s : ℝ) (g : ℝ → ℝ) (A : Set ℝ) : Prop := ∀ x ∈ A, ∀ y ∈ A, x ≤ y → s * g x ≤ s * g y

theorem ordered_one {A : Set ℝ} : Ordered 1 g A ↔ MonotoneOn g A := by
  simp only [Ordered, one_mul]; exact ⟨fun h x hx y hy => h x hx y hy, fun h x hx y hy => h hx hy⟩

theorem ordered_neg {A : Set ℝ} : Ordered (-1) g A ↔ AntitoneOn g A := by
  simp only [Ordered, neg_one_mul, neg_le_neg_iff]
  exact ⟨fun h x hx y hy => h x hx y hy, fun h x hx y hy => h hx hy⟩

/-- A monotone function is bounded, so it is square integrable. -/
theorem Ordered.integrable {s : ℝ} (hs : s = 1 ∨ s = -1) (h : Ordered s g (Icc 0 1)) :
    IntervalIntegrable g volume 0 1 ∧ IntervalIntegrable (fun x => g x ^ 2) volume 0 1 := by
  have h0 : IntervalIntegrable g volume 0 1 := by
    rw [← uIcc_of_le zero_le_one] at h
    rcases hs with rfl | rfl
    · exact (ordered_one.1 h).intervalIntegrable
    · exact (ordered_neg.1 h).intervalIntegrable
  refine ⟨h0, ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h0 ⊢
  refine Integrable.mono' (integrable_const ((|g 0| + |g 1|)^2)) (h0.aestronglyMeasurable.pow 2)
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun x hx => ?_))
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have a1 := h 0 (by simp) x hx' hx'.1
  have a2 := h x hx' 1 (by simp) hx'.2
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ?_) 2
  have := neg_abs_le (g 0); have := le_abs_self (g 0); have := neg_abs_le (g 1); have := le_abs_self (g 1)
  have := abs_nonneg (g 0); have := abs_nonneg (g 1)
  rcases hs with rfl | rfl <;> constructor <;> linarith

/-- Two neighbouring bins in the wrong order are worse than one bin in their place. -/
theorem join_lt {s : ℝ} (hs : s = 1 ∨ s = -1) (hg : Ordered s g (Icc 0 1)) (h : IsPartition B)
    (h1 : (l, m) ∈ B) (h2 : (m, r) ∈ B)
    (hw : s * (sampleMass X m r / (r - m)) < s * (sampleMass X l m / (m - l))) :
    loss g (hist X (join B l m r)) < loss g (hist X B) := by
  have a1 := h.proper _ h1
  have a2 := h.proper _ h2
  simp only at a1 a2
  obtain ⟨i1, i2⟩ := hg.integrable hs
  have ha := sub_pos.2 a1.2.1
  have hb := sub_pos.2 a2.2.1
  rw [loss_join (X := X) h i1 i2 h1 h2 rfl rfl rfl]
  set H₁ := sampleMass X l m / (m - l) with e1
  set H₂ := sampleMass X m r / (r - m) with e2
  set H := sampleMass X l r / (r - l) with e0
  have hH : ((m - l) + (r - m)) * H = (m - l) * H₁ + (r - m) * H₂ := by
    rw [e0, e1, e2, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne', sampleMass_split X a1.2.1.le a2.2.1.le,
      show (m - l) + (r - m) = r - l by ring, mul_div_cancel₀ _ (sub_pos.2 (a1.2.1.trans a2.2.1)).ne']
  have sub1 : IntervalIntegrable g volume l m := i1.mono_set (by
    rw [uIcc_of_le a1.2.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc a1.1 a1.2.2)
  have sub2 : IntervalIntegrable g volume m r := i1.mono_set (by
    rw [uIcc_of_le a2.2.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc a2.1 a2.2.2)
  have hm : m ∈ Icc (0:ℝ) 1 := ⟨a2.1, a1.2.2⟩
  have g1 : s * ∫ x in l..m, g x ≤ (m - l) * (s * g m) := by
    rw [← intervalIntegral.integral_const_mul, ← smul_eq_mul (m - l), ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on a1.2.1.le (sub1.const_mul _) (by simp)
      fun x hx => hg x ⟨a1.1.trans hx.1, hx.2.trans a1.2.2⟩ m hm hx.2
  have g2 : (r - m) * (s * g m) ≤ s * ∫ x in m..r, g x := by
    rw [← intervalIntegral.integral_const_mul, ← smul_eq_mul (r - m), ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on a2.2.1.le (by simp) (sub2.const_mul _)
      fun x hx => hg m hm x ⟨a2.1.trans hx.1, hx.2.trans a2.2.2⟩ hx.1
  have hk := key_real (H := s * H) ha hb (by linear_combination s * hH) hw g1 g2
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have e : ((s*H)^2 - (s*H₁)^2) * (m - l) - 2 * (s*H - s*H₁) * (s * ∫ x in l..m, g x) +
      (((s*H)^2 - (s*H₂)^2) * (r - m) - 2 * (s*H - s*H₂) * (s * ∫ x in m..r, g x)) =
      (H^2 - H₁^2) * (m - l) - 2 * (H - H₁) * (∫ x in l..m, g x) +
      ((H^2 - H₂^2) * (r - m) - 2 * (H - H₂) * ∫ x in m..r, g x) := by
    linear_combination ((H^2 - H₁^2) * (m - l) - 2 * (H - H₁) * (∫ x in l..m, g x) +
      ((H^2 - H₂^2) * (r - m) - 2 * (H - H₂) * ∫ x in m..r, g x)) * hs2
  rw [e] at hk
  linarith

/-- If all neighbours are in the right order, so is the histogram. -/
theorem ordered_of_neighbours {s : ℝ} (h : IsPartition B)
    (hn : ∀ l m r, (l, m) ∈ B → (m, r) ∈ B →
      s * (sampleMass X l m / (m - l)) ≤ s * (sampleMass X m r / (r - m))) :
    Ordered s (hist X B) (Ico 0 1) := by
  have sep {e d : ℝ × ℝ} {y : ℝ} (he : e ∈ B) (hd : d ∈ B) (h1 : y ∈ Ico e.1 e.2) (h2 : y ∈ Ico d.1 d.2) : e = d :=
    (h.cover y ⟨(h.proper e he).1.trans h1.1, h1.2.trans_le (h.proper e he).2.2⟩).unique ⟨he, h1⟩ ⟨hd, h2⟩
  have main (k : ℕ) : ∀ d ∈ B, (B.filter fun c => c.1 < d.1).card ≤ k → ∀ e ∈ B, e.1 ≤ d.1 →
      s * (sampleMass X e.1 e.2 / (e.2 - e.1)) ≤ s * (sampleMass X d.1 d.2 / (d.2 - d.1)) := by
    induction k with
    | zero =>
      intro d hd hk e he hed
      have h1 : ¬ e.1 < d.1 := fun h1 =>
        (Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, h1⟩⟩).ne' (Nat.le_zero.1 hk)
      have h2 : e.1 = d.1 := le_antisymm hed (not_lt.1 h1)
      rw [sep he hd ⟨le_rfl, (h.proper e he).2.1⟩ ⟨h2.ge, h2 ▸ (h.proper d hd).2.1⟩]
    | succ k ih =>
      intro d hd hk e he hed
      rcases hed.eq_or_lt with h2 | h2
      · rw [sep he hd ⟨le_rfl, (h.proper e he).2.1⟩ ⟨h2.ge, h2 ▸ (h.proper d hd).2.1⟩]
      obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image (B.filter fun c => c.1 < d.1) Prod.fst
        ⟨e, Finset.mem_filter.2 ⟨he, h2⟩⟩
      obtain ⟨hc, hcd⟩ := Finset.mem_filter.1 hc
      have pc := h.proper c hc
      have pd := h.proper d hd
      have h3 : c.2 = d.1 := by
        refine le_antisymm (not_lt.1 fun h4 => ?_) (not_lt.1 fun h4 => ?_)
        · exact hcd.ne (congrArg Prod.fst (sep hc hd ⟨hcd.le, h4⟩ ⟨le_rfl, pd.2.1⟩))
        · obtain ⟨b, ⟨hb, hcb⟩, -⟩ := h.cover c.2 ⟨pc.1.trans pc.2.1.le, h4.trans (pd.2.1.trans_le pd.2.2)⟩
          have h5 := hmax b (Finset.mem_filter.2 ⟨hb, hcb.1.trans_lt h4⟩)
          have h6 := sep hc hb ⟨le_rfl, pc.2.1⟩ ⟨h5, pc.2.1.trans hcb.2⟩
          rw [← h6] at hcb
          exact hcb.2.false
      have h4 : (B.filter fun b => b.1 < c.1).card ≤ k := by
        refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hk)
        refine (Finset.ssubset_iff_of_subset fun b hb => ?_).2 ⟨c, Finset.mem_filter.2 ⟨hc, hcd⟩, by simp⟩
        obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
        exact Finset.mem_filter.2 ⟨b1, b2.trans hcd⟩
      refine (ih c hc h4 e he (hmax e (Finset.mem_filter.2 ⟨he, h2⟩))).trans ?_
      have h5 := hn c.1 c.2 d.2 hc (h3 ▸ hd)
      rw [h3] at h5 ⊢
      exact h5
  intro x hx y hy hxy
  obtain ⟨e, ⟨he, hxe⟩, -⟩ := h.cover x hx
  obtain ⟨d, ⟨hd, hyd⟩, -⟩ := h.cover y hy
  rw [hist_on h he hxe, hist_on h hd hyd]
  refine main _ d hd le_rfl e he (not_lt.1 fun h1 => ?_)
  have := sep hd he ⟨h1.le, (hxe.1.trans hxy).trans_lt hyd.2⟩ ⟨le_rfl, (h.proper e he).2.1⟩
  exact h1.ne (congrArg Prod.fst this)

/-- A histogram in the wrong order can be improved. -/
theorem exists_lt {s : ℝ} (hs : s = 1 ∨ s = -1) (hg : Ordered s g (Icc 0 1)) (hP : Joins P) (hB : B ∈ P)
    (h : IsPartition B) (ho : ¬ Ordered s (hist X B) (Ico 0 1)) :
    ∃ D ∈ P, IsPartition D ∧ D.card < B.card ∧ loss g (hist X D) < loss g (hist X B) := by
  by_contra! hc
  refine ho (ordered_of_neighbours h fun l m r h1 h2 => not_lt.1 fun h3 => ?_)
  exact (hc _ (hP B hB l m r h1 h2) (h.join h1 h2) (card_join h h1 h2)).not_gt (join_lt hs hg h h1 h2 h3)

/-- Joining bins leads to a histogram in the right order that is at least as close. -/
theorem exists_ordered {s : ℝ} (hs : s = 1 ∨ s = -1) (hg : Ordered s g (Icc 0 1)) (hP : Joins P) (k : ℕ) :
    ∀ B ∈ P, IsPartition B → B.card ≤ k →
      ∃ D ∈ P, Ordered s (hist X D) (Ico 0 1) ∧ loss g (hist X D) ≤ loss g (hist X B) := by
  induction k with
  | zero =>
    intro B hB h hk
    by_contra! hc
    obtain ⟨D, -, -, h1, -⟩ := exists_lt (X := X) hs hg hP hB h fun h1 => (hc B hB h1).false
    omega
  | succ k ih =>
    intro B hB h hk
    by_cases ho : Ordered s (hist X B) (Ico 0 1)
    · exact ⟨B, hB, ho, le_rfl⟩
    obtain ⟨D, h1, h2, h3, h4⟩ := exists_lt hs hg hP hB h ho
    obtain ⟨E, h5, h6, h7⟩ := ih D h1 h2 (by omega)
    exact ⟨E, h5, h6, h7.trans h4.le⟩

/-! ## The closest histogram is monotone -/

/-- A demand that holds for a histogram of the class that is at least as close does not raise the least loss. -/
theorem best_sub {A : Set Bins} (hA : A ⊆ P)
    (h : ∀ B ∈ P, ∃ D ∈ A, loss g (hist X D) ≤ loss g (hist X B)) : best A g X = best P g X := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · rw [subset_empty_iff.1 hA]
  obtain ⟨B, hB⟩ := hne
  obtain ⟨D, hD, -⟩ := h B hB
  have : Nonempty P := ⟨B, hB⟩
  have : Nonempty A := ⟨D, hD⟩
  refine le_antisymm (le_ciInf fun B => ?_) (le_ciInf fun D => best_le g X (hA D.2))
  obtain ⟨D, hD, h1⟩ := h B B.2
  exact (best_le g X hD).trans h1

/-- **A monotone function has a monotone closest histogram.** Take a class of partitions in which neighbouring bins may be
joined. If `g` increases on [0,1], so does every histogram of the class that is closest to `g`. If `g` decreases, so does
every closest histogram. This holds at every sample. Here `g` can be the density, or an estimate of it. -/
theorem closest_monotone (hP : Joins P) (h1 : P ⊆ partitions) (h : Closest P g X B 0) :
    (MonotoneOn g (Icc 0 1) → MonotoneOn (hist X B) (Ico 0 1)) ∧
      (AntitoneOn g (Icc 0 1) → AntitoneOn (hist X B) (Ico 0 1)) := by
  have main {s : ℝ} (hs : s = 1 ∨ s = -1) (hg : Ordered s g (Icc 0 1)) : Ordered s (hist X B) (Ico 0 1) := by
    by_contra ho
    obtain ⟨D, hD, -, -, h2⟩ := exists_lt hs hg hP h.1 (h1 h.1) ho
    have := h.2 D hD
    linarith
  exact ⟨fun hg => ordered_one.1 (main (.inl rfl) (ordered_one.2 hg)),
    fun hg => ordered_neg.1 (main (.inr rfl) (ordered_neg.2 hg))⟩

/-- **The demand for a monotone histogram is free.** If `g` increases, the least loss over the increasing histograms of
such a class is the least loss over the class, at every sample. The same for decreasing. With `g` the density and all
partitions this is the loss of the oracle. -/
theorem monotone_free (hP : Joins P) (h1 : P ⊆ partitions) (g : ℝ → ℝ) (X : Sample n) :
    (MonotoneOn g (Icc 0 1) → best (increasing P X) g X = best P g X) ∧
      (AntitoneOn g (Icc 0 1) → best (decreasing P X) g X = best P g X) := by
  refine ⟨fun hg => best_sub (fun _ h => h.1) fun B hB => ?_, fun hg => best_sub (fun _ h => h.1) fun B hB => ?_⟩
  · obtain ⟨D, h2, h3, h4⟩ := exists_ordered (X := X) (.inl rfl) (ordered_one.2 hg) hP _ B hB (h1 hB) le_rfl
    exact ⟨D, ⟨h2, ordered_one.1 h3⟩, h4⟩
  · obtain ⟨D, h2, h3, h4⟩ := exists_ordered (X := X) (.inr rfl) (ordered_neg.2 hg) hP _ B hB (h1 hB) le_rfl
    exact ⟨D, ⟨h2, ordered_neg.1 h3⟩, h4⟩

/-! ## A rule -/

/-- The histogram increases, or it decreases. -/
def IsMonotone (X : Sample n) (B : Bins) : Prop :=
  MonotoneOn (hist X B) (Ico 0 1) ∨ AntitoneOn (hist X B) (Ico 0 1)

/-- Partitions with edges in a countable set that is dense enough. -/
def countable : Set Bins := edgesIn (AlmostSure.ratKnots 0 1)

theorem countable_countable : countable.Countable := by
  have h := countable_ofPred_finite_subset ((AlmostSure.ratKnots_countable 0 1).prod (AlmostSure.ratKnots_countable 0 1))
  refine (h.preimage (f := fun B : Bins => (B : Set (ℝ × ℝ))) Finset.coe_injective).mono fun B hB => ?_
  exact ⟨B.finite_toSet, fun e he => hB.2 e he⟩

theorem countable_near (hg : Continuous g) (hn : 0 < n) (X : Sample n) (hB : IsPartition B) {e : ℝ} (he : 0 < e) :
    ∃ D ∈ countable, loss g (hist X D) ≤ loss g (hist X B) + e := by
  have hK : 0 < B.card + 1 := Nat.succ_pos _
  obtain ⟨Q, h1, ⟨h2, h3⟩, h4⟩ := (Budget.budget_lt hg hn hK X).mp
    ((Budget.budgetLoss_le g X (isPartition_iff.mp hB) (Nat.le_succ _)).trans_lt (lt_add_of_pos_right _ he))
  refine ⟨Q, ⟨isPartition_iff.mpr h2, fun d hd => ?_⟩, by rw [loss_hist, loss_hist]; exact h4.le⟩
  obtain ⟨p, rfl⟩ := h1
  simp only [Finset.mem_image] at hd
  obtain ⟨c, -, rfl⟩ := hd
  exact ⟨c.1.2, c.2.2⟩

theorem one_bin_hist (X : Sample n) : IsMonotone X {((0:ℝ), (1:ℝ))} := by
  refine .inl fun x hx y hy _ => ?_
  have h := isPartition_iff.mpr Budget.one_bin_free
  rw [hist_on h (Finset.mem_singleton_self _) hx, hist_on h (Finset.mem_singleton_self _) hy]

theorem one_bin_mem : {((0:ℝ), (1:ℝ))} ∈ countable := by
  refine ⟨isPartition_iff.mpr Budget.one_bin_free, fun e he => ?_⟩
  rw [Finset.mem_singleton.1 he]
  exact ⟨.inl (.inl rfl), .inl (.inr rfl)⟩

theorem measurable_isMonotone (B : Bins) : MeasurableSet {X : Sample n | IsMonotone X B} := by
  let c (X : Sample n) (e : B) : ℕ := count X e
  have hc : Measurable c := by
    refine Measurable.of_eval fun e => ?_
    simp only [c, count, Finset.card_filter]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_Ico.preimage (measurable_pi_apply i)) measurable_const measurable_const
  have e : {X : Sample n | IsMonotone X B} = c ⁻¹' (c '' {X | IsMonotone X B}) := by
    refine Subset.antisymm (subset_preimage_image _ _) fun X ⟨Y, hY, hXY⟩ => ?_
    have h1 : hist Y B = hist X B := by
      funext x
      refine Finset.sum_congr rfl fun e he => ?_
      have : count Y e = count X e := congrFun hXY ⟨e, he⟩
      rw [this]
    simpa only [mem_ofPred_eq, IsMonotone, h1] using hY
  rw [e]
  exact hc (to_countable _).measurableSet

/-- The monotone histogram that is closest to the spline can be chosen as a measurable function of the sample. -/
theorem exists_monotone_closest (n : ℕ) : ∃ B : Sample n → Bins, (∀ X, B X ∈ countable ∧ IsMonotone X (B X)) ∧
    (∀ b, MeasurableSet {X | B X = b}) ∧
    (0 < n → ∀ X, Closest {D | D ∈ countable ∧ IsMonotone X D} (spline n X) X (B X) ((n:ℝ)^(-3:ℝ))) := by
  classical
  have hq := isPilot_iff.mp spline_isPilot n
  let t : ℝ := if n = 0 then 1 else (n:ℝ)^(-3:ℝ)
  have ht0 : 0 < t := by
    by_cases hn : n = 0
    · simp [t, hn]
    · simpa [t, hn] using Real.rpow_pos_of_pos (show (0:ℝ) < n by positivity) (-3)
  have := countable_countable.to_subtype
  have : Nonempty countable := ⟨_, one_bin_mem⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat countable
  have hex (X : Sample n) : ∃ k, IsMonotone X (u k) ∧ ∀ j, IsMonotone X (u j) →
      loss (spline n X) (hist X (u k)) ≤ loss (spline n X) (hist X (u j)) + t := by
    let A : Set Bins := {D | D ∈ countable ∧ IsMonotone X D}
    have : Nonempty A := ⟨_, one_bin_mem, one_bin_hist X⟩
    obtain ⟨D, hD⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (best A (spline n X) X) ht0)
    obtain ⟨k, hk⟩ := hu ⟨D, D.2.1⟩
    refine ⟨k, by rw [hk]; exact D.2.2, fun j hj => ?_⟩
    rw [hk]
    exact hD.le.trans (add_le_add (best_le _ X ⟨(u j).2, hj⟩) le_rfl)
  have hl (D : Bins) : Measurable fun X => loss (spline n X) (hist X D) := by
    simp only [loss_hist]; exact measurable_histLoss hq.meas D
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun k => by
    have e : {X | IsMonotone X (u k) ∧ ∀ j, IsMonotone X (u j) →
        loss (spline n X) (hist X (u k)) ≤ loss (spline n X) (hist X (u j)) + t} =
        {X | IsMonotone X (u k)} ∩ ⋂ j, ({X | IsMonotone X (u j)}ᶜ ∪
          {X | loss (spline n X) (hist X (u k)) ≤ loss (spline n X) (hist X (u j)) + t}) := by
      ext X; simp [imp_iff_not_or]
    rw [e]
    exact (measurable_isMonotone _).inter (MeasurableSet.iInter fun j => (measurable_isMonotone _).compl.union
      (measurableSet_le (hl _) ((hl _).add_const t)))
  refine ⟨fun X => u (Nat.find (hex X)), fun X => ⟨(u _).2, (Nat.find_spec (hex X)).1⟩,
    fun b => hN (MeasurableSet.of_discrete (s := {k | (u k : Bins) = b})),
    fun hn X => ⟨⟨(u _).2, (Nat.find_spec (hex X)).1⟩, fun D hD => ?_⟩⟩
  obtain ⟨j, hj⟩ := hu ⟨D, hD.1⟩
  have h1 := (Nat.find_spec (hex X)).2 j (by rw [hj]; exact hD.2)
  rw [hj] at h1
  exact h1.trans_eq (by simp [t, hn.ne'])

/-- For a monotone density the monotone histograms of the countable class come as close as all histograms. -/
theorem monotone_best_le (hf : Density f) (hm : MonotoneOn f (Icc 0 1) ∨ AntitoneOn f (Icc 0 1)) (hn : 0 < n)
    (X : Sample n) : best {D | D ∈ countable ∧ IsMonotone X D} f X ≤ oracle f X := by
  have : Nonempty partitions := ⟨⟨_, isPartition_iff.mpr Budget.one_bin_free⟩⟩
  refine le_ciInf fun B => le_of_forall_pos_le_add fun e he => ?_
  have h1 (D : Bins) : loss (ext f) (hist X D) = loss f (hist X D) := by rw [loss_hist, loss_hist, histLoss_ext]
  obtain ⟨D, hD, h2⟩ := countable_near hf.h1.dens.cont hn X B.2 he
  rw [h1, h1] at h2
  refine le_trans ?_ h2
  rcases hm with hm | hm
  · obtain ⟨E, h3, h4, h5⟩ := exists_ordered (X := X) (.inl rfl) (ordered_one.2 hm) (joins_edgesIn _) _ D hD hD.1 le_rfl
    exact (best_le (P := {D | D ∈ countable ∧ IsMonotone X D}) f X ⟨h3, .inl (ordered_one.1 h4)⟩).trans h5
  · obtain ⟨E, h3, h4, h5⟩ := exists_ordered (X := X) (.inr rfl) (ordered_neg.2 hm) (joins_edgesIn _) _ D hD hD.1 le_rfl
    exact (best_le (P := {D | D ∈ countable ∧ IsMonotone X D}) f X ⟨h3, .inr (ordered_neg.1 h4)⟩).trans h5

/-- **A monotone histogram with the constant of the oracle.** One rule, computed from the sample alone, always gives a
histogram that increases or one that decreases. For every density in H¹[0,1] that is monotone its loss is
C n^(-2/3) ∫ (f|f'|)^(2/3) to first order, in mean and along almost every sequence of observations. This is the loss of
the best histogram for the sample. The rule takes the monotone histogram that is closest to the cross-validated spline. -/
theorem monotone_rule : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ (∀ n X, IsMonotone X (B n X)) ∧
    ∀ f, Density f → (MonotoneOn f (Icc 0 1) ∨ AntitoneOn f (Icc 0 1)) →
      HasRisk f (fun n X => loss f (hist X (B n X))) (C * J f) ∧
      HasLoss f (fun n X => loss f (hist X (B n X))) (C * J f) := by
  choose B h1 h2 h3 using exists_monotone_closest
  have hB : IsRule B := ⟨fun n X => (h1 n X).1.1,
    fun n => countable_countable.mono (range_subset_iff.mpr fun X => (h1 n X).1), h2⟩
  refine ⟨B, hB, fun n X => (h1 n X).2, fun f hf hm => ?_⟩
  obtain ⟨ht0, ht⟩ := tolerance
  have hup (n : ℕ) (hn : 0 < n) (X : Sample n) (δ : ℝ) (hδ : 0 < δ) : loss f (hist X (B n X)) ≤
      (1 + δ) * oracle f X + (1 + 1/δ) * (8 * loss f (spline n X) + 2 * (n:ℝ)^(-3:ℝ)) :=
    (use_twice_sq hf (spline_isPilot.square n X) (ht0 n) (h3 n hn X) hδ).trans
      (add_le_add (mul_le_mul_of_nonneg_left (monotone_best_le hf hm hn X) (by positivity)) le_rfl)
  have hlow (n : ℕ) (X : Sample n) : oracle f X ≤ loss f (hist X (B n X)) := best_le f X (h1 n X).1.1
  obtain ⟨o1, o2⟩ := oracle_loss hf
  obtain ⟨p1, p2⟩ := spline_pilot hf
  refine ⟨risk_squeeze hf (fun _ _ => loss_nonneg _ _) (.of_forall fun n => ae_of_all _ (hlow n)) (fun δ hδ => ?_)
    (.of_forall fun n => (hB.measurable hf n).aestronglyMeasurable) o1 p1 ht, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn using ae_of_all _ fun X => hup n hn X δ hδ
  · filter_upwards [o2, p2] with ω h4 h5
    refine squeeze_excess (.of_forall fun n => mul_le_mul_of_nonneg_left (hlow n _) (by positivity))
      (fun δ hδ => ?_) h4 h5 ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine (mul_le_mul_of_nonneg_left (hup n hn _ δ hδ) (by positivity)).trans_eq ?_
    ring

end Survey
