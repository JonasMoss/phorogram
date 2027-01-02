module

public import TameBins.FlatFew
import Mathlib.Tactic

/-!
# The structure of best cores on a flat interval

`structure_even`: let the density have the same mean between any two places of the domain in the
interval (`Even`), so the domain may have a hole. If the deviations at the two ends of the interval
are at most `e` for all padded best cores with the same knots outside, and with knots at least as far
out inside of the interval (`Kept`), then for every best core `s`

* the knots of `s` in the interval lie on a line that is within `4e` of the data at both ends, or
  there is no bin inside, and
* up to two break points the chord function of `s` consists of lines that are within `4e` of `lam`,
  and a knot may be inserted wherever the data meet these lines.

`structure_flat` is the case of a flat interval.
`few_flat` is part three of Theorem B: all but two knots in the interval can be left out.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open FreeCuts (Knot below upto loss binLoss height mean)
open FreeCuts.Notch (Rel chain_iff)
open Gap (IsCore IsBest knots knots_mono)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s u v m : List Knot}
  {p q a b z : Knot} {α β c e : ℝ}

/-- On the cell `(a',b']` there is a line within `4e` of `lam`, on which knots are free. -/
def Cell (X : Fin n → ℝ) (α β e : ℝ) (s : List Knot) (a' b' : ℝ) : Prop := ∃ r d : ℝ,
  |r + d * a' - lam X α β a'| ≤ 4 * e ∧ |r + d * b' - lam X α β b'| ≤ 4 * e ∧
    (0 < d → ∀ z : Knot, a' < z.1 → z.1 ≤ b' → (z.2 : ℝ) = r + d * z.1 → Free s z)

/-- A cell inside of one bin. -/
theorem cell_bin (hp : p ∈ s) (hq : q ∈ s) (h : p.1 < q.1)
    (hw : ∀ w ∈ s, w.1 ≤ p.1 ∨ q.1 ≤ w.1) {a' b' : ℝ} (h1 : p.1 ≤ a') (h2 : b' ≤ q.1)
    (ha : |p.2 + sl p q * (a' - p.1) - lam X α β a'| ≤ 4 * e)
    (hb : |p.2 + sl p q * (b' - p.1) - lam X α β b'| ≤ 4 * e) : Cell X α β e s a' b' := by
  refine ⟨p.2 - sl p q * p.1, sl p q, ?_, ?_, fun hd z z1 z2 z3 => ?_⟩
  · convert ha using 3; ring
  · convert hb using 3; ring
  have hz : (z.2 : ℝ) = p.2 + sl p q * (z.1 - p.1) := by rw [z3]; ring
  rcases (z2.trans h2).eq_or_lt with g | g
  · left
    have : z = q := Prod.ext g (by
      have : (z.2 : ℝ) = q.2 := by
        rw [hz, g]; have := (sub_pos.2 h).ne'; unfold sl; field_simp; ring
      exact_mod_cast this)
    exact this ▸ hq
  · exact .inr ⟨p, hp, q, hq, h1.trans_lt z1, g, hw, hd, hz⟩

theorem cell_empty {r a' b' : ℝ} (ha : |r - lam X α β a'| ≤ 4 * e)
    (hb : |r - lam X α β b'| ≤ 4 * e) : Cell X α β e s a' b' :=
  ⟨r, 0, by simpa using ha, by simpa using hb, fun h => absurd h (lt_irrefl _)⟩

/-- Neighbours in a sorted list. -/
theorem gap_of_split (h : (u ++ p :: q :: v).Pairwise Rel) :
    p.1 < q.1 ∧ ∀ w ∈ u ++ p :: q :: v, w.1 ≤ p.1 ∨ q.1 ≤ w.1 := by
  obtain ⟨-, h1, h2⟩ := List.pairwise_append.1 h
  obtain ⟨h3, h4⟩ := List.pairwise_cons.1 h1
  refine ⟨(h3 q (by simp)).1, fun w hw => ?_⟩
  rcases List.mem_append.1 hw with hw | hw
  · exact .inl (h2 w hw p (by simp)).1.le
  rcases List.mem_cons.1 hw with rfl | hw
  · exact .inl le_rfl
  rcases List.mem_cons.1 hw with rfl | hw
  · exact .inr le_rfl
  · exact .inr ((List.pairwise_cons.1 h4).1 w hw).1.le

/-- Between the left end and the first knot. -/
theorem cell_left (hf : Integrable f) (hn : 0 < n) (hS : Even f n D X α β c)
    (h : IsBest f D X (u ++ z :: v)) (hP : Padded D (u ++ z :: v)) (hu : ∀ a ∈ u, a.1 < α)
    (h2 : z.1 ≤ β) (hs : Small f X (u ++ z :: v) α e) (hz : |(z.2 : ℝ) - lam X α β z.1| ≤ 4 * e)
    {a' b' : ℝ} (ha' : α ≤ a') (hab : a' < b') (hb' : b' ≤ z.1) :
    Cell X α β e (u ++ z :: v) a' b' := by
  have h1 : α < z.1 := by linarith
  have e0 := hs.1
  obtain ⟨k1, -, -⟩ := left_side hf hn hS h hP hu h1.le h2 hs
  have k2 : |(z.2 - lsl u z * (z.1 - α)) - lam X α β (at' X α).1| ≤ 4 * e := by
    rw [abs_sub_comm]; simp only [at', lam_left]; linarith
  have near {t : ℝ} (ht : t ∈ Icc α z.1) :
      |(z.2 - lsl u z * (z.1 - α)) + lsl u z * (t - α) - lam X α β t| ≤ 4 * e :=
    lam_between (p := at' X α) (q := z) (d := lsl u z) k2 hz h1 ht rfl (by simp only [at']; ring)
  have ka := near ⟨ha', by linarith⟩
  have kb := near ⟨by linarith, hb'⟩
  rcases snoc_cases u with rfl | ⟨u, a, rfl⟩
  · simp only [lsl_nil, zero_mul, sub_zero, add_zero] at ka kb
    exact cell_empty ka kb
  have hpw := (core_iff.1 h.1).2.1
  have e1 : u ++ [a] ++ z :: v = u ++ a :: z :: v := by simp
  rw [e1] at hpw ⊢
  obtain ⟨g1, g2⟩ := gap_of_split hpw
  have e2 (t : ℝ) : (a.2 : ℝ) + sl a z * (t - a.1) = (z.2 - sl a z * (z.1 - α)) + sl a z * (t - α) := by
    have := (sub_pos.2 g1).ne'
    unfold sl; field_simp; ring
  rw [lsl_concat] at ka kb
  exact cell_bin (by simp) (by simp) g1 g2 (by linarith [hu a (by simp)]) hb'
    (by rw [e2]; exact ka) (by rw [e2]; exact kb)

theorem cell_right (hf : Integrable f) (hn : 0 < n) (hS : Even f n D X α β c)
    (h : IsBest f D X (u ++ z :: v)) (hP : Padded D (u ++ z :: v)) (hv : ∀ b ∈ v, β < b.1)
    (h1 : α ≤ z.1) (hs : Small f X (u ++ z :: v) β e) (hz : |(z.2 : ℝ) - lam X α β z.1| ≤ 4 * e)
    {a' b' : ℝ} (ha' : z.1 ≤ a') (hab : a' < b') (hb' : b' ≤ β) :
    Cell X α β e (u ++ z :: v) a' b' := by
  have h2 : z.1 < β := by linarith
  have e0 := hs.1
  obtain ⟨k1, -, -⟩ := right_side hf hn hS h hP hv h1 h2.le hs
  have k2 : |(z.2 + rsl z v * (β - z.1)) - lam X α β (at' X β).1| ≤ 4 * e := by
    rw [abs_sub_comm]; simp only [at', lam_right X hS.lt]; linarith
  have near {t : ℝ} (ht : t ∈ Icc z.1 β) : |z.2 + rsl z v * (t - z.1) - lam X α β t| ≤ 4 * e :=
    lam_between (p := z) (q := at' X β) (d := rsl z v) hz k2 h2 ht rfl rfl
  have ka := near ⟨ha', by linarith⟩
  have kb := near ⟨by linarith, hb'⟩
  cases v with
  | nil =>
    simp only [rsl_nil, zero_mul, add_zero] at ka kb
    exact cell_empty ka kb
  | cons b v =>
    have hpw := (core_iff.1 h.1).2.1
    obtain ⟨g1, g2⟩ := gap_of_split hpw
    rw [rsl_cons] at ka kb
    exact cell_bin (by simp) (by simp) g1 g2 ha' (by linarith [hv b (by simp)]) ka kb

/-- No knot in the interval. -/
theorem cell_none (hf : Integrable f) (hn : 0 < n) (hS : Even f n D X α β c)
    (h : IsBest f D X (u ++ v)) (hP : Padded D (u ++ v)) (hu : ∀ a ∈ u, a.1 < α)
    (hv : ∀ b ∈ v, β < b.1) (ha : Small f X (u ++ v) α e) (hb : Small f X (u ++ v) β e)
    {a' b' : ℝ} (ha' : α ≤ a') (hab : a' < b') (hb' : b' ≤ β) : Cell X α β e (u ++ v) a' b' := by
  have hlt := hS.lt
  have e0 := ha.1
  have mα := at_mem (X := X) hS.memα
  have mβ := at_mem (X := X) hS.memβ
  have uβ : ∀ a ∈ u, a.1 < β := fun a ha => (hu a ha).trans hlt
  have vα : ∀ b ∈ v, α < b.1 := fun b hb => hlt.trans (hv b hb)
  have wa := ha.2 u v rfl hu vα
  have wb := hb.2 u v rfl uβ hv
  have hpw := (core_iff.1 h.1).2.1
  -- the chord `r + d (t - α)` is close to `lam` at both ends
  have near {r d : ℝ} (k1 : |(below X α : ℝ) - r| ≤ 2 * e)
      (k2 : |(below X β : ℝ) - (r + d * (β - α))| ≤ 2 * e) {t : ℝ} (ht : t ∈ Icc α β) :
      |r + d * (t - α) - lam X α β t| ≤ 4 * e := by
    refine lam_between (p := at' X α) (q := at' X β) (d := d) (y := r + d * (β - α)) ?_ ?_ hlt ht
      rfl rfl
    · rw [abs_sub_comm]; simp only [at', lam_left]; linarith
    · rw [abs_sub_comm]; simp only [at', lam_right X hlt]; linarith
  have ia : a' ∈ Icc α β := ⟨ha', by linarith⟩
  have ib : b' ∈ Icc α β := ⟨by linarith, hb'⟩
  cases v with
  | nil =>
    rcases snoc_cases u with rfl | ⟨u, a, rfl⟩
    · exact absurd rfl (core_iff.1 h.1).1
    rw [List.append_nil] at h hP hpw ⊢
    have hv' : ([] : List Knot) = [] → ¬ BddAbove D := fun _ hB => by
      obtain ⟨p, hp, hpx⟩ := hP.high hB β hS.memβ
      linarith [uβ p hp]
    have k1 := (cut_left hf hn h mα (hu a (by simp)) (by simp) hv' wa).1
    have k2 := (cut_left hf hn h mβ (uβ a (by simp)) (by simp) hv' wb).1
    simp only [rsl_nil, zero_mul, add_zero, at'] at k1 k2
    have near' := fun {t} => near (r := a.2) (d := 0) (t := t) k1 (by simpa using k2)
    simp only [zero_mul, add_zero] at near'
    exact cell_empty (near' ia) (near' ib)
  | cons b v =>
    have hu' : u = [] → ¬ BddBelow D := by
      rintro rfl hB
      obtain ⟨p, hp, hpx⟩ := hP.low hB α hS.memα
      linarith [vα p hp]
    have k1 := (cut_right hf hn h mα hu (vα b (by simp)) hu' wa).1
    have k2 := (cut_right hf hn h mβ uβ (hv b (by simp)) hu' wb).1
    simp only [at'] at k1 k2
    have near' := fun {t} => near (d := lsl u b) (t := t) k1 (by convert k2 using 3; ring)
    rcases snoc_cases u with rfl | ⟨u, a, rfl⟩
    · simp only [lsl_nil, zero_mul, add_zero, sub_zero] at near'
      exact cell_empty (near' ia) (near' ib)
    have e1 : u ++ [a] ++ b :: v = u ++ a :: b :: v := by simp
    rw [e1] at hpw ⊢
    obtain ⟨g1, g2⟩ := gap_of_split hpw
    simp only [lsl_concat] at near'
    have e2 (t : ℝ) : (a.2 : ℝ) + sl a b * (t - a.1) =
        (b.2 - sl a b * (b.1 - α)) + sl a b * (t - α) := by
      have := (sub_pos.2 g1).ne'
      unfold sl; field_simp; ring
    exact cell_bin (by simp) (by simp) g1 g2 (by linarith [hu a (by simp)])
      (by linarith [hv b (by simp)]) (by rw [e2]; exact near' ia) (by rw [e2]; exact near' ib)

/-- **Best cores on the interval.** -/
theorem structure_even (hf : Integrable f) (hn : 0 < n) (hD : IsClosed D) (hS : Even f n D X α β c)
    (h : IsBest f D X s) (he : ∀ s', IsBest f D X s' → Padded D s' → Kept α β s s' →
      Small f X s' α e ∧ Small f X s' β e) :
    ((counts (Icc α β) s).card ≤ 1 ∨ ∃ r d : ℝ, |r + d * α - lam X α β α| ≤ 4 * e ∧
      |r + d * β - lam X α β β| ≤ 4 * e ∧ ∀ w ∈ s, w.1 ∈ Icc α β → (w.2 : ℝ) = r + d * w.1) ∧
    ∃ t₁ t₂ : ℝ, ∀ a' b', α ≤ a' → a' < b' → b' ≤ β → t₁ ∉ Ioo a' b' → t₂ ∉ Ioo a' b' →
      ∃ r d : ℝ, |r + d * a' - lam X α β a'| ≤ 4 * e ∧ |r + d * b' - lam X α β b'| ≤ 4 * e ∧
        (0 < d → ∀ z : Knot, a' < z.1 → z.1 ≤ b' → (z.2 : ℝ) = r + d * z.1 → 0 < z.2 → z.2 < n →
          On s z) := by
  obtain ⟨s₁, a1, a2, a3, a4⟩ := pad hD h
  obtain ⟨u, m, v, b1, b2, b3, b4, -, b9, b7, b8⟩ := few hn hS a1
  have hP : Padded D (u ++ (m ++ v)) := by
    refine ⟨fun hB x hx => ?_, fun hB x hx => ?_⟩
    · obtain ⟨w, hw, hwx⟩ := a2.low hB x hx
      by_cases hI : w.1 ∈ Icc α β
      · obtain ⟨a, ha, -, h1⟩ := b9.low w hw hI
        exact ⟨a, ha, h1.trans hwx⟩
      · exact ⟨w, b9.out w hw hI, hwx⟩
    · obtain ⟨w, hw, hwx⟩ := a2.high hB x hx
      by_cases hI : w.1 ∈ Icc α β
      · obtain ⟨a, ha, h1, -⟩ := b9.high w hw hI
        exact ⟨a, ha, hwx.trans h1⟩
      · exact ⟨w, b9.out w hw hI, hwx⟩
  obtain ⟨sa, sb⟩ := he _ b1 hP ⟨fun w hw => b9.out w (a3 w hw),
    fun w hw => b9.low w (a3 w hw), fun w hw => b9.high w (a3 w hw)⟩
  have hs := (core_iff.1 h.1).2.1
  have fin {a' b' : ℝ} (hc : Cell X α β e (u ++ (m ++ v)) a' b') : ∃ r d : ℝ,
      |r + d * a' - lam X α β a'| ≤ 4 * e ∧ |r + d * b' - lam X α β b'| ≤ 4 * e ∧
        (0 < d → ∀ z : Knot, a' < z.1 → z.1 ≤ b' → (z.2 : ℝ) = r + d * z.1 → 0 < z.2 → z.2 < n →
          On s z) := by
    obtain ⟨r, d, c1, c2, c3⟩ := hc
    exact ⟨r, d, c1, c2, fun hd z z1 z2 z3 z4 z5 => (a4 z (b7 z (c3 hd z z1 z2 z3)) z4 z5).on hs⟩
  rcases b8 with ⟨rfl, h8⟩ | ⟨z, rfl, h8⟩ | ⟨p, q, rfl, h8⟩
  · -- no knot
    refine ⟨.inl ?_, α, α, fun a' b' h1 h2 h3 _ _ => fin ?_⟩
    · refine (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun k hk => ?_)).trans_le
        zero_le_one
      obtain ⟨w, hw, hI, -⟩ := mem_counts.1 hk
      exact h8 w (a3 w hw) hI
    · exact cell_none hf hn hS b1 hP b2 b3 sa sb h1 h2 h3
  · -- one knot
    obtain ⟨z1, z2⟩ := b4 z (by simp)
    have near := knot_near hf hn hS b1 hP b2 b3 z1 z2 sa sb
    refine ⟨.inl ?_, z.1, z.1, fun a' b' h1 h2 h3 h4 _ => fin ?_⟩
    · refine Finset.card_le_one.2 fun k hk k' hk' => ?_
      obtain ⟨w, hw, hI, rfl⟩ := mem_counts.1 hk
      obtain ⟨w', hw', hI', rfl⟩ := mem_counts.1 hk'
      rw [h8 w (a3 w hw) hI, h8 w' (a3 w' hw') hI']
    · rcases le_or_gt b' z.1 with h5 | h5
      · exact cell_left hf hn hS b1 hP b2 z2 sa near h1 h2 h5
      · exact cell_right hf hn hS b1 hP b3 z1 sb near (not_lt.1 fun h6 => h4 ⟨h6, h5⟩) h2 h3
  · -- two knots
    obtain ⟨p1, p2⟩ := b4 p (by simp)
    obtain ⟨q1, q2⟩ := b4 q (by simp)
    have hpw := (core_iff.1 b1.1).2.1
    obtain ⟨g1, g2⟩ := gap_of_split (u := u) (p := p) (q := q) (v := v) hpw
    obtain ⟨ka, kb⟩ := line_near hf hn hS b1 hP b2 b3 p1 q2 sa sb
    have ka' : |p.2 + sl p q * (α - p.1) - lam X α β (at' X α).1| ≤ 4 * e := by
      rw [abs_sub_comm]; simp only [at', lam_left]; convert ka using 3; ring
    have kb' : |p.2 + sl p q * (β - p.1) - lam X α β (at' X β).1| ≤ 4 * e := by
      rw [abs_sub_comm]; simp only [at', lam_right X hS.lt]; exact kb
    have near {t : ℝ} (ht : t ∈ Icc α β) :
        |p.2 + sl p q * (t - p.1) - lam X α β t| ≤ 4 * e :=
      lam_between (p := at' X α) (q := at' X β) (d := sl p q) ka' kb' hS.lt ht
        (by simp only [at']; ring) (by simp only [at']; ring)
    have np : |(p.2 : ℝ) - lam X α β p.1| ≤ 4 * e := by simpa using near ⟨p1, p2⟩
    have nq : |(q.2 : ℝ) - lam X α β q.1| ≤ 4 * e := by
      have h9 : (q.2 : ℝ) = p.2 + sl p q * (q.1 - p.1) := by
        have := (sub_pos.2 g1).ne'
        unfold sl; field_simp; ring
      rw [h9]; exact near ⟨q1, q2⟩
    refine ⟨.inr ⟨p.2 - sl p q * p.1, sl p q, ?_, ?_, fun w hw hI => ?_⟩, p.1, q.1,
      fun a' b' h1 h2 h3 h4 h5 => fin ?_⟩
    · simp only [at'] at ka'; convert ka' using 3; ring
    · simp only [at'] at kb'; convert kb' using 3; ring
    · rw [h8 w (a3 w hw) hI]; ring
    rcases le_or_gt b' p.1 with h6 | h6
    · have b3' : ∀ b ∈ q :: v, p.1 < b.1 := fun b hb => by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact g1
        · exact p2.trans_lt (b3 b hb)
      exact cell_left hf hn hS b1 hP b2 p2 sa np h1 h2 h6
    have h7 : p.1 ≤ a' := not_lt.1 fun h => h4 ⟨h, h6⟩
    rcases le_or_gt b' q.1 with h8 | h8
    · exact cell_bin (by simp) (by simp) g1 g2 h7 h8 (near ⟨h1, by linarith⟩)
        (near ⟨by linarith, h3⟩)
    have h9 : q.1 ≤ a' := not_lt.1 fun h => h5 ⟨h, h8⟩
    have e1 : u ++ ([p, q] ++ v) = (u ++ [p]) ++ q :: v := by simp
    rw [e1] at b1 hP sb ⊢
    exact cell_right hf hn hS b1 hP b3 q1 sb nq h9 h2 h3

/-- **Best cores on a flat interval.** -/
theorem structure_flat (hf : Integrable f) (hn : 0 < n) (hD : IsClosed D) (hS : Setup f n D X α β c)
    (he : ∀ s, IsBest f D X s → Padded D s → Small f X s α e ∧ Small f X s β e)
    (h : IsBest f D X s) :
    ((counts (Icc α β) s).card ≤ 1 ∨ ∃ r d : ℝ, |r + d * α - lam X α β α| ≤ 4 * e ∧
      |r + d * β - lam X α β β| ≤ 4 * e ∧ ∀ w ∈ s, w.1 ∈ Icc α β → (w.2 : ℝ) = r + d * w.1) ∧
    ∃ t₁ t₂ : ℝ, ∀ a' b', α ≤ a' → a' < b' → b' ≤ β → t₁ ∉ Ioo a' b' → t₂ ∉ Ioo a' b' →
      ∃ r d : ℝ, |r + d * a' - lam X α β a'| ≤ 4 * e ∧ |r + d * b' - lam X α β b'| ≤ 4 * e ∧
        (0 < d → ∀ z : Knot, a' < z.1 → z.1 ≤ b' → (z.2 : ℝ) = r + d * z.1 → 0 < z.2 → z.2 < n →
          On s z) :=
  structure_even hf hn hD hS.even h fun s' h1 h2 _ => he s' h1 h2

/-- **All but two knots in the interval can be left out.** -/
theorem few_flat (hn : 0 < n) (hS : Setup f n D X α β c) (h : IsBest f D X s) :
    ∃ s', IsBest f D X s' ∧ (∀ z : Knot, z.1 ∉ Icc α β → (z ∈ s' ↔ z ∈ s)) ∧
      Rest.inside (Icc α β) s' ≤ 1 := by
  classical
  obtain ⟨u, m, v, b1, b2, b3, -, b5, b6, -, b8⟩ := few hn hS.even h
  refine ⟨_, b1, fun z hz => ⟨b5 z, fun h => b6.out z h hz⟩, ?_⟩
  have h1 := (inside_card (I := Icc α β) ordConnected_Icc (core_iff.1 b1.1).2.1).2
  have h2 : (counts (Icc α β) (u ++ (m ++ v))).card ≤ (m.map Prod.snd).toFinset.card := by
    refine Finset.card_le_card fun k hk => ?_
    obtain ⟨w, hw, hI, rfl⟩ := mem_counts.1 hk
    refine List.mem_toFinset.2 (List.mem_map_of_mem ?_)
    rcases List.mem_append.1 hw with hw | hw
    · exact absurd hI.1 (not_le.2 (b2 w hw))
    · exact (List.mem_append.1 hw).resolve_right fun hw => absurd hI.2 (not_le.2 (b3 w hw))
  have h3 : (m.map Prod.snd).toFinset.card ≤ 2 := by
    refine (List.toFinset_card_le _).trans ?_
    rcases b8 with ⟨rfl, -⟩ | ⟨z, rfl, -⟩ | ⟨p, q, rfl, -⟩ <;> simp
  omega

end TameBins.FlatPiece
