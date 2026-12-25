module

public import TameBins.GapShared
public import TameBins.NearCut

/-!
# Knots of best cores in a window

`err_cut`: the errors of the counts at a cheap cut, for all knots, also for observations that are
counted to the left. `knot_inside`: if `u`, `m`, `w` are cheap cuts and the means of `f` on `[u,m]`
and `[m,w]` differ, then each best core has a knot in `[u,w]`. Otherwise the knots `u`, `m`, `w`
could be added with a gain.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Gap
open FreeCuts (Knot below upto loss binLoss)
open FreeCuts.Notch (chain_iff)
open OracleCount.LineCount (CutOK)
open OracleCount (massErr)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {p q z z' : Knot}
  {u v w m κ : ℝ}

/-- The error of the count between two knots. -/
def err (f : ℝ → ℝ) (n : ℕ) (p q : Knot) : ℝ := ((q.2 : ℝ) - p.2) / n - ∫ x in p.1..q.1, f x

/-- A place with its left count. -/
def at' (X : Fin n → ℝ) (v : ℝ) : Knot := (v, below X v)

theorem bin_err (f : ℝ → ℝ) (n : ℕ) (h : p.1 < q.1) : binLoss f n p q =
    err f n p q ^ 2 / (q.1 - p.1) - (∫ x in p.1..q.1, f x) ^ 2 / (q.1 - p.1) := by
  rw [bin_eq f n p q h, err]; ring

theorem massErr_eq (hf : Integrable f) (X : Fin n → ℝ) {l r : ℝ} (h : l ≤ r) :
    massErr f X l r = err f n (at' X l) (at' X r) := by
  have h1 : (∑ i, if l ≤ X i ∧ X i < r then (1 : ℝ) else 0) = (below X r : ℝ) - below X l := by
    simp only [below, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : X i < l
    · simp [h1, h1.trans_le h, h1.not_ge]
    · simp [h1, not_lt.1 h1]
  rw [massErr, OracleCount.sampleMass, h1, OracleCount.prim, OracleCount.prim,
    intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable]
  rfl

/-- **The errors at a cheap cut.** -/
theorem err_cut (hf : Integrable f) (hX : Function.Injective X) (hc : CutOK univ f X v κ)
    (hz : below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) (hz' : below X z'.1 ≤ z'.2 ∧ z'.2 ≤ upto X z'.1)
    (h1 : z.1 < v) (h2 : v < z'.1) :
    err f n z (at' X v) ^ 2 / (v - z.1) + err f n (at' X v) z' ^ 2 / (z'.1 - v) ≤ κ := by
  obtain ⟨a, la, ha⟩ := shift hX hz (eventually_lt_nhds h1)
  obtain ⟨b, lb, hb⟩ := shift hX hz' (eventually_gt_nhds h2)
  have l1 : Tendsto (fun k => err f n (a k, z.2) (at' X v)) atTop (𝓝 (err f n z (at' X v))) :=
    ((tendsto_mass hf z.1 v).comp (la.prodMk_nhds tendsto_const_nhds)).const_sub _
  have l2 : Tendsto (fun k => err f n (at' X v) (b k, z'.2)) atTop (𝓝 (err f n (at' X v) z')) :=
    ((tendsto_mass hf v z'.1).comp (tendsto_const_nhds.prodMk_nhds lb)).const_sub _
  refine le_of_tendsto (((l1.pow 2).div (la.const_sub v) (sub_pos.2 h1).ne').add
    ((l2.pow 2).div (lb.sub_const v) (sub_pos.2 h2).ne')) (.of_forall fun k => ?_)
  obtain ⟨-, a2, a3⟩ := ha k
  obtain ⟨-, b2, b3⟩ := hb k
  have := hc (a k) (b k) (mem_univ _) a3 b3
  rw [massErr_eq hf X a3.le, massErr_eq hf X b3.le, at', at', at', a2, b2] at this
  exact this

theorem isCore_iff : IsCore D X s ↔ s ≠ [] ∧ Steps s ∧
    (∀ p, s.head? = some p → p.2 = 0 ∨ ¬ BddBelow D) ∧
    (∀ p, s.getLast? = some p → p.2 = n ∨ ¬ BddAbove D) ∧
    (∀ z ∈ s, z.1 ∈ D) ∧ ∀ z ∈ s, below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1 := by
  cases s with
  | nil => simp [IsCore]
  | cons p t =>
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by simp, h1.chain, fun q hq => ?_, fun q hq => ?_, h1.place, h1.count⟩
      · simp only [List.head?_cons, Option.some.injEq] at hq; exact hq ▸ h2
      · rw [List.getLast?_eq_some_getLast (by simp), Option.some_inj] at hq; exact hq ▸ h1.last
    · rintro ⟨-, h1, h2, h3, h4, h5⟩
      exact ⟨⟨h1, h3 _ (List.getLast?_eq_some_getLast (by simp)), h4, h5⟩, h2 p rfl⟩

theorem split_gap : ∀ {s : List Knot}, Steps s → (∀ p ∈ s, p.1 < u ∨ w < p.1) → u ≤ w →
    ∃ s₁ s₂, s = s₁ ++ s₂ ∧ (∀ p ∈ s₁, p.1 < u) ∧ ∀ p ∈ s₂, w < p.1
  | [], _, _, _ => ⟨[], [], rfl, by simp, by simp⟩
  | p :: s, h, hs, huw => by
    rcases hs p (by simp) with h1 | h1
    · obtain ⟨s₁, s₂, rfl, h2, h3⟩ := split_gap (List.isChain_cons.1 h).2
        (fun q hq => hs q (List.mem_cons_of_mem _ hq)) huw
      exact ⟨p :: s₁, s₂, rfl, List.forall_mem_cons.2 ⟨h1, h2⟩, h3⟩
    · refine ⟨[], p :: s, rfl, by simp, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact h1
      · exact h1.trans ((List.pairwise_cons.1 (chain_iff.1 h)).1 q hq).1

theorem count_lt {a b : ℝ} (h : a < b) : upto X a ≤ below X b :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.trans_lt h

/-- Knots can be added in a gap. -/
theorem IsCore.add {s₁ s₂ : List Knot} (h : IsCore D X (s₁ ++ s₂)) (hum : u < m) (hmw : m < w)
    (hI : Icc u w ⊆ D) (h1 : ∀ p ∈ s₁, p.1 < u) (h2 : ∀ p ∈ s₂, w < p.1) :
    IsCore D X (s₁ ++ at' X u :: at' X m :: at' X w :: s₂) := by
  obtain ⟨-, a1, a2, a3, a4, a5⟩ := isCore_iff.1 h
  have bu : ∀ x : ℝ, below X x ≤ upto X x := FreeCuts.below_le_upto X
  have mono {x y : ℝ} (h : x < y) : below X x ≤ below X y := (bu x).trans (count_lt h)
  refine isCore_iff.2 ⟨by simp, ?_, fun p hp => ?_, fun p hp => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have b1 := List.pairwise_append.1 (chain_iff.1 a1)
    have k1 : ∀ p ∈ s₁, p.2 ≤ below X u := fun p hp =>
      (a5 p (by simp [hp])).2.trans (count_lt (h1 p hp))
    have k2 : ∀ p ∈ s₂, below X w ≤ p.2 := fun p hp =>
      (mono (h2 p hp)).trans (a5 p (by simp [hp])).1
    refine chain_iff.2 (List.pairwise_append.2 ⟨b1.1, ?_, fun p hp q hq => ?_⟩)
    · simp only [List.pairwise_cons, List.mem_cons, at', forall_eq_or_imp]
      refine ⟨⟨⟨hum, mono hum⟩, ⟨hum.trans hmw, mono (hum.trans hmw)⟩, fun p hp => ?_⟩,
        ⟨⟨hmw, mono hmw⟩, fun p hp => ?_⟩, fun p hp => ⟨h2 p hp, k2 p hp⟩, b1.2.1⟩
      · exact ⟨(hum.trans hmw).trans (h2 p hp), (mono (hum.trans hmw)).trans (k2 p hp)⟩
      · exact ⟨hmw.trans (h2 p hp), (mono hmw).trans (k2 p hp)⟩
    · have c1 := h1 p hp
      have c2 := k1 p hp
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | hq
      · exact ⟨c1, c2⟩
      · exact ⟨c1.trans hum, c2.trans (mono hum)⟩
      · exact ⟨c1.trans (hum.trans hmw), c2.trans (mono (hum.trans hmw))⟩
      · exact b1.2.2 p hp q hq
  · cases s₁ with
    | cons c t => exact a2 p (by simpa using hp)
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hp
      subst hp
      cases s₂ with
      | nil => simp [IsCore] at h
      | cons c t =>
        refine (a2 c (by simp)).imp_left fun e => ?_
        have := (mono ((hum.trans hmw).trans (h2 c (by simp)))).trans (a5 c (by simp)).1
        simp only [at']; omega
  · rcases List.eq_nil_or_concat s₂ with rfl | ⟨t, c, rfl⟩
    · simp only [List.getLast?_append, List.getLast?_cons_cons,
        List.getLast?_singleton, Option.some_or, Option.some.injEq] at hp
      subst hp
      rcases List.eq_nil_or_concat s₁ with rfl | ⟨t, c, rfl⟩
      · simp [IsCore] at h
      · refine (a3 c (by simp)).imp_left fun e => ?_
        have h3 := (a5 c (by simp)).2.trans (count_lt ((h1 c (by simp)).trans (hum.trans hmw)))
        have h4 := (bu w).trans (FreeCuts.upto_le X w)
        simp only [at']; omega
    · refine a3 p ?_
      have e : s₁ ++ at' X u :: at' X m :: at' X w :: t.concat c =
        (s₁ ++ at' X u :: at' X m :: at' X w :: t) ++ [c] := by simp
      rw [e, List.getLast?_concat] at hp
      simpa using hp
  · simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with hz | rfl | rfl | rfl | hz
    · exact a4 z (by simp [hz])
    · exact hI ⟨le_rfl, (hum.trans hmw).le⟩
    · exact hI ⟨hum.le, hmw.le⟩
    · exact hI ⟨(hum.trans hmw).le, le_rfl⟩
    · exact a4 z (by simp [hz])
  · simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with hz | rfl | rfl | rfl | hz
    · exact a5 z (by simp [hz])
    · exact ⟨le_rfl, bu _⟩
    · exact ⟨le_rfl, bu _⟩
    · exact ⟨le_rfl, bu _⟩
    · exact a5 z (by simp [hz])

theorem sq_div (a b : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a * y - b * x)]

/-- The gain of a knot at `m` in a bin on `[u,w]`, for the law. -/
def gain (f : ℝ → ℝ) (u m w : ℝ) : ℝ := (∫ x in u..m, f x) ^ 2 / (m - u) +
  (∫ x in m..w, f x) ^ 2 / (w - m) - (∫ x in u..w, f x) ^ 2 / (w - u)

/-- **Each best core has a knot in the window.** -/
theorem knot_inside (hf : Integrable f) (hX : Function.Injective X) (hI : Icc u w ⊆ D) (hum : u < m)
    (hmw : m < w) (c1 : CutOK univ f X u κ) (c2 : CutOK univ f X m κ) (c3 : CutOK univ f X w κ)
    (hκ : 3 * κ < gain f u m w) (h : IsBest f D X s) : ∃ p ∈ s, p.1 ∈ Icc u w := by
  by_contra! hno
  have huw := hum.trans hmw
  obtain ⟨s₁, s₂, rfl, h1, h2⟩ := split_gap h.1.chain (u := u) (w := w) (fun p hp => by
    have := hno p hp
    rw [mem_Icc, not_and_or, not_le, not_le] at this; exact this) huw.le
  refine absurd (h.2 _ (h.1.add hum hmw hI h1 h2)) (not_le.2 ?_)
  have cu : below X (at' X u).1 ≤ (at' X u).2 ∧ (at' X u).2 ≤ upto X (at' X u).1 :=
    ⟨le_rfl, FreeCuts.below_le_upto X _⟩
  have cw : below X (at' X w).1 ≤ (at' X w).2 ∧ (at' X w).2 ≤ upto X (at' X w).1 :=
    ⟨le_rfl, FreeCuts.below_le_upto X _⟩
  have hI' (x y : ℝ) : IntervalIntegrable f volume x y := hf.intervalIntegrable
  have e0 : loss f n (s₁ ++ at' X u :: at' X m :: at' X w :: s₂) =
      loss f n (s₁ ++ [at' X u]) + (binLoss f n (at' X u) (at' X m) +
        binLoss f n (at' X m) (at' X w)) + loss f n (at' X w :: s₂) := by
    rw [FreeCuts.loss_append]; simp only [loss]; ring
  have b1 : binLoss f n (at' X u) (at' X m) = _ := bin_err f n hum
  have b2 : binLoss f n (at' X m) (at' X w) = _ := bin_err f n hmw
  have k2 := err_cut hf hX c2 cu cw hum hmw
  have pos (x : ℝ) {y : ℝ} (hy : 0 < y) : 0 ≤ x ^ 2 / y := by positivity
  have k3 : 0 ≤ (∫ x in u..w, f x) ^ 2 / (w - u) := pos _ (sub_pos.2 huw)
  rw [e0, b1, b2]
  simp only [at'] at k2 ⊢
  unfold gain at hκ
  -- the bins at the ends
  have L (p : Knot) (hp : p.1 < u) (hp' : below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1) :
      binLoss f n p (u, below X u) ≤ κ - (∫ x in p.1..u, f x) ^ 2 / (u - p.1) := by
    have a1 := err_cut hf hX c1 hp' cw hp huw
    have a2 := pos (err f n (at' X u) (at' X w)) (sub_pos.2 huw)
    rw [bin_err f n hp]
    simp only [at'] at a1 a2 ⊢; linarith
  have R (q : Knot) (hq : w < q.1) (hq' : below X q.1 ≤ q.2 ∧ q.2 ≤ upto X q.1) :
      binLoss f n (w, below X w) q ≤ κ - (∫ x in w..q.1, f x) ^ 2 / (q.1 - w) := by
    have a1 := err_cut hf hX c3 cu hq' huw hq
    have a2 := pos (err f n (at' X u) (at' X w)) (sub_pos.2 huw)
    rw [bin_err f n hq]
    simp only [at'] at a1 a2 ⊢; linarith
  have hκ0 : 0 ≤ κ := by
    have a2 := pos (err f n (u, below X u) (m, below X m)) (sub_pos.2 hum)
    have a3 := pos (err f n (m, below X m) (w, below X w)) (sub_pos.2 hmw)
    linarith
  rcases List.eq_nil_or_concat s₁ with rfl | ⟨t, p, rfl⟩ <;> cases s₂ with
  | nil => ?_
  | cons q r => ?_
  · exact absurd h.1 (by simp [IsCore])
  · have r1 := R q (h2 q (by simp)) (h.1.count q (by simp))
    have r2 := pos (∫ x in w..q.1, f x) (sub_pos.2 (h2 q (by simp)))
    simp only [List.nil_append, loss]
    linarith
  · have l1 := L p (h1 p (by simp)) (h.1.count p (by simp))
    have l2 := pos (∫ x in p.1..u, f x) (sub_pos.2 (h1 p (by simp)))
    simp only [List.concat_eq_append, List.append_nil, List.append_assoc, List.cons_append,
      List.nil_append, FreeCuts.loss_append t p [(u, below X u)], loss]
    linarith
  · have p1 := h1 p (by simp)
    have q1 := h2 q (by simp)
    have l1 := L p p1 (h.1.count p (by simp))
    have r1 := R q q1 (h.1.count q (by simp))
    have b3 := bin_err f n (p := p) (q := q) (p1.trans (huw.trans q1))
    have b4 := pos (err f n p q) (sub_pos.2 (p1.trans (huw.trans q1)))
    have t1 := sq_div (∫ x in p.1..u, f x) (∫ x in u..w, f x) (sub_pos.2 p1) (sub_pos.2 huw)
    have t2 := sq_div (∫ x in p.1..w, f x) (∫ x in w..q.1, f x) (sub_pos.2 (p1.trans huw))
      (sub_pos.2 q1)
    rw [intervalIntegral.integral_add_adjacent_intervals (hI' _ _) (hI' _ _),
      show u - p.1 + (w - u) = w - p.1 by ring] at t1
    rw [intervalIntegral.integral_add_adjacent_intervals (hI' _ _) (hI' _ _),
      show w - p.1 + (q.1 - w) = q.1 - p.1 by ring] at t2
    simp only [List.concat_eq_append, List.append_assoc, List.cons_append,
      List.nil_append, FreeCuts.loss_append t p [(u, below X u)],
      FreeCuts.loss_append t p (q :: r), loss]
    linarith

end TameBins.Gap
