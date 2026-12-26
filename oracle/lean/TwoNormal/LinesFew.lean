module

public import TwoNormal.LinesChord
import Mathlib.Tactic

/-!
# At most two knots in the interval

`few`: the knots of a best core in the interval are on one line, and all but the first and the last
can be left out. The proof is that of `FlatPiece.few`, for a domain with a hole.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Lines
open TameBins TameBins.FlatPiece
open FreeCuts (Knot below upto loss)
open FreeCuts.Notch (Rel chain_iff)
open Gap (IsCore IsBest knots knots_mono)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s u v m : List Knot}
  {p q a b z : Knot} {α β c e : ℝ}

/-- `s'` has all knots of `s` outside of `[α,β]`, and between any knot of `s` in `[α,β]` and each of
the two ends it has a knot. -/
structure Kept (α β : ℝ) (s s' : List Knot) : Prop where
  out : ∀ w ∈ s, w.1 ∉ Icc α β → w ∈ s'
  low : ∀ w ∈ s, w.1 ∈ Icc α β → ∃ a ∈ s', α ≤ a.1 ∧ a.1 ≤ w.1
  high : ∀ w ∈ s, w.1 ∈ Icc α β → ∃ b ∈ s', w.1 ≤ b.1 ∧ b.1 ≤ β

theorem Kept.refl (s : List Knot) : Kept α β s s :=
  ⟨fun _ h _ => h, fun w h h1 => ⟨w, h, h1.1, le_rfl⟩, fun w h h1 => ⟨w, h, le_rfl, h1.2⟩⟩

/-- The loss of bins in the interval, in comparison to one height `A / n`. -/
theorem flat_chain (hn : 0 < n) (hS : Even f n D X α β c) (A : ℝ) (m : List Knot) (p : Knot)
    (h : (p :: m).Pairwise Rel) (hm : ∀ w ∈ p :: m, α ≤ w.1 ∧ w.1 ≤ β)
    (hk : ∀ w ∈ p :: m, w.1 ∈ D) : ∃ S : ℝ, 0 ≤ S ∧
      (n : ℝ) ^ 2 * loss f n (p :: m) = S +
        ((2 * A - 2 * (n * c)) * ((((p :: m).getLast (by simp)).2 : ℝ) - p.2) -
          A ^ 2 * (((p :: m).getLast (by simp)).1 - p.1)) ∧
      (S ≤ 0 → ∀ w ∈ p :: m, (w.2 : ℝ) = p.2 + A * (w.1 - p.1)) := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  induction m generalizing p with
  | nil => exact ⟨0, le_rfl, by simp [loss], by simp⟩
  | cons q m ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have hpq := (h1 q (by simp)).1
    have g := sub_pos.2 hpq
    obtain ⟨S, s1, s2, s3⟩ := ih q h2 (fun w hw => hm w (List.mem_cons_of_mem _ hw))
      fun w hw => hk w (List.mem_cons_of_mem _ hw)
    have hmean := hS.ph (hk p (by simp)) (hk q (by simp)) (hm p (by simp)).1 hpq (hm q (by simp)).2
    have e1 : (q.1 - p.1) * sl p q = (q.2 : ℝ) - p.2 := by unfold sl; field_simp
    refine ⟨(q.1 - p.1) * (sl p q - A) ^ 2 + S, by positivity, ?_, fun h3 w hw => ?_⟩
    · rw [List.getLast_cons (by simp : q :: m ≠ []), loss, mul_add, s2, binLoss_sl hn hpq, hmean]
      field_simp
      linear_combination (2 * A - 2 * (n * c)) * e1
    · have h4 : 0 ≤ (q.1 - p.1) * (sl p q - A) ^ 2 := by positivity
      have h5 : (sl p q - A) ^ 2 = 0 := by
        have : (q.1 - p.1) * (sl p q - A) ^ 2 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left g.ne'
      have h6 : sl p q = A := by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h5]
      rcases List.mem_cons.1 hw with rfl | hw
      · ring
      · rw [s3 (by linarith) w hw]; rw [h6] at e1; linear_combination -e1

/-- **At most two knots are needed in the interval.** -/
theorem few (hn : 0 < n) (hS : Even f n D X α β c) (h : IsBest f D X s) :
    ∃ u m v, IsBest f D X (u ++ (m ++ v)) ∧ (∀ a ∈ u, a.1 < α) ∧ (∀ a ∈ v, β < a.1) ∧
      (∀ a ∈ m, α ≤ a.1 ∧ a.1 ≤ β) ∧ (∀ w ∈ u ++ (m ++ v), w ∈ s) ∧
      Kept α β s (u ++ (m ++ v)) ∧ (∀ z, Free (u ++ (m ++ v)) z → Free s z) ∧
      ((m = [] ∧ ∀ w ∈ s, w.1 ∉ Icc α β) ∨ (∃ z, m = [z] ∧ ∀ w ∈ s, w.1 ∈ Icc α β → w = z) ∨
        ∃ p q, m = [p, q] ∧ ∀ w ∈ s, w.1 ∈ Icc α β → (w.2 : ℝ) = p.2 + sl p q * (w.1 - p.1)) := by
  obtain ⟨h0, hs, hk, -⟩ := core_iff.1 h.1
  obtain ⟨u, m, v, rfl, g1, g2, g3⟩ := three_parts α β hs
  have out {w : Knot} (hw : w ∈ u ++ (m ++ v)) (hI : w.1 ∈ Icc α β) : w ∈ m := by
    rcases List.mem_append.1 hw with hw | hw
    · exact absurd hI.1 (not_le.2 (g1 w hw))
    · exact (List.mem_append.1 hw).resolve_right fun hw => absurd hI.2 (not_le.2 (g3 w hw))
  rcases m with _ | ⟨p, m⟩
  · exact ⟨u, [], v, h, g1, g3, g2, fun _ => id, .refl _, fun _ => id,
      .inl ⟨rfl, fun w hw hI => by simpa using out hw hI⟩⟩
  rcases snoc_cases m with rfl | ⟨m, q, rfl⟩
  · exact ⟨u, [p], v, h, g1, g3, g2, fun _ => id, .refl _, fun _ => id,
      .inr (.inl ⟨p, rfl, fun w hw hI => by simpa using out hw hI⟩)⟩
  have e1 : u ++ (p :: (m ++ [q]) ++ v) = u ++ p :: (m ++ q :: v) := by simp
  have e2 : u ++ ([p, q] ++ v) = u ++ p :: ([] ++ q :: v) := by simp
  have pw : (p :: (m ++ [q])).Pairwise Rel :=
    (List.pairwise_append.1 (List.pairwise_append.1 hs).2.1).1
  have hpq : Rel p q := (List.pairwise_cons.1 pw).1 q (by simp)
  have sub : ∀ w ∈ u ++ ([p, q] ++ v), w ∈ u ++ (p :: (m ++ [q]) ++ v) := by
    intro w; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hc : IsCore D X (u ++ ([p, q] ++ v)) := by
    rw [e2]
    have h1 := h.1
    rw [e1] at h1
    refine h1.replace (m' := []) (chain_iff.2 (by simpa using hpq)) (by simp) fun z hz => ?_
    rw [← e2] at hz
    exact (hk z (sub z hz)).2
  -- the loss
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨S, s1, s2, s3⟩ := flat_chain hn hS (sl p q) (m ++ [q]) p pw g2 fun w hw =>
    (hk w (by simp only [List.mem_append]; exact .inr (.inl hw))).1
  obtain ⟨S', -, t2, t3⟩ := flat_chain hn hS (sl p q) [q] p (by simpa using hpq)
    (fun w hw => g2 w (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto))
    fun w hw => (hk w (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto)).1
  have hle := h.2 _ hc
  rw [e1, e2, FreeCuts.Notch.loss_middle, FreeCuts.Notch.loss_middle] at hle
  simp only [List.nil_append] at hle
  have l1 : (p :: (m ++ [q])).getLast (by simp) = q := by simp
  have l2 : (p :: [q]).getLast (by simp) = q := by simp
  rw [l1] at s2
  rw [l2] at t2
  have g : (q.1 - p.1) ≠ 0 := (sub_pos.2 hpq.1).ne'
  have hS' : S' = 0 := by
    have k2 : (n : ℝ) ^ 2 * loss f n [p, q] =
        (2 * sl p q - 2 * (n * c)) * ((q.2 : ℝ) - p.2) - sl p q ^ 2 * (q.1 - p.1) := by
      have e3 : (q.1 - p.1) * sl p q = (q.2 : ℝ) - p.2 := by unfold sl; field_simp
      simp only [loss, add_zero]
      rw [binLoss_sl hn hpq.1,
        hS.ph (hk p (by simp)).1 (hk q (by simp)).1 (g2 p (by simp)).1 hpq.1 (g2 q (by simp)).2, ← e3]
      field_simp; ring
    linarith
  have hS0 : S ≤ 0 := by
    have : (n : ℝ) ^ 2 * loss f n (p :: (m ++ [q])) ≤ (n : ℝ) ^ 2 * loss f n [p, q] := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
    linarith
  have hline := s3 hS0
  have hlc : loss f n (p :: (m ++ [q])) = loss f n [p, q] := by
    refine mul_left_cancel₀ (pow_pos n0 2).ne' ?_
    rw [s2, t2]; linarith
  refine ⟨u, [p, q], v, ⟨hc, fun s' hs' => ?_⟩, g1, g3, fun a ha => g2 a (by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto), sub,
    ⟨fun w hw hI => ?_, fun w hw hI => ?_, fun w hw hI => ?_⟩, fun z hz => ?_, .inr (.inr ⟨p, q, rfl, fun w hw hI => hline w (out hw hI)⟩)⟩
  · refine le_trans (le_of_eq ?_) (h.2 s' hs')
    rw [e1, e2, FreeCuts.Notch.loss_middle, FreeCuts.Notch.loss_middle, hlc]; simp
  · have := fun hm => hI (g2 w hm)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw this ⊢; tauto
  · refine ⟨p, by simp, (g2 p (by simp)).1, ?_⟩
    rcases List.mem_cons.1 (out hw hI) with rfl | hw
    · exact le_rfl
    · exact ((List.pairwise_cons.1 pw).1 w hw).1.le
  · refine ⟨q, by simp, ?_, (g2 q (by simp)).2⟩
    have hw := out hw hI
    rw [← List.cons_append] at hw pw
    rcases List.mem_append.1 hw with hw | hw
    · exact ((List.pairwise_append.1 pw).2.2 w hw q (by simp)).1.le
    · rw [List.mem_singleton.1 hw]
  rcases hz with hz | ⟨a, ha, b, hb, k1, k2, k3, k4, k5⟩
  · exact .inl (sub z hz)
  refine free_refine hs (sub a ha) (sub b hb) k1 k2 k4 k5 fun w hw j1 j2 => ?_
  -- a knot that was left out, so `a = p` and `b = q`
  by_cases hw2 : w ∈ u ++ ([p, q] ++ v)
  · rcases k3 w hw2 with h | h <;> linarith
  have hwm : w ∈ m := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw hw2; tauto
  have w1 := ((List.pairwise_cons.1 pw).1 w (by simp [hwm])).1
  have w2 := ((List.pairwise_append.1 (List.pairwise_cons.1 pw).2).2.2 w hwm q (by simp)).1
  have hs2 := (core_iff.1 hc).2.1
  have ap : a = p := by
    obtain ⟨-, p1, p2⟩ := List.pairwise_append.1 hs2
    rcases List.mem_append.1 ha with ha | ha
    · have h1 := (p2 a ha p (by simp)).1
      rcases k3 p (by simp) with h | h <;> linarith
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · rfl
      · linarith
      · linarith [g3 a ha, (g2 q (by simp)).2]
  have bq : b = q := by
    obtain ⟨-, p1, p2⟩ := List.pairwise_append.1 hs2
    rcases List.mem_append.1 hb with hb | hb
    · linarith [g1 b hb, (g2 p (by simp)).1]
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · linarith
      · rfl
      · have h1 := g3 b hb
        rcases k3 q (by simp) with h | h
        · linarith
        · linarith [(g2 q (by simp)).2]
  rw [ap, bq]
  exact hline w (by simp [hwm])

end TwoNormal.Lines
