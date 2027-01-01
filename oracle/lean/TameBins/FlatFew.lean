module

public import TameBins.FlatEnds
public import TameBins.RestInterface
import Mathlib.Tactic

/-!
# At most two knots in a flat interval

The knots of a best core in a flat interval are on one line, and all but the first and the last can
be left out (`few`). A core can be padded: if `D` has an end, one may add the end as a knot, with an
empty bin (`pad`). These steps do not lose any place where a knot can be inserted (`Free`).
`inside_card` translates the number of bins into the number of different counts.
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

/-! ## Free places -/

/-- As `On`, but stated with the set of knots only. -/
def Free (s : List Knot) (z : Knot) : Prop := z ∈ s ∨ ∃ p ∈ s, ∃ q ∈ s, p.1 < z.1 ∧ z.1 < q.1 ∧
  (∀ w ∈ s, w.1 ≤ p.1 ∨ q.1 ≤ w.1) ∧ 0 < sl p q ∧ (z.2 : ℝ) = p.2 + sl p q * (z.1 - p.1)

theorem Free.on (h : s.Pairwise Rel) (hz : Free s z) : On s z := by
  rcases hz with hz | ⟨p, hp, q, hq, h1, h2, h3, h4, h5⟩
  · exact .inl hz
  obtain ⟨u, m, v, rfl⟩ := Gap.exists_split (chain_iff.2 h) hp hq (h1.trans h2)
  have : m = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun w hw => ?_
    obtain ⟨-, g1, g2⟩ := List.pairwise_append.1 h
    obtain ⟨g3, g4⟩ := List.pairwise_cons.1 g1
    have k1 := (g3 w (by simp [hw])).1
    have k2 := ((List.pairwise_append.1 g4).2.2 w hw q (by simp)).1
    rcases h3 w (by simp [hw]) with h | h <;> linarith
  subst this
  exact .inr ⟨u, p, q, v, by simp, h1, h2, h4, h5⟩

/-- Knots on the chord do not matter. -/
theorem free_refine (hs : s.Pairwise Rel) (hp : p ∈ s) (hq : q ∈ s) (h1 : p.1 < z.1)
    (h2 : z.1 < q.1) (h3 : 0 < sl p q) (h4 : (z.2 : ℝ) = p.2 + sl p q * (z.1 - p.1))
    (h : ∀ w ∈ s, p.1 < w.1 → w.1 < q.1 → (w.2 : ℝ) = p.2 + sl p q * (w.1 - p.1)) : Free s z := by
  classical
  have h' : ∀ w ∈ s, p.1 ≤ w.1 → w.1 ≤ q.1 → (w.2 : ℝ) = p.2 + sl p q * (w.1 - p.1) := by
    have key : ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x = y := by
      intro x hx y hy hxy
      have h0 := List.pairwise_iff_getElem.1 hs
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      rcases lt_trichotomy i j with h5 | h5 | h5
      · exact absurd hxy (h0 i j hi hj h5).1.ne
      · subst h5; rfl
      · exact absurd hxy (h0 j i hj hi h5).1.ne'
    intro w hw g1 g2
    rcases g1.eq_or_lt with g1 | g1
    · rw [← key p hp w hw g1]; ring
    rcases g2.eq_or_lt with g2 | g2
    · rw [key w hw q hq g2]
      have := (sub_pos.2 (h1.trans h2)).ne'
      unfold sl; field_simp; ring
    · exact h w hw g1 g2
  obtain ⟨a, ha, ha2⟩ := (s.toFinset.filter fun w => p.1 ≤ w.1 ∧ w.1 ≤ z.1).exists_max_image
    (fun w => w.1) ⟨p, by simp [hp, h1.le]⟩
  obtain ⟨b, hb, hb2⟩ := (s.toFinset.filter fun w => z.1 ≤ w.1 ∧ w.1 ≤ q.1).exists_min_image
    (fun w => w.1) ⟨q, by simp [hq, h2.le]⟩
  simp only [Finset.mem_filter, List.mem_toFinset, and_imp] at ha ha2 hb hb2
  have ea := h' a ha.1 ha.2.1 (ha.2.2.trans h2.le)
  have eb := h' b hb.1 (h1.le.trans hb.2.1) hb.2.2
  rcases ha.2.2.eq_or_lt with g1 | g1
  · left
    have : z = a := Prod.ext g1.symm (by exact_mod_cast (by rw [h4, ea, g1] : (z.2:ℝ) = a.2))
    exact this ▸ ha.1
  rcases hb.2.1.eq_or_lt with g2 | g2
  · left
    have : z = b := Prod.ext g2 (by exact_mod_cast (by rw [h4, eb, g2] : (z.2:ℝ) = b.2))
    exact this ▸ hb.1
  have es : sl a b = sl p q := by
    have := (sub_pos.2 (g1.trans g2)).ne'
    rw [sl, ea, eb]; field_simp; ring
  refine .inr ⟨a, ha.1, b, hb.1, g1, g2, fun w hw => ?_, by rwa [es], by rw [es, h4, ea]; ring⟩
  rcases le_total w.1 z.1 with g3 | g3
  · left
    rcases le_total p.1 w.1 with g4 | g4
    · exact ha2 w hw g4 g3
    · exact g4.trans ha.2.1
  · right
    rcases le_total w.1 q.1 with g4 | g4
    · exact hb2 w hw g3 g4
    · exact hb.2.2.trans g4

/-! ## Padding -/

theorem pad_low (hD : IsClosed D) (h : IsBest f D X s) (hB : BddBelow D) : ∃ d, (∀ x ∈ D, d ≤ x) ∧
    ∃ s', IsBest f D X s' ∧ (d, 0) ∈ s' ∧ (∀ w ∈ s, w ∈ s') ∧ (∀ w ∈ s', w ∈ s ∨ w = (d, 0)) ∧
      ∀ z, Free s' z → Free s z ∨ z = (d, 0) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := core_iff.1 h.1
  obtain ⟨r, t, rfl⟩ := List.exists_cons_of_ne_nil h0
  have hr0 : r.2 = 0 := (h3 r rfl).resolve_right (not_not.2 hB)
  have hr := h2 r (by simp)
  have hd : sInf D ∈ D := hD.csInf_mem ⟨_, hr.1⟩ hB
  have hdl : ∀ x ∈ D, sInf D ≤ x := fun x hx => csInf_le hB hx
  refine ⟨sInf D, hdl, ?_⟩
  rcases (hdl _ hr.1).eq_or_lt with g | g
  · have : r = (sInf D, 0) := Prod.ext g.symm hr0
    exact ⟨_, h, by simp [this], fun _ => id, fun _ => .inl, fun _ => .inl⟩
  have hz : ((sInf D, 0) : Knot) ∈ knots D X := by
    refine ⟨hd, ?_, Nat.zero_le _⟩
    have := (FreeCuts.below_mono X g.le).trans hr.2.1
    simp only; omega
  have hle : ∀ b ∈ r :: t, sInf D < b.1 := by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact g
    · exact g.trans ((List.pairwise_cons.1 h1).1 b hb).1
  have hc : IsCore D X ((sInf D, 0) :: r :: t) := by
    refine core_iff.2 ⟨by simp, List.pairwise_cons.2 ⟨fun b hb => ⟨hle b hb, Nat.zero_le _⟩, h1⟩,
      fun w hw => ?_, fun p hp => ?_, by simpa using h4⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact hz
      · exact h2 w hw
    · simp at hp; left; rw [← hp]
  refine ⟨_, ⟨hc, fun s' hs' => ?_⟩, by simp, fun w hw => List.mem_cons_of_mem _ hw,
    fun w hw => (List.mem_cons.1 hw).symm, fun z hz => ?_⟩
  · rw [loss, FreeCuts.binLoss_empty (by simp [hr0]), zero_add]; exact h.2 s' hs'
  rcases hz with hz | ⟨p, hp, q, hq, k1, k2, k3, k4, k5⟩
  · exact (List.mem_cons.1 hz).symm.imp .inl id
  left
  have hq' : q ∈ r :: t := by
    refine (List.mem_cons.1 hq).resolve_left fun hq => ?_
    have := hdl _ ((core_iff.1 hc).2.2.1 p hp).1
    rw [hq] at k2; simp only at k2; linarith
  have hp' : p ∈ r :: t := by
    refine (List.mem_cons.1 hp).resolve_left fun hp => ?_
    have k6 : q.1 ≤ r.1 := by
      refine (k3 r (by simp)).resolve_left fun k => ?_
      rw [hp] at k; simp only at k; linarith
    have k7 : q.2 ≤ r.2 := by
      rcases k6.eq_or_lt with k6 | k6
      · rcases List.mem_cons.1 hq' with rfl | hq'
        · exact le_rfl
        · exact absurd k6 ((List.pairwise_cons.1 h1).1 q hq').1.ne'
      · exact knots_mono D X _ (h2 q hq') _ hr k6
    have : sl p q = 0 := by
      have k8 : q.2 = 0 := by omega
      rw [sl, hp, k8]; simp
    linarith
  exact .inr ⟨p, hp', q, hq', k1, k2, fun w hw => k3 w (List.mem_cons_of_mem _ hw), k4, k5⟩

theorem pad_high (hD : IsClosed D) (h : IsBest f D X s) (hB : BddAbove D) : ∃ d, (∀ x ∈ D, x ≤ d) ∧
    ∃ s', IsBest f D X s' ∧ (d, n) ∈ s' ∧ (∀ w ∈ s, w ∈ s') ∧ (∀ w ∈ s', w ∈ s ∨ w = (d, n)) ∧
      ∀ z, Free s' z → Free s z ∨ z = (d, n) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := core_iff.1 h.1
  obtain ⟨t, r, rfl⟩ := (snoc_cases s).resolve_left h0
  have hr0 : r.2 = n := (h4 r (by simp)).resolve_right (not_not.2 hB)
  have hr := h2 r (by simp)
  have hd : sSup D ∈ D := hD.csSup_mem ⟨_, hr.1⟩ hB
  have hdl : ∀ x ∈ D, x ≤ sSup D := fun x hx => le_csSup hB hx
  refine ⟨sSup D, hdl, ?_⟩
  rcases (hdl _ hr.1).eq_or_lt with g | g
  · have : r = (sSup D, n) := Prod.ext g hr0
    exact ⟨_, h, by simp [this], fun _ => id, fun _ => .inl, fun _ => .inl⟩
  have hz : ((sSup D, n) : Knot) ∈ knots D X := by
    refine ⟨hd, (FreeCuts.below_le_upto _ _).trans (FreeCuts.upto_le _ _), ?_⟩
    have := (FreeCuts.upto_le_below X g).trans (FreeCuts.below_le_upto X _)
    have := hr.2.2
    simp only; omega
  have hle : ∀ b ∈ t ++ [r], b.1 < sSup D := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact ((List.pairwise_append.1 h1).2.2 b hb r (by simp)).1.trans g
    · rw [List.mem_singleton.1 hb]; exact g
  have hc : IsCore D X ((t ++ [r]) ++ [(sSup D, n)]) := by
    refine core_iff.2 ⟨by simp, List.pairwise_append.2 ⟨h1, by simp, fun b hb w hw => ?_⟩,
      fun w hw => ?_, ?_, fun p hp => ?_⟩
    · rw [List.mem_singleton.1 hw]
      exact ⟨hle b hb, (h2 b hb).2.2.trans (FreeCuts.upto_le _ _)⟩
    · rcases List.mem_append.1 hw with hw | hw
      · exact h2 w hw
      · rw [List.mem_singleton.1 hw]; exact hz
    · cases t <;> simpa using h3
    · simp at hp; left; rw [← hp]
  refine ⟨_, ⟨hc, fun s' hs' => ?_⟩, by simp, fun w hw => List.mem_append_left _ hw,
    fun w hw => by simpa [or_assoc] using hw, fun z hz => ?_⟩
  · have : (t ++ [r]) ++ [((sSup D, n) : Knot)] = t ++ r :: [(sSup D, n)] := by simp
    rw [this, FreeCuts.loss_append]
    simp only [loss]
    rw [FreeCuts.binLoss_empty (by simp [hr0]), zero_add, add_zero]; exact h.2 s' hs'
  rcases hz with hz | ⟨p, hp, q, hq, k1, k2, k3, k4, k5⟩
  · exact (List.mem_append.1 hz).imp .inl List.mem_singleton.1
  left
  have hp' : p ∈ t ++ [r] := by
    refine (List.mem_append.1 hp).resolve_right fun hp => ?_
    have := hdl _ ((core_iff.1 hc).2.2.1 q hq).1
    rw [List.mem_singleton.1 hp] at k1; simp only at k1; linarith
  have hq' : q ∈ t ++ [r] := by
    refine (List.mem_append.1 hq).resolve_right fun hq => ?_
    have hq := List.mem_singleton.1 hq
    have k6 : r.1 ≤ p.1 := by
      refine (k3 r (by simp)).resolve_right fun k => ?_
      rw [hq] at k; simp only at k; linarith
    have k7 : r.2 ≤ p.2 := by
      rcases k6.eq_or_lt with k6 | k6
      · rcases List.mem_append.1 hp' with hp' | hp'
        · exact absurd k6 ((List.pairwise_append.1 h1).2.2 p hp' r (by simp)).1.ne'
        · rw [List.mem_singleton.1 hp']
      · exact knots_mono D X _ hr _ (h2 p hp') k6
    have k8 := (h2 p hp').2.2.trans (FreeCuts.upto_le _ _)
    have : sl p q = 0 := by
      have k8 : p.2 = n := by omega
      rw [sl, hq, k8]; simp
    linarith
  exact .inr ⟨p, hp', q, hq', k1, k2, fun w hw => k3 w (List.mem_append_left _ hw), k4, k5⟩

/-- **Padding.** The new knots are ends of `D`. -/
theorem pad (hD : IsClosed D) (h : IsBest f D X s) : ∃ s', IsBest f D X s' ∧ Padded D s' ∧
    (∀ w ∈ s, w ∈ s') ∧ ∀ z, Free s' z → 0 < z.2 → z.2 < n → Free s z := by
  obtain ⟨s₁, a1, a2, a3, a4⟩ : ∃ s₁, IsBest f D X s₁ ∧
      (BddBelow D → ∀ x ∈ D, ∃ p ∈ s₁, p.1 ≤ x) ∧ (∀ w ∈ s, w ∈ s₁) ∧
      ∀ z, Free s₁ z → 0 < z.2 → Free s z := by
    by_cases hB : BddBelow D
    · obtain ⟨d, hd, s₁, b1, b2, b3, -, b5⟩ := pad_low hD h hB
      exact ⟨s₁, b1, fun _ x hx => ⟨_, b2, hd x hx⟩, b3, fun z hz h0 =>
        (b5 z hz).resolve_right fun e => by simp [e] at h0⟩
    · exact ⟨s, h, fun h => absurd h hB, fun _ => id, fun _ hz _ => hz⟩
  by_cases hB : BddAbove D
  · obtain ⟨d, hd, s₂, b1, b2, b3, -, b5⟩ := pad_high hD a1 hB
    refine ⟨s₂, b1, ⟨fun h1 x hx => ?_, fun _ x hx => ⟨_, b2, hd x hx⟩⟩, fun w hw => b3 w (a3 w hw),
      fun z hz h0 h1 => a4 z ((b5 z hz).resolve_right fun e => by simp [e] at h1) h0⟩
    obtain ⟨p, hp, hpx⟩ := a2 h1 x hx
    exact ⟨p, b3 p hp, hpx⟩
  · exact ⟨s₁, a1, ⟨a2, fun h => absurd h hB⟩, a3, fun z hz h0 _ => a4 z hz h0⟩

/-! ## The knots in the interval are on a line -/

theorem three_parts (α β : ℝ) (h : s.Pairwise Rel) : ∃ u m v, s = u ++ (m ++ v) ∧
    (∀ a ∈ u, a.1 < α) ∧ (∀ a ∈ m, α ≤ a.1 ∧ a.1 ≤ β) ∧ ∀ a ∈ v, β < a.1 := by
  induction s with
  | nil => exact ⟨[], [], [], by simp⟩
  | cons x s ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨u, m, v, rfl, g1, g2, g3⟩ := ih h2
    rcases lt_or_ge x.1 α with hx | hx
    · refine ⟨x :: u, m, v, by simp, fun a ha => ?_, g2, g3⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hx
      · exact g1 a ha
    have hu : u = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
      linarith [g1 a ha, (h1 a (by simp [ha])).1]
    subst hu
    rcases le_or_gt x.1 β with hx' | hx'
    · refine ⟨[], x :: m, v, by simp, by simp, fun a ha => ?_, g3⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨hx, hx'⟩
      · exact g2 a ha
    · refine ⟨[], [], x :: (m ++ v), by simp, by simp, by simp, fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hx'
      · exact hx'.trans (h1 a (by simpa using ha)).1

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
    have hmean := hS.mean_eq (hk p (by simp)) (hk q (by simp)) (hm p (by simp)).1 hpq (hm q (by simp)).2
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
        hS.mean_eq (hk p (by simp)).1 (hk q (by simp)).1 (g2 p (by simp)).1 hpq.1 (g2 q (by simp)).2, ← e3]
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

/-! ## The number of bins and the number of counts -/

/-- The counts of the knots in `I`. -/
def counts (I : Set ℝ) (s : List Knot) : Finset ℕ := by
  classical exact (s.toFinset.filter fun z => z.1 ∈ I).image Prod.snd

theorem mem_counts {I : Set ℝ} {k : ℕ} : k ∈ counts I s ↔ ∃ z ∈ s, z.1 ∈ I ∧ z.2 = k := by
  classical
  simp only [counts, Finset.mem_image, Finset.mem_filter, List.mem_toFinset, and_assoc]

theorem inside_card {I : Set ℝ} (hI : I.OrdConnected) (h : s.Pairwise Rel) :
    (counts I s).card ≤ Rest.inside I s + 1 ∧
      (Rest.inside I s = 0 ∨ Rest.inside I s + 1 ≤ (counts I s).card) := by
  classical
  induction s with
  | nil => exact ⟨by simp [counts], .inl rfl⟩
  | cons p s ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨i1, i2⟩ := ih h2
    by_cases hp : p.1 ∈ I
    swap
    · have e1 : counts I (p :: s) = counts I s := by
        ext k; simp only [mem_counts, List.mem_cons]
        exact ⟨fun ⟨z, hz, h3, h4⟩ => ⟨z, hz.resolve_left fun e => hp (e ▸ h3), h3, h4⟩,
          fun ⟨z, hz, h3⟩ => ⟨z, .inr hz, h3⟩⟩
      have e2 : Rest.inside I (p :: s) = Rest.inside I s := by
        cases s <;> simp [Rest.inside, hp]
      rw [e1, e2]; exact ⟨i1, i2⟩
    have e1 : counts I (p :: s) = insert p.2 (counts I s) := by
      ext k; simp only [mem_counts, List.mem_cons, Finset.mem_insert]
      constructor
      · rintro ⟨z, rfl | hz, h3, h4⟩
        · exact .inl h4.symm
        · exact .inr ⟨z, hz, h3, h4⟩
      · rintro (rfl | ⟨z, hz, h3⟩)
        · exact ⟨p, .inl rfl, hp, rfl⟩
        · exact ⟨z, .inr hz, h3⟩
    cases s with
    | nil => rw [e1]; exact ⟨by simp [counts], .inl rfl⟩
    | cons q s =>
      by_cases hq : q.1 ∈ I
      · have hqm : q.2 ∈ counts I (q :: s) := mem_counts.2 ⟨q, by simp, hq, rfl⟩
        have hmin : ∀ k ∈ counts I (q :: s), q.2 ≤ k := by
          intro k hk
          obtain ⟨z, hz, -, rfl⟩ := mem_counts.1 hk
          rcases List.mem_cons.1 hz with rfl | hz
          · exact le_rfl
          · exact ((List.pairwise_cons.1 h2).1 z hz).2
        have hpos := Finset.card_pos.2 ⟨_, hqm⟩
        by_cases h3 : p.2 < q.2
        · have h4 : p.2 ∉ counts I (q :: s) := fun h5 => (hmin _ h5).not_gt h3
          rw [e1, Finset.card_insert_of_notMem h4, Rest.inside, ite_eq_left ⟨h3, hp, hq⟩]
          exact ⟨by omega, .inr (by rcases i2 with i2 | i2 <;> omega)⟩
        · have h4 : p.2 = q.2 := le_antisymm (h1 q (by simp)).2 (not_lt.1 h3)
          rw [e1, h4, Finset.insert_eq_of_mem hqm, Rest.inside, ite_eq_right (fun h => h3 h.1), zero_add]
          exact ⟨i1, i2⟩
      · have h3 : counts I (q :: s) = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun k hk => ?_
          obtain ⟨z, hz, h4, -⟩ := mem_counts.1 hk
          rcases List.mem_cons.1 hz with rfl | hz'
          · exact hq h4
          · exact hq (hI.out hp h4 ⟨(h1 q (by simp)).1.le, ((List.pairwise_cons.1 h2).1 z hz').1.le⟩)
        have h4 : Rest.inside I (q :: s) = 0 := by
          rcases i2 with i2 | i2
          · exact i2
          · rw [h3] at i2; simp at i2
        have h5 : Rest.inside I (p :: q :: s) = 0 := by
          rw [Rest.inside, h4, ite_eq_right fun h => hq h.2.2]
        rw [e1, h3, h5]
        exact ⟨by simp, .inl rfl⟩

end TameBins.FlatPiece
