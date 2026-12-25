module

public import TameBins.GapAgree
import Mathlib.Tactic

/-!
# One knot more or less in a best core

Let `u ++ z :: v` be a core. `lsl u z` is the slope of the chord to the left of `z`, in observations
per length, and `lph u z` is `n` times the mean of `f` there. If there is no knot to the left of `z`,
the bin is infinitely long and both are zero. `rsl` and `rph` are the same on the right.

The loss with `z` minus the loss without `z` is a positive factor times `K² - 2KD`, where `K` is the
difference of the two slopes and `D` is the difference of the two means (`loss_cut`). So `|K| ≤ 2|D|`
at a knot of a best core (`kink`), and `|D| ≤ |K - D|` at any place where a knot can be inserted
(`cut`). There is no case for infinite bins in what follows.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open FreeCuts (Knot below upto loss binLoss height mean)
open FreeCuts.Notch (Rel chain_iff)
open Gap (IsCore IsBest knots knots_mono)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s u v m : List Knot} {p q a b z : Knot}

/-! ## Cores as lists -/

theorem snoc_cases (l : List Knot) : l = [] ∨ ∃ l' a, l = l' ++ [a] := by
  rcases List.eq_nil_or_concat l with h | ⟨l', a, h⟩
  · exact .inl h
  · exact .inr ⟨l', a, by rw [h, List.concat_eq_append]⟩

theorem core_iff : IsCore D X s ↔ s ≠ [] ∧ s.Pairwise Rel ∧ (∀ z ∈ s, z ∈ knots D X) ∧
    (∀ p ∈ s.head?, p.2 = 0 ∨ ¬ BddBelow D) ∧ ∀ p ∈ s.getLast?, p.2 = n ∨ ¬ BddAbove D := by
  cases s with
  | nil => simp [IsCore]
  | cons p s =>
    have e : (p :: s).getLast? = some ((p :: s).getLast (by simp)) := List.getLast?_eq_some_getLast _
    rw [← chain_iff, e]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simp, h1.chain, fun z hz => ⟨h1.place z hz, h1.count z hz⟩,
        fun q hq => by simp at hq; exact hq ▸ h2, fun q hq => by simp only [Option.mem_some_iff] at hq; exact hq ▸ h1.last⟩
    · rintro ⟨-, h1, h2, h3, h4⟩
      exact ⟨⟨h1, h4 _ rfl, fun z hz => (h2 z hz).1, fun z hz => (h2 z hz).2⟩, h3 p rfl⟩

theorem ends_insert (hu : u = [] → ¬ BddBelow D) (hv : v = [] → ¬ BddAbove D)
    (h : (∀ p ∈ (u ++ v).head?, p.2 = 0 ∨ ¬ BddBelow D) ∧
      ∀ p ∈ (u ++ v).getLast?, p.2 = n ∨ ¬ BddAbove D) (z : Knot) :
    (∀ p ∈ (u ++ z :: v).head?, p.2 = 0 ∨ ¬ BddBelow D) ∧
      ∀ p ∈ (u ++ z :: v).getLast?, p.2 = n ∨ ¬ BddAbove D := by
  constructor
  · cases u with
    | nil => exact fun _ _ => .inr (hu rfl)
    | cons a u => simpa using h.1
  · rcases snoc_cases v with rfl | ⟨v, b, rfl⟩
    · exact fun _ _ => .inr (hv rfl)
    · have h2 := h.2
      rw [← List.append_assoc, List.getLast?_concat] at h2
      rw [← List.cons_append, ← List.append_assoc, List.getLast?_concat]
      exact h2

theorem core_insert (h : IsCore D X (u ++ v)) (hz : z ∈ knots D X) (h1 : ∀ a ∈ u, a.1 < z.1)
    (h2 : ∀ b ∈ v, z.1 < b.1) (hu : u = [] → ¬ BddBelow D) (hv : v = [] → ¬ BddAbove D) :
    IsCore D X (u ++ z :: v) := by
  obtain ⟨-, g1, g2, g3⟩ := core_iff.1 h
  obtain ⟨p1, p2, p3⟩ := List.pairwise_append.1 g1
  refine core_iff.2 ⟨by simp, List.pairwise_append.2 ⟨p1, List.pairwise_cons.2 ⟨fun b hb => ?_, p2⟩,
    fun a ha b hb => ?_⟩, fun w hw => ?_, ends_insert hu hv g3 z⟩
  · exact ⟨h2 b hb, knots_mono D X _ hz _ (g2 b (by simp [hb])) (h2 b hb)⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨h1 a ha, knots_mono D X _ (g2 a (by simp [ha])) _ hz (h1 a ha)⟩
    · exact p3 a ha b hb
  · simp only [List.mem_append, List.mem_cons] at hw
    rcases hw with hw | rfl | hw
    · exact g2 w (by simp [hw])
    · exact hz
    · exact g2 w (by simp [hw])

theorem core_remove (h : IsCore D X (u ++ z :: v)) (hne : u ++ v ≠ [])
    (hu : u = [] → ¬ BddBelow D) (hv : v = [] → ¬ BddAbove D) : IsCore D X (u ++ v) := by
  obtain ⟨-, g1, g2, g3, g4⟩ := core_iff.1 h
  obtain ⟨p1, p2, p3⟩ := List.pairwise_append.1 g1
  refine core_iff.2 ⟨hne, List.pairwise_append.2 ⟨p1, (List.pairwise_cons.1 p2).2,
    fun a ha b hb => p3 a ha b (List.mem_cons_of_mem _ hb)⟩, fun w hw => g2 w ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto
  · cases u with
    | nil => exact fun _ _ => .inr (hu rfl)
    | cons a u => simpa using g3
  · rcases snoc_cases v with rfl | ⟨v, b, rfl⟩
    · exact fun _ _ => .inr (hv rfl)
    · rw [← List.cons_append, ← List.append_assoc, List.getLast?_concat] at g4
      rw [← List.append_assoc, List.getLast?_concat]
      exact g4

/-! ## Slopes and means -/

/-- The slope of the chord between two knots. -/
def sl (p q : Knot) : ℝ := ((q.2 : ℝ) - p.2) / (q.1 - p.1)

/-- `n` times the mean of `f` between two knots. -/
def ph (f : ℝ → ℝ) (n : ℕ) (p q : Knot) : ℝ := n * mean f p q

def lsl (u : List Knot) (z : Knot) : ℝ := (u.getLast?.map fun a => sl a z).getD 0
def lph (f : ℝ → ℝ) (n : ℕ) (u : List Knot) (z : Knot) : ℝ :=
  (u.getLast?.map fun a => ph f n a z).getD 0
def rsl (z : Knot) (v : List Knot) : ℝ := (v.head?.map fun b => sl z b).getD 0
def rph (f : ℝ → ℝ) (n : ℕ) (z : Knot) (v : List Knot) : ℝ := (v.head?.map fun b => ph f n z b).getD 0

@[simp] theorem lsl_nil : lsl [] z = 0 := rfl
@[simp] theorem lph_nil : lph f n [] z = 0 := rfl
@[simp] theorem rsl_nil : rsl z [] = 0 := rfl
@[simp] theorem rph_nil : rph f n z [] = 0 := rfl
@[simp] theorem lsl_concat : lsl (u ++ [a]) z = sl a z := by simp [lsl]
@[simp] theorem lph_concat : lph f n (u ++ [a]) z = ph f n a z := by simp [lph]
@[simp] theorem rsl_cons : rsl z (b :: v) = sl z b := rfl
@[simp] theorem rph_cons : rph f n z (b :: v) = ph f n z b := rfl

theorem binLoss_sl (hn : 0 < n) (h : p.1 < q.1) :
    binLoss f n p q = (q.1 - p.1) / n ^ 2 * (sl p q ^ 2 - 2 * sl p q * ph f n p q) := by
  have : (n : ℝ) ≠ 0 := by positivity
  have := (sub_pos.2 h).ne'
  unfold binLoss height sl ph mean
  field_simp

theorem sl_add (h1 : p.1 < z.1) (h2 : z.1 < q.1) :
    (q.1 - p.1) * sl p q = (z.1 - p.1) * sl p z + (q.1 - z.1) * sl z q := by
  have := (sub_pos.2 h1).ne'
  have := (sub_pos.2 h2).ne'
  have := (sub_pos.2 (h1.trans h2)).ne'
  unfold sl; field_simp; ring

theorem ph_add (hf : Integrable f) (h1 : p.1 < z.1) (h2 : z.1 < q.1) :
    (q.1 - p.1) * ph f n p q = (z.1 - p.1) * ph f n p z + (q.1 - z.1) * ph f n z q := by
  have := (sub_pos.2 h1).ne'
  have := (sub_pos.2 h2).ne'
  have := (sub_pos.2 (h1.trans h2)).ne'
  unfold ph mean
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := z.1) hf.intervalIntegrable
    hf.intervalIntegrable]
  field_simp

/-- **The loss with and without a knot.** -/
theorem loss_cut (hf : Integrable f) (hn : 0 < n) (h1 : ∀ a ∈ u, a.1 < z.1)
    (h2 : ∀ b ∈ v, z.1 < b.1) : ∃ c : ℝ, 0 < c ∧ loss f n (u ++ z :: v) = loss f n (u ++ v) +
      c * ((lsl u z - rsl z v) ^ 2 - 2 * (lsl u z - rsl z v) * (lph f n u z - rph f n z v)) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rcases snoc_cases u with rfl | ⟨u, a, rfl⟩ <;> cases v with
  | nil => ?_
  | cons b v => ?_
  · exact ⟨1, one_pos, by simp [loss]⟩
  · have h2 := h2 b (by simp)
    have := sub_pos.2 h2
    refine ⟨(b.1 - z.1) / n ^ 2, by positivity, ?_⟩
    simp only [List.nil_append, loss, lsl_nil, rsl_cons, lph_nil, rph_cons, binLoss_sl hn h2]
    ring
  · have h1 := h1 a (by simp)
    have := sub_pos.2 h1
    refine ⟨(z.1 - a.1) / n ^ 2, by positivity, ?_⟩
    simp only [List.append_assoc, List.singleton_append, List.append_nil, lsl_concat, rsl_nil,
      lph_concat, rph_nil]
    rw [FreeCuts.loss_append u a [z]]
    simp only [loss, binLoss_sl hn h1]
    ring
  · have h1 := h1 a (by simp)
    have h2 := h2 b (by simp)
    have g1 := sub_pos.2 h1
    have g2 := sub_pos.2 h2
    have g3 := sub_pos.2 (h1.trans h2)
    refine ⟨(z.1 - a.1) * (b.1 - z.1) / (b.1 - a.1) / n ^ 2, by positivity, ?_⟩
    simp only [List.append_assoc, List.singleton_append, lsl_concat, rsl_cons, lph_concat, rph_cons]
    rw [FreeCuts.loss_insert, binLoss_sl hn h1, binLoss_sl hn h2, binLoss_sl hn (h1.trans h2)]
    have e1 : sl a b = ((z.1 - a.1) * sl a z + (b.1 - z.1) * sl z b) / (b.1 - a.1) := by
      rw [← sl_add h1 h2]; field_simp
    have e2 : ph f n a b = ((z.1 - a.1) * ph f n a z + (b.1 - z.1) * ph f n z b) / (b.1 - a.1) := by
      rw [← ph_add hf h1 h2]; field_simp
    rw [e1, e2]
    have e3 : b.1 - a.1 = (z.1 - a.1) + (b.1 - z.1) := by ring
    rw [e3] at g3 ⊢
    generalize z.1 - a.1 = g at *
    generalize b.1 - z.1 = h at *
    field_simp
    ring

/-- **At a knot** the kink is at most twice the jump of the means. -/
theorem kink (hf : Integrable f) (hn : 0 < n) (h : IsBest f D X (u ++ z :: v))
    (hu : u = [] → ¬ BddBelow D) (hv : v = [] → ¬ BddAbove D) :
    |lsl u z - rsl z v| ≤ 2 * |lph f n u z - rph f n z v| := by
  by_cases hne : u ++ v = []
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hne; simp
  obtain ⟨-, g1, -⟩ := core_iff.1 h.1
  obtain ⟨-, p2, p3⟩ := List.pairwise_append.1 g1
  obtain ⟨c, hc, e⟩ := loss_cut hf hn (fun a ha => (p3 a ha z (by simp)).1)
    fun b hb => ((List.pairwise_cons.1 p2).1 b hb).1
  have h1 := h.2 _ (core_remove h.1 hne hu hv)
  rw [e] at h1
  set K := lsl u z - rsl z v
  set M := lph f n u z - rph f n z v
  have h2 : K ^ 2 - 2 * K * M ≤ 0 := by
    by_contra h3
    have := mul_pos hc (not_le.1 h3); linarith
  have h3 : |K| * |K| ≤ (2 * |M|) * |K| := by
    have h4 : |K| * |K| = K ^ 2 := by rw [abs_mul_abs_self, sq]
    have h5 : K * M ≤ |K| * |M| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith
  rcases (abs_nonneg K).eq_or_lt with h4 | h4
  · rw [← h4]; positivity
  · exact le_of_mul_le_mul_right h3 h4

/-- **At any other place** the jump of the means is at most the deviation of the data. -/
theorem cut (hf : Integrable f) (hn : 0 < n) (h : IsBest f D X (u ++ v)) (hz : z ∈ knots D X)
    (h1 : ∀ a ∈ u, a.1 < z.1) (h2 : ∀ b ∈ v, z.1 < b.1) (hu : u = [] → ¬ BddBelow D)
    (hv : v = [] → ¬ BddAbove D) : |lph f n u z - rph f n z v| ≤
      |(lsl u z - lph f n u z) - (rsl z v - rph f n z v)| := by
  obtain ⟨c, hc, e⟩ := loss_cut hf hn h1 h2
  have h3 := h.2 _ (core_insert h.1 hz h1 h2 hu hv)
  rw [e] at h3
  set K := lsl u z - rsl z v with hK
  set M := lph f n u z - rph f n z v with hM
  have h4 : 0 ≤ K ^ 2 - 2 * K * M := by
    by_contra h5
    have := mul_neg_of_pos_of_neg hc (not_le.1 h5); linarith
  rw [show (lsl u z - lph f n u z) - (rsl z v - rph f n z v) = K - M by rw [hK, hM]; ring]
  exact sq_le_sq.1 (by nlinarith)

/-! ## Free knots -/

/-- A knot on the chord of a bin that is not empty, or a knot of the list. -/
def On (s : List Knot) (z : Knot) : Prop := z ∈ s ∨ ∃ u p q v, s = u ++ p :: q :: v ∧ p.1 < z.1 ∧
  z.1 < q.1 ∧ 0 < sl p q ∧ (z.2 : ℝ) = p.2 + sl p q * (z.1 - p.1)

theorem split_slope (h1 : p.1 < z.1) (h2 : z.1 < q.1)
    (h : (z.2 : ℝ) = p.2 + sl p q * (z.1 - p.1)) : sl p z = sl p q ∧ sl z q = sl p q := by
  have g1 := (sub_pos.2 h1).ne'
  have g2 := (sub_pos.2 h2).ne'
  have e1 : sl p z = sl p q := by rw [sl, h, add_sub_cancel_left, mul_div_cancel_right₀ _ g1]
  refine ⟨e1, ?_⟩
  have := sl_add h1 h2
  rw [e1] at this
  exact mul_left_cancel₀ g2 (by linarith)

theorem free_one (hf : Integrable f) (hn : 0 < n) (h : IsBest f D X s) (hz : z ∈ knots D X)
    (ho : On s z) : ∃ s', IsBest f D X s' ∧ (∀ w, w ∈ s' ↔ w ∈ s ∨ w = z) ∧ ∀ w, On s w → On s' w := by
  rcases ho with ho | ⟨u, p, q, v, rfl, h1, h2, h3, h4⟩
  · exact ⟨s, h, fun w => ⟨.inl, fun hw => hw.elim id fun e => e ▸ ho⟩, fun w hw => hw⟩
  obtain ⟨e1, e2⟩ := split_slope h1 h2 h4
  have g := (core_iff.1 h.1).2.1
  have g1 : ∀ a ∈ u ++ [p], a.1 < z.1 := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact ((List.pairwise_append.1 g).2.2 a ha p (by simp)).1.trans h1
    · rw [List.mem_singleton.1 ha]; exact h1
  have g2 : ∀ b ∈ q :: v, z.1 < b.1 := by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h2
    · have := (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_append.1 g).2.1).2).1 b hb
      exact h2.trans this.1
  have h' : IsBest f D X ((u ++ [p]) ++ q :: v) := by simpa using h
  have c1 := core_insert h'.1 hz g1 g2 (by simp) (by simp)
  obtain ⟨c, -, e⟩ := loss_cut (f := f) hf hn g1 g2
  rw [lsl_concat, rsl_cons, e1, e2, sub_self] at e
  refine ⟨_, ⟨c1, fun s' hs' => ?_⟩, fun w => ?_, fun w hw => ?_⟩
  · rw [e]; have := h'.2 s' hs'; linarith
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
  rcases hw with hw | ⟨u', p', q', v', e3, k1, k2, k3, k4⟩
  · left; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto
  -- either the same bin, or one of the others
  rcases List.append_eq_append_iff.1 e3 with ⟨l, a1, a2⟩ | ⟨l, a1, a2⟩
  · cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at a2
      obtain ⟨rfl, rfl, rfl⟩ := a2
      rcases lt_trichotomy w.1 z.1 with b1 | b1 | b1
      · exact .inr ⟨u, p, z, q :: v, by simp, k1, b1, by rwa [e1], by rwa [e1]⟩
      · left
        have : w = z := Prod.ext b1 (by exact_mod_cast (by rw [k4, h4, b1] : (w.2:ℝ) = z.2))
        simp [this]
      · refine .inr ⟨u ++ [p], z, q, v, by simp, b1, k2, by rwa [e2], ?_⟩
        rw [k4, e2, h4]; ring
    | cons x l =>
      simp only [List.cons_append, List.cons.injEq] at a2
      obtain ⟨rfl, a2⟩ := a2
      cases l with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at a2
        obtain ⟨rfl, rfl⟩ := a2
        exact .inr ⟨u ++ [p, z], _, _, v', by simp, k1, k2, k3, k4⟩
      | cons y l =>
        simp only [List.cons_append, List.cons.injEq] at a2
        obtain ⟨rfl, rfl⟩ := a2
        exact .inr ⟨u ++ p :: z :: q :: l, _, _, v', by simp, k1, k2, k3, k4⟩
  · cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at a2
      obtain ⟨rfl, rfl, rfl⟩ := a2
      rcases lt_trichotomy w.1 z.1 with b1 | b1 | b1
      · exact .inr ⟨u ++ [], p', z, q' :: v', by simp, k1, b1, by rwa [e1], by rwa [e1]⟩
      · left
        have : w = z := Prod.ext b1 (by exact_mod_cast (by rw [k4, h4, b1] : (w.2:ℝ) = z.2))
        simp [this]
      · refine .inr ⟨u ++ [p'], z, q', v', by simp, b1, k2, by rwa [e2], ?_⟩
        rw [k4, e2, h4]; ring
    | cons x l =>
      simp only [List.cons_append, List.cons.injEq] at a2
      obtain ⟨rfl, a2⟩ := a2
      cases l with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at a2
        obtain ⟨rfl, rfl⟩ := a2
        exact .inr ⟨u', _, _, z :: q :: v, by rw [a1]; simp, k1, k2, k3, k4⟩
      | cons y l =>
        simp only [List.cons_append, List.cons.injEq] at a2
        obtain ⟨rfl, rfl⟩ := a2
        exact .inr ⟨u', _, _, l ++ p :: z :: q :: v, by rw [a1]; simp, k1, k2, k3, k4⟩

/-- **All free knots can be inserted together.** -/
theorem free_fill (hf : Integrable f) (hn : 0 < n) (Z : Finset Knot) (h : IsBest f D X s)
    (hZ : ∀ z ∈ Z, z ∈ knots D X ∧ On s z) :
    ∃ s', IsBest f D X s' ∧ ∀ w, w ∈ s' ↔ w ∈ s ∨ w ∈ Z := by
  classical
  induction Z using Finset.induction_on generalizing s with
  | empty => exact ⟨s, h, by simp⟩
  | insert z Z hz ih =>
    obtain ⟨s', h1, h2, h3⟩ := free_one hf hn h (hZ z (by simp)).1 (hZ z (by simp)).2
    obtain ⟨s'', h4, h5⟩ := ih h1 fun w hw => ⟨(hZ w (by simp [hw])).1, h3 w (hZ w (by simp [hw])).2⟩
    refine ⟨s'', h4, fun w => ?_⟩
    rw [h5, h2, Finset.mem_insert]; tauto

end TameBins.FlatPiece
