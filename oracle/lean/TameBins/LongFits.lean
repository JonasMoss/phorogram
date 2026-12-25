module

public import TameBins.LongGain
import Mathlib.Tactic

/-!
# No long bins: all kinds of histograms

`Calm.improve`: three more knots in a stretch without a knot make the loss smaller by `room`, also if
the bin is infinitely long, or if the stretch lies outside of all knots. `Calm.short` draws the
consequences for all kinds of histograms.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Long
open FreeCuts (Knot below upto loss binLoss)
open FreeCuts.Notch (chain_iff)
open Gap (err at' bin_err split_gap IsCore isCore_iff)
open Rigid (IsSeg)

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {α β φ s : ℝ} {p q : Knot} {D : Set ℝ}
  {t s₁ s₂ : List Knot}

/-- The first, second and third quarter. -/
def cut (α β : ℝ) (k : ℝ) : ℝ := α + k * ((β - α) / 4)

/-- The condition on the sample: the count errors at the first and at the third quarter. -/
def Calm (f : ℝ → ℝ) (X : Fin n → ℝ) (α β φ s : ℝ) : Prop :=
  ∀ k ∈ ({1, 3} : Set ℝ), CalmAt f X (n * (s ^ 2 * ((β - α) / 4) ^ 3 / (48 * φ)))
    (n * (2 * φ * ((β - α) / 4))) (cut α β k)

theorem Stretch.top_pos (h : Stretch f α β φ s) (hf : Density f) : s * (β - α) ≤ φ := by
  have h1 := h.lt.le
  rcases h.slope with k | k
  · linarith [k α (left_mem_Icc.2 h1) β (right_mem_Icc.2 h1) h1, h.top β (right_mem_Icc.2 h1),
      hf.nonneg α]
  · linarith [k α (left_mem_Icc.2 h1) β (right_mem_Icc.2 h1) h1, h.top α (left_mem_Icc.2 h1),
      hf.nonneg β]

theorem Stretch.mass_le (h : Stretch f α β φ s) (hf : Density f) {x y : ℝ} (hx : α ≤ x)
    (hxy : x ≤ y) (hy : y ≤ β) : ∫ t in x..y, f t ≤ φ * (y - x) := by
  have := intervalIntegral.integral_mono_on hxy hf.integrable.intervalIntegrable
    (intervalIntegrable_const (c := φ)) fun z hz => h.top z ⟨hx.trans hz.1, hz.2.trans hy⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- The masses of two neighbouring intervals of the same length differ. -/
theorem Stretch.mass_diff (h : Stretch f α β φ s) (hf : Density f) {x e : ℝ} (he : 0 < e)
    (hx : α ≤ x) (hy : x + e + e ≤ β) :
    s * e * e ≤ |(∫ t in x..x + e, f t) - ∫ t in x + e..x + e + e, f t| := by
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.integrable.intervalIntegrable
  have hj : IntervalIntegrable (fun t => f (t + e)) volume x (x + e) :=
    (hf.integrable.comp_add_right e).intervalIntegrable
  have h1 : ∫ t in x + e..x + e + e, f t = ∫ t in x..x + e, f (t + e) := by
    rw [intervalIntegral.integral_comp_add_right]
  have h2 : ∫ _ in x..x + e, s * e = s * e * e := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hle : x ≤ x + e := by linarith
  have mem {t : ℝ} (ht : t ∈ Icc x (x + e)) : t ∈ Icc α β ∧ t + e ∈ Icc α β :=
    ⟨⟨hx.trans ht.1, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  rw [h1, ← h2]
  rcases h.slope with k | k
  · rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    rw [← intervalIntegral.integral_sub hj (hi _ _)]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const (hj.sub (hi _ _)) ?_
    intro t ht
    have := k t (mem ht).1 (t + e) (mem ht).2 (by linarith)
    simpa using this
  · refine le_trans ?_ (le_abs_self _)
    rw [← intervalIntegral.integral_sub (hi _ _) hj]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const ((hi _ _).sub hj) ?_
    intro t ht
    have := k t (mem ht).1 (t + e) (mem ht).2 (by linarith)
    simpa using this

/-- What is needed of the two outer pieces: length, expected count and error. Without an outer bin
all but the length are zero. -/
def Piece (φ s e h m w : ℝ) : Prop :=
  e ≤ h ∧ w ^ 2 ≤ s ^ 2 * e ^ 3 / (48 * φ) * max (2 * φ * e) m

/-- **The gain of the three cuts.** -/
theorem Calm.gain (hc : Calm f X α β φ s) (h : Stretch f α β φ s) (hf : Density f) (hn : 0 < n)
    {h₁ h₄ m₁ m₄ w₁ w₄ : ℝ} (g1 : Piece φ s ((β - α) / 4) h₁ m₁ w₁)
    (g4 : Piece φ s ((β - α) / 4) h₄ m₄ w₄) :
    (w₁ ^ 2 / h₁ - m₁ ^ 2 / h₁) + (binLoss f n (at' X (cut α β 1)) (at' X (cut α β 2)) +
      binLoss f n (at' X (cut α β 2)) (at' X (cut α β 3))) + (w₄ ^ 2 / h₄ - m₄ ^ 2 / h₄) +
      (m₁ + (∫ t in cut α β 1..cut α β 3, f t) + m₄) ^ 2 /
        (h₁ + (cut α β 3 - cut α β 1) + h₄) ≤ -room α β s := by
  have hlt := h.lt
  have hs := h.slope_pos
  have hφ := h.top_pos hf
  set e := (β - α) / 4 with he'
  have he : 0 < e := by positivity [sub_pos.2 hlt]
  have e1 : cut α β 2 = cut α β 1 + e := by unfold cut; ring
  have e2 : cut α β 3 = cut α β 1 + e + e := by unfold cut; ring
  have e3 : α ≤ cut α β 1 := by unfold cut; linarith
  have e4 : cut α β 1 + e + e ≤ β := by unfold cut; linarith
  have c (v : ℝ) : below X (at' X v).1 ≤ (at' X v).2 ∧ (at' X v).2 ≤ upto X (at' X v).1 :=
    ⟨le_rfl, FreeCuts.below_le_upto X v⟩
  have k2 := (hc 1 (by simp)).right hf hn (c (cut α β 2)) (by simp only [at']; linarith)
  have k3 := (hc 3 (by simp)).left hf hn (c (cut α β 2)) (by simp only [at']; linarith)
  have b1 := bin_err f n (p := at' X (cut α β 1)) (q := at' X (cut α β 2))
    (by simp only [at']; linarith)
  have b2 := bin_err f n (p := at' X (cut α β 2)) (q := at' X (cut α β 3))
    (by simp only [at']; linarith)
  simp only [at'] at k2 k3 b1 b2 ⊢
  rw [b1, b2]
  have m2 := h.mass_le hf (x := cut α β 1) (y := cut α β 2) e3 (by linarith) (by linarith)
  have m3 := h.mass_le hf (x := cut α β 2) (y := cut α β 3) (by linarith) (by linarith)
    (by linarith)
  have m4 := h.mass_diff hf he e3 e4
  rw [← e2, ← e1] at m4
  have m5 : ∫ t in cut α β 1..cut α β 3, f t = (∫ t in cut α β 1..cut α β 2, f t) +
      ∫ t in cut α β 2..cut α β 3, f t :=
    (intervalIntegral.integral_add_adjacent_intervals hf.integrable.intervalIntegrable
      hf.integrable.intervalIntegrable).symm
  rw [show cut α β 2 - cut α β 1 = e by linarith] at m2 ⊢
  rw [show cut α β 3 - cut α β 2 = e by linarith] at m3 ⊢
  have e5 : s ^ 2 * e ^ 3 / (48 * φ) = e * (s * e) ^ 2 / (48 * φ) := by ring
  unfold Piece at g1 g4
  rw [e5] at g1 g4 k2 k3
  have key := gain_four he (mul_pos hs he) (by nlinarith) g1.1 g4.1 m2 m3 m4 g1.2 k2 k3 g4.2
  have e6 : room α β s = e * (s * e) ^ 2 / 4 := by simp only [room, he']; ring
  rw [e6, m5]
  refine le_trans (le_of_eq ?_) key
  rw [show h₁ + (cut α β 3 - cut α β 1) + h₄ = h₁ + e + e + h₄ by linarith, ← add_assoc m₁]
  ring

/-- **Three more knots** in a stretch without a knot. -/
theorem Calm.improve (hc : Calm f X α β φ s) (h : Stretch f α β φ s) (hf : Density f) (hn : 0 < n)
    (hne : s₁ ++ s₂ ≠ []) (hX : ∀ z ∈ s₁ ++ s₂, below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1)
    (h1 : ∀ z ∈ s₁, z.1 ≤ α) (h2 : ∀ z ∈ s₂, β ≤ z.1) :
    loss f n (s₁ ++ at' X (cut α β 1) :: at' X (cut α β 2) :: at' X (cut α β 3) :: s₂) +
      room α β s ≤ loss f n (s₁ ++ s₂) := by
  have hlt := h.lt
  have hφ : 0 < φ := (mul_pos h.slope_pos (sub_pos.2 hlt)).trans_le (h.top_pos hf)
  have he : 0 < (β - α) / 4 := by linarith
  have e1 : cut α β 1 = α + (β - α) / 4 := by unfold cut; ring
  have e3 : cut α β 3 = β - (β - α) / 4 := by unfold cut; ring
  have hu : (0:ℝ) ≤ s ^ 2 * ((β - α) / 4) ^ 3 / (48 * φ) := by positivity
  -- the outer pieces
  have none : Piece φ s ((β - α) / 4) ((β - α) / 4) 0 0 :=
    ⟨le_rfl, by simpa using mul_nonneg hu (le_max_of_le_left (by positivity))⟩
  have L (p : Knot) (hp : p ∈ s₁) : p.1 < cut α β 1 ∧ Piece φ s ((β - α) / 4) (cut α β 1 - p.1)
      (∫ t in p.1..cut α β 1, f t) (err f n p (at' X (cut α β 1))) := by
    have := h1 p hp
    exact ⟨by linarith, by linarith,
      (hc 1 (by simp)).left hf hn (hX p (by simp [hp])) (by linarith)⟩
  have R (q : Knot) (hq : q ∈ s₂) : cut α β 3 < q.1 ∧ Piece φ s ((β - α) / 4) (q.1 - cut α β 3)
      (∫ t in cut α β 3..q.1, f t) (err f n (at' X (cut α β 3)) q) := by
    have := h2 q hq
    exact ⟨by linarith, by linarith,
      (hc 3 (by simp)).right hf hn (hX q (by simp [hq])) (by linarith)⟩
  have pos (x : ℝ) {y : ℝ} (hy : 0 < y) : 0 ≤ x ^ 2 / y := by positivity
  have hw : 0 < cut α β 3 - cut α β 1 := by linarith
  have bl (p : Knot) (hp : p.1 < cut α β 1) := bin_err f n (p := p) (q := at' X (cut α β 1)) hp
  have br (q : Knot) (hq : cut α β 3 < q.1) := bin_err f n (p := at' X (cut α β 3)) (q := q) hq
  rcases List.eq_nil_or_concat s₁ with rfl | ⟨t, p, rfl⟩ <;> cases s₂ with
  | nil => ?_
  | cons q r => ?_
  · simp at hne
  · obtain ⟨q1, q2⟩ := R q (by simp)
    have key := hc.gain h hf hn none q2
    have := pos (0 + (∫ t in cut α β 1..cut α β 3, f t) + ∫ t in cut α β 3..q.1, f t)
      (show 0 < (β - α) / 4 + (cut α β 3 - cut α β 1) + (q.1 - cut α β 3) by linarith)
    have hq := br q q1
    simp only [List.nil_append, loss]
    simp only [at'] at key hq ⊢
    norm_num at key this
    linarith
  · obtain ⟨p1, p2⟩ := L p (by simp)
    have key := hc.gain h hf hn p2 none
    have := pos ((∫ t in p.1..cut α β 1, f t) + (∫ t in cut α β 1..cut α β 3, f t) + 0)
      (show 0 < (cut α β 1 - p.1) + (cut α β 3 - cut α β 1) + (β - α) / 4 by linarith)
    have hp := bl p p1
    simp only [List.concat_eq_append, List.append_nil, List.append_assoc, List.cons_append,
      List.nil_append, FreeCuts.loss_append t p [at' X (cut α β 1), _, _], loss]
    simp only [at'] at key hp ⊢
    norm_num at key this
    linarith
  · obtain ⟨p1, p2⟩ := L p (by simp)
    obtain ⟨q1, q2⟩ := R q (by simp)
    have key := hc.gain h hf hn p2 q2
    have b3 := bin_err f n (p := p) (q := q) (by linarith)
    have b4 := pos (err f n p q) (show 0 < q.1 - p.1 by linarith)
    have hp := bl p p1
    have hq := br q q1
    have hi (x y : ℝ) : IntervalIntegrable f volume x y := hf.integrable.intervalIntegrable
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      show cut α β 1 - p.1 + (cut α β 3 - cut α β 1) + (q.1 - cut α β 3) = q.1 - p.1 by ring] at key
    simp only [List.concat_eq_append, List.append_assoc, List.cons_append, List.nil_append,
      FreeCuts.loss_append t p (at' X (cut α β 1) :: _), FreeCuts.loss_append t p (q :: r), loss]
    simp only [at'] at key hp hq ⊢
    linarith

/-! ## All kinds of histograms -/

theorem cut_mem (h : α < β) : cut α β 1 < cut α β 2 ∧ cut α β 2 < cut α β 3 ∧ α < cut α β 1 ∧
    cut α β 3 < β := by
  unfold cut; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem split_free (hc : Steps t) (h : α < β) (ht : ¬Hits α β t) :
    ∃ s₁ s₂, t = s₁ ++ s₂ ∧ (∀ z ∈ s₁, z.1 ≤ α) ∧ ∀ z ∈ s₂, β ≤ z.1 := by
  obtain ⟨c1, c2, c3, c4⟩ := cut_mem h
  have h0 : ∀ z ∈ t, z.1 ≤ α ∨ β ≤ z.1 := fun z hz => by
    by_contra! h1
    exact ht ⟨z, hz, h1.1, h1.2⟩
  obtain ⟨s₁, s₂, rfl, h1, h2⟩ := split_gap hc (u := cut α β 1) (w := cut α β 3)
    (fun z hz => (h0 z hz).imp (fun k => by linarith) fun k => by linarith) (by linarith)
  refine ⟨s₁, s₂, rfl, fun z hz => (h0 z (by simp [hz])).resolve_right fun k => ?_,
    fun z hz => (h0 z (by simp [hz])).resolve_left fun k => ?_⟩
  · linarith [h1 z hz]
  · linarith [h2 z hz]

/-- The new list is a core again. -/
theorem add_core (h : α < β) (hI : Icc α β ⊆ D) (hs : IsCore D X (s₁ ++ s₂))
    (h1 : ∀ z ∈ s₁, z.1 ≤ α) (h2 : ∀ z ∈ s₂, β ≤ z.1) :
    IsCore D X (s₁ ++ at' X (cut α β 1) :: at' X (cut α β 2) :: at' X (cut α β 3) :: s₂) := by
  obtain ⟨c1, c2, c3, c4⟩ := cut_mem h
  exact hs.add c1 c2 ((Icc_subset_Icc c3.le c4.le).trans hI) (fun z hz => (h1 z hz).trans_lt c3)
    fun z hz => c4.trans_le (h2 z hz)

theorem Calm.core (hc : Calm f X α β φ s) (h : Stretch f α β φ s) (hf : Density f) (hn : 0 < n)
    (hI : Icc α β ⊆ D) (ht : IsCore D X t) (hno : ¬Hits α β t) :
    ∃ t', IsCore D X t' ∧ loss f n t' + room α β s ≤ loss f n t := by
  obtain ⟨-, a1, -, -, -, a5⟩ := isCore_iff.1 ht
  obtain ⟨s₁, s₂, rfl, h1, h2⟩ := split_free a1 h.lt hno
  exact ⟨_, add_core h.lt hI ht h1 h2, hc.improve h hf hn (isCore_iff.1 ht).1 a5 h1 h2⟩

theorem Calm.hist (hc : Calm f X α β φ s) (h : Stretch f α β φ s) (hf : Density f) (hn : 0 < n)
    (hI : Icc α β ⊆ D) (ht : IsHist D X t) (hno : ¬Hits α β t) :
    ∃ t', IsHist D X t' ∧ loss f n t' + room α β s ≤ loss f n t := by
  -- a bounded part of `D` that contains all knots
  set D' := D ∩ ({x | ∃ z ∈ t, z.1 = x} ∪ Icc α β)
  have hb : Bornology.IsBounded D' := by
    refine Bornology.IsBounded.subset (Bornology.IsBounded.union ?_ (Metric.isBounded_Icc _ _))
      inter_subset_right
    refine Set.Finite.isBounded ?_
    exact ((List.finite_toSet t).image Prod.fst).subset fun x ⟨z, hz, e⟩ => ⟨z, hz, e⟩
  have ht' : IsHist D' X t := ⟨ht.chain, ht.first, ht.last,
    fun z hz => ⟨ht.place z hz, .inl ⟨z, hz, rfl⟩⟩, ht.count⟩
  obtain ⟨t', h1, h2⟩ := hc.core h hf hn (D := D') (fun x hx => ⟨hI hx, .inr hx⟩)
    (Gap.core_of_hist ht').1 hno
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := isCore_iff.1 h1
  refine ⟨t', ⟨a1, ?_, ?_, fun z hz => (a4 z hz).1, a5⟩, h2⟩
  · have e := List.head?_eq_some_head a0
    exact ⟨_, e, (a2 _ e).resolve_right (not_not.2 hb.bddBelow)⟩
  · have e := List.getLast?_eq_some_getLast a0
    exact ⟨_, e, (a3 _ e).resolve_right (not_not.2 hb.bddAbove)⟩

theorem Calm.seg (hc : Calm f X α β φ s) (h : Stretch f α β φ s) (hf : Density f) (hn : 0 < n)
    (hI : Icc α β ⊆ D) (hp : p.1 ≤ α) (hq : β ≤ q.1) (ht : IsSeg (Gap.knots D X) p q t)
    (hno : ¬Hits α β t) :
    ∃ t', IsSeg (Gap.knots D X) p q t' ∧ loss f n t' + room α β s ≤ loss f n t := by
  obtain ⟨s₁, s₂, rfl, h1, h2⟩ := split_free ht.chain h.lt hno
  have hne : s₁ ++ s₂ ≠ [] := fun e => by simpa [e] using ht.first
  have hX : ∀ z ∈ s₁ ++ s₂, below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1 := fun z hz => (ht.mem z hz).2
  have hcore : IsCore univ X (s₁ ++ s₂) := isCore_iff.2 ⟨hne, ht.chain,
    fun _ _ => .inr not_bddBelow_univ, fun _ _ => .inr not_bddAbove_univ, fun _ _ => mem_univ _, hX⟩
  obtain ⟨-, a1, -, -, -, a5⟩ := isCore_iff.1 (add_core h.lt (subset_univ _) hcore h1 h2)
  obtain ⟨c1, c2, c3, c4⟩ := cut_mem h.lt
  refine ⟨_, ⟨a1, ?_, ?_, fun z hz => ⟨?_, a5 z hz⟩⟩, hc.improve h hf hn hne hX h1 h2⟩
  · have := ht.first
    cases s₁ with
    | cons y l => simpa using this
    | nil =>
      have := h2 p (List.mem_of_mem_head? (by simpa using this))
      linarith [h.lt]
  · have := ht.last
    cases s₂ with
    | cons y l => simpa using this
    | nil =>
      have := h1 q (List.mem_of_mem_getLast? (by simpa using this))
      linarith [h.lt]
  · have old (z) (hz : z ∈ s₁ ++ s₂) : z.1 ∈ D := (ht.mem z hz).1
    simp only [List.mem_append, List.mem_cons] at hz old
    rcases hz with hz | rfl | rfl | rfl | hz
    · exact old z (.inl hz)
    · exact hI ⟨by simp only [at']; linarith, by simp only [at']; linarith⟩
    · exact hI ⟨by simp only [at']; linarith, by simp only [at']; linarith⟩
    · exact hI ⟨by simp only [at']; linarith, by simp only [at']; linarith⟩
    · exact old z (.inr hz)

theorem Calm.fit (hc : Calm f X α β φ s) (h : Stretch f α β φ s) (hf : Density f) (hn : 0 < n)
    (hD : D.OrdConnected) {τ : ℝ} {B : OracleCount.Bins} (hB : NearD D f X τ B) {e : ℝ × ℝ}
    (he : e ∈ B) (h1 : e.1 ≤ α) (h2 : β ≤ e.2) : room α β s ≤ τ := by
  obtain ⟨l, r⟩ := e
  dsimp only at h1 h2
  obtain ⟨c1, c2, c3, c4⟩ := cut_mem h.lt
  set u := cut α β 1
  set m := cut α β 2
  set w := cut α β 3
  have b1 := Profile.Tails.Cross.fit_split hB.1 hD he (show l < u by linarith)
    (show u < r by linarith)
  have m1 : (u, r) ∈ OracleCount.splitBin B l u r := by simp [OracleCount.splitBin]
  have b2 := Profile.Tails.Cross.fit_split b1 hD m1 c1 (show m < r by linarith)
  have m2 : (m, r) ∈ OracleCount.splitBin (OracleCount.splitBin B l u r) u m r := by
    simp [OracleCount.splitBin]
  have b3 := hB.2 _ (Profile.Tails.Cross.fit_split b2 hD m2 c2 (show w < r by linarith))
  rw [split_sum b2.1 m2 c2 (by linarith), split_sum b1.1 m1 c1 (by linarith),
    split_sum hB.1.1 he (by linarith) (by linarith)] at b3
  have cl (v : ℝ) : below X (at' X v).1 ≤ (at' X v).2 ∧ (at' X v).2 ≤ upto X (at' X v).1 :=
    ⟨le_rfl, FreeCuts.below_le_upto X v⟩
  have key := hc.improve h hf hn (s₁ := [at' X l]) (s₂ := [at' X r]) (by simp)
    (by simpa using ⟨cl l, cl r⟩) (by simpa [at'] using h1) (by simpa [at'] using h2)
  have bv {x y : ℝ} (hxy : x < y) :
      binLoss f n (at' X x) (at' X y) = OracleCount.binValue f X x y := binLoss_left f X hxy
  simp only [List.cons_append, List.nil_append, loss] at key
  rw [bv (show l < u by linarith), bv c1, bv c2, bv (show w < r by linarith),
    bv (show l < r by linarith)] at key
  linarith

/-- **All kinds of histograms have a knot in the stretch.** -/
theorem Calm.short (hc : Calm f X α β φ s) (h : Stretch f α β φ s) (hf : Density f) (hn : 0 < n) :
    Short f X α β (room α β s) where
  hist D _ hI ε t hε ht := by
    by_contra hno
    obtain ⟨t', h1, h2⟩ := hc.hist h hf hn hI ht.1 hno
    linarith [ht.2 t' h1]
  core D _ hI ε t hε ht hle := by
    by_contra hno
    obtain ⟨t', h1, h2⟩ := hc.core h hf hn hI ht hno
    linarith [hle t' h1]
  seg p q hp hq D hI ε t hε ht hle := by
    by_contra hno
    obtain ⟨t', h1, h2⟩ := hc.seg h hf hn hI hp hq ht hno
    linarith [hle t' h1]
  fit D hD τ B hτ hB e he h1 := absurd (hc.fit h hf hn hD hB he h1.1 h1.2) (not_le.2 hτ)

end TameBins.Long
