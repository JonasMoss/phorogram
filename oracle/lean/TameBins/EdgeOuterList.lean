module

public import TameBins.EdgeInterface
public import TameBins.EnvelopeKnots
public import TameBins.ZoneCompCount
public import TameBins.GapInside
import Mathlib.Tactic

/-!
# Best lists of knots: parts and exchanges

`Opt.split` and `Opt.glue`: a best list with the knot `z` is a best list up to `z` and a best list from
`z` on, and other best lists can take their places. `core_part` is the same for the part of a best core
between two of its knots, or from a knot to infinity. `part_with_cut` is `Gap.best_with_cut` for the
best parts between two knots.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Edge.Out
open FreeCuts (Knot below upto loss bins)
open Rest (inside inside_univ)
open Rigid (IsSeg)

variable {V : ℝ → ℝ} {f : ℝ → ℝ} {I D : Set ℝ} {n m : ℕ} {X : Fin m → ℝ} {p q z x y : Knot}
  {e : Option Knot} {s t u v w : List Knot} {a b : ℝ}

/-! ## Two parts of a list -/

theorem total_append (z : Knot) (v : List Knot) :
    ∀ u, total V (u ++ z :: v) = total V (u ++ [z]) + total V (z :: v)
  | [] => by simp [total]
  | [a] => by simp [total]
  | a :: b :: u => by
    have := total_append z v (b :: u)
    simp only [List.cons_append, total] at this ⊢
    linarith

theorem bins_append (z : Knot) (v : List Knot) :
    ∀ u, bins (u ++ z :: v) = bins (u ++ [z]) + bins (z :: v)
  | [] => by simp [bins]
  | [a] => by simp [bins]
  | a :: b :: u => by
    have := bins_append z v (b :: u)
    simp only [List.cons_append, bins] at this ⊢
    omega

theorem isPart_append : IsPart I X p e (u ++ z :: v) ↔
    IsPart I X p (some z) (u ++ [z]) ∧ IsPart I X z e (z :: v) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨c1, c2⟩ := List.isChain_split.1 h1
    refine ⟨⟨c1, by cases u <;> simpa using h2, by simp, fun x hx => h4 x ?_⟩, ⟨c2, rfl,
      fun q hq => ?_, fun x hx => h4 x (by simp only [List.mem_append]; exact .inr hx)⟩⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
    · have := h3 q hq
      rwa [List.getLast?_append_of_ne_nil _ (by simp)] at this
  · rintro ⟨⟨h1, h2, -, h4⟩, ⟨k1, -, k3, k4⟩⟩
    refine ⟨List.isChain_split.2 ⟨h1, k1⟩, by cases u <;> simpa using h2, fun q hq => ?_,
      fun x hx => ?_⟩
    · rw [List.getLast?_append_of_ne_nil _ (by simp)]; exact k3 q hq
    · rcases List.mem_append.1 hx with hx | hx
      exacts [h4 x (by simp [hx]), k4 x hx]

theorem _root_.TameBins.Edge.IsPart.snoc (h : IsPart I X p (some z) s) : ∃ u, s = u ++ [z] := by
  obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.1 (h.last z rfl)
  exact ⟨u, hu⟩

theorem _root_.TameBins.Edge.IsPart.cons
    (h : IsPart I X p e s) : ∃ v, s = p :: v := List.head?_eq_some_iff.1 h.first

/-- **The two parts of a best list are best.** -/
theorem _root_.TameBins.Edge.Opt.split (h : Opt V I X p e (u ++ z :: v)) :
    Opt V I X p (some z) (u ++ [z]) ∧ Opt V I X z e (z :: v) := by
  obtain ⟨h1, h2⟩ := isPart_append.1 h.1
  refine ⟨⟨h1, fun s hs => ?_⟩, ⟨h2, fun s hs => ?_⟩⟩
  · obtain ⟨u', rfl⟩ := hs.snoc
    have := h.2 _ (isPart_append.2 ⟨hs, h2⟩)
    rw [total_append z v u, total_append z v u'] at this
    linarith
  · obtain ⟨v', rfl⟩ := hs.cons
    have := h.2 _ (isPart_append.2 ⟨h1, hs⟩)
    rw [total_append z v u, total_append z v' u] at this
    linarith

/-- **Other best parts can take their places.** -/
theorem _root_.TameBins.Edge.Opt.glue (h : Opt V I X p e (u ++ z :: v)) (h1 : Opt V I X p
    (some z) s)
    (h2 : Opt V I X z e t) : ∃ w, Opt V I X p e w ∧ z ∈ w ∧ bins w = bins s + bins t := by
  obtain ⟨u', rfl⟩ := h1.1.snoc
  obtain ⟨v', rfl⟩ := h2.1.cons
  refine ⟨u' ++ z :: v', ⟨isPart_append.2 ⟨h1.1, h2.1⟩, fun r hr => le_trans ?_ (h.2 r hr)⟩,
    by simp, bins_append ..⟩
  obtain ⟨k1, k2⟩ := h.split
  have a1 := h1.2 _ k1.1
  have a2 := h2.2 _ k2.1
  rw [total_append z v u, total_append z v' u']
  linarith

/-- A part between two knots of a best list. -/
theorem _root_.TameBins.Edge.Opt.sub_part (h : Opt V I X p e s) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x.1 < y.1) :
    ∃ u m v, s = u ++ x :: (m ++ y :: v) ∧ Opt V I X x (some y) (x :: (m ++ [y])) := by
  obtain ⟨u, m, v, rfl⟩ := Gap.exists_split h.1.chain hx hy hxy
  refine ⟨u, m, v, rfl, ?_⟩
  have h1 := h.split.2
  rw [← List.cons_append] at h1
  simpa using h1.split.1

/-- **The exchange of a part between two knots.** -/
theorem _root_.TameBins.Edge.Opt.exchange (h : Opt V I X p e s) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x.1 < y.1)
    (ht : Opt V I X x (some y) t) : ∃ s' r, Opt V I X p e s' ∧ (∀ z ∈ t, z ∈ s') ∧
      Opt V I X x (some y) r ∧ bins s' + bins r = bins s + bins t := by
  obtain ⟨u, m, v, rfl, h1⟩ := h.sub_part hx hy hxy
  obtain ⟨t', rfl⟩ := ht.1.cons
  have h2 := h.split
  have h3 := h2.2
  rw [← List.cons_append] at h3
  obtain ⟨v₂, hv₂⟩ := ht.1.snoc
  -- the new list, written out
  have h4 : Opt V I X x e (v₂ ++ y :: v) := by
    refine ⟨isPart_append.2 ⟨hv₂ ▸ ht.1, h3.split.2.1⟩, fun r hr => le_trans ?_ (h3.2 r hr)⟩
    have := ht.2 _ h1.1
    rw [total_append y v v₂, ← hv₂, total_append y v (x :: m)]
    simpa using this
  obtain ⟨v₃, hv₃⟩ := h4.1.cons
  refine ⟨u ++ x :: v₃, _, ⟨isPart_append.2 ⟨h2.1.1, hv₃ ▸ h4.1⟩, fun r hr =>
    le_trans ?_ (h.2 r hr)⟩, fun z hz => ?_, h1, ?_⟩
  · have := h4.2 _ h3.1
    rw [total_append x v₃ u, total_append x (m ++ y :: v) u, ← hv₃]
    simpa using this
  · rw [List.mem_append, ← hv₃]
    rw [hv₂] at hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto
  · rw [bins_append x v₃ u, bins_append x (m ++ y :: v) u, ← hv₃, bins_append y v v₂, ← hv₂,
      ← List.cons_append (as := m) (bs := y :: v), bins_append y v (x :: m), List.cons_append]
    omega

/-! ## The places -/

/-- The places from `p` to `e`. -/
def span (p : Knot) (e : Option Knot) : Set ℝ := {x | p.1 ≤ x ∧ ∀ q ∈ e, x ≤ q.1}

theorem _root_.TameBins.Edge.IsPart.places (h : IsPart I X p e s) : ∀ z ∈ s, z.1 ∈ span p e := by
  intro z hz
  have h1 := FreeCuts.Notch.chain_iff.1 h.chain
  constructor
  · obtain ⟨v, rfl⟩ := h.cons
    rcases List.mem_cons.1 hz with rfl | hz
    exacts [le_rfl, ((List.pairwise_cons.1 h1).1 z hz).1.le]
  · rintro q hq
    obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.1 (h.last q hq)
    rcases List.mem_append.1 hz with hz | hz
    · exact ((List.pairwise_append.1 h1).2.2 z hz q (by simp)).1.le
    · simp only [List.mem_singleton] at hz; rw [hz]

theorem _root_.TameBins.Edge.IsPart.congr (h : IsPart I X p e s)
    (hI : ∀ x ∈ span p e, x ∈ I → x ∈ D) :
    IsPart D X p e s :=
  ⟨h.chain, h.first, h.last, fun z hz => ⟨hI _ (h.places z hz) (h.mem z hz).1, (h.mem z hz).2⟩⟩

theorem opt_congr (hI : ∀ x ∈ span p e, x ∈ I ↔ x ∈ D) : Opt V I X p e s ↔ Opt V D X p e s :=
  ⟨fun h => ⟨h.1.congr fun x hx => (hI x hx).1, fun r hr => h.2 r (hr.congr fun x hx => (hI x hx).2)⟩,
    fun h => ⟨h.1.congr fun x hx => (hI x hx).2, fun r hr => h.2 r (hr.congr fun x hx => (hI x hx).1)⟩⟩

theorem inside_all {I J : Set ℝ} : ∀ {s : List Knot}, (∀ x ∈ s, x.1 ∈ I ↔ x.1 ∈ J) →
    inside I s = inside J s
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: s, h => by
    classical
    simp only [inside, h p (by simp), h q (by simp)]
    rw [inside_all fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem _root_.TameBins.Edge.Opt.bins_eq (h : Opt V I X p e s) {J : Set ℝ}
    (hJ : span p e ⊆ J) : bins s = inside J s := by
  rw [← inside_univ]
  exact inside_all fun x hx => ⟨fun _ => hJ (h.1.places x hx), fun _ => mem_univ _⟩

/-- A bound for the parts in `[a,b]` is a bound for the bins of a best list in `[a,b]`. -/
theorem _root_.TameBins.Edge.Opt.inside_le {Y : ℝ} (h : Opt V I X p e s) (hY : 0 ≤ Y)
    (H : ∀ x y t, a ≤ x.1 → y.1 ≤ b → Opt V I X x (some y) t → (bins t : ℝ) ≤ Y) :
    (inside (Icc a b) s : ℝ) ≤ Y := by
  have hc := h.1.chain
  rcases Envelope.inside_eq (a := a) (b := b) hc with h0 | ⟨u, x, k, y, v, e1, h1, h2, h3⟩
  · rw [h0]; simpa using hY
  · subst e1
    rw [h3, contents_length]
    have h4 := h.split.2
    rw [← List.cons_append] at h4
    exact H x y _ h1 h2 (by simpa using h4.split.1)

end TameBins.Edge.Out
