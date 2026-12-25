module

public import TameBins.SureCut
public import TameBins.EdgeDense
import Mathlib.Tactic

/-!
# The common knot of a dyadic shell

`f` is slowly varying on `I` in the coordinate `t` (`Edge.Slow`), and `[T,2T]` is a shell with many
units. If there is a local cut in the shell and `Long.Tame` holds on both sides of it, then all best
lists over the shell can take the same knot, and they change only in the shell (`take_shell`). So do the
best histograms, if they have knots in `I` next to the shell (`cut_shell`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open FreeCuts (Knot below upto)
open OracleCount (draw)
open Edge (Slow Opt IsPart mass)
open Edge.Dense (off len size Blocks numbers mid_gain hits)
open Edge.Out (span opt_congr)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D I : Set ℝ} {s r : List Knot} {p x y : Knot}
  {e : Option Knot} {a b T τ : ℝ}

/-- What holds for the shell `[T,2T]` and one sample. -/
structure Shell (f : ℝ → ℝ) (I : Set ℝ) {n : ℕ} (X : Fin n → ℝ) (T : ℝ) : Prop where
  low : T ∈ off I
  high : 2 * T ∈ I
  many : 256 ≤ size f n T
  cut : ∃ τ, Rigid.LocalCut f n (draw n X) T (2 * T) (T + len f n T) (T + 2 * len f n T) τ
  tame : Blocks f n (off I) (3 / 4) T (draw n X)

/-- **All best lists over the shell can take the same knot.** -/
theorem take_shell (hf : Density f) (hs : Slow f I) (hI : IsClosed I) (hn : 0 < n)
    (hX : Function.Injective X) (hX0 : ∀ i, X i ≠ 0) (h : Shell f I X T) :
    ∃ z : Knot, z.1 ∈ Ioo T (2 * T) ∧ ∀ p e s, Opt (mass f n) I X p e s → p.1 ≤ T →
      (∀ q ∈ e, 2 * T ≤ q.1) → ∃ s', Opt (mass f n) I X p e s' ∧ z ∈ s' ∧
        ∀ w : Knot, w.1 ∉ Ioo T (2 * T) → (w ∈ s' ↔ w ∈ s) := by
  obtain ⟨hT, hT2, hK, ⟨τ, hτ⟩, ⟨w1, w2⟩, -⟩ := h
  obtain ⟨H, -, -, -, h0, h6, -⟩ := numbers hs hn hT hT2 hK
  have hsub := Edge.Dense.Icc_off hs hT hT2
  have hoff : (off I).OrdConnected := hs.interval.inter ordConnected_Ioi
  have hIc : Icc T (2 * T) ⊆ I := hsub.trans inter_subset_left
  have st {α β : ℝ} (h1 : T ≤ α) (h2 : α < β) (h3 : β ≤ 2 * T) :=
    Edge.Dense.stretch hs hT hT2 hoff Subset.rfl hsub h1 h2 h3
  have s1 := st (α := T) (β := T + len f n T) le_rfl (by linarith) (by linarith)
  have s2 := st (α := T + 2 * len f n T) (β := T + 3 * len f n T) (by linarith) (by linarith)
    (by linarith)
  obtain ⟨a1, a2, a3⟩ := mid_gain w1 s1 hf hn (Edge.Dense.anti hs) hs.nonneg hs.interval hX0
  obtain ⟨b1, b2, b3⟩ := mid_gain w2 s2 hf hn (Edge.Dense.anti hs) hs.nonneg hs.interval hX0
  refine ⟨(τ, below X τ), ⟨by have := hτ.1.1; simp only; linarith,
    by have := hτ.1.2; simp only; linarith⟩, fun p e s ho hp he => ?_⟩
  obtain ⟨y, hy, y1, y2⟩ := hits ho a1 (Long.mid_mem s1.lt).1 (Long.mid_mem s1.lt).2 a2 a3 hp
    fun q hq => by linarith [he q hq]
  obtain ⟨q, hq, q1, q2⟩ := hits ho b1 (Long.mid_mem s2.lt).1 (Long.mid_mem s2.lt).2 b2 b3
    (by linarith) fun q hq => by linarith [he q hq]
  obtain ⟨s', c1, c2, c3⟩ := Edge.cutInsert f I n n X T (2 * T) (T + len f n T) (T + 2 * len f n T) τ
    hf hn hX hI hIc (hs.continuousOn hIc hT.2) hτ p e s ho y hy q hq y1.le y2 q1 (by linarith)
  refine ⟨s', c1, c2, fun w hw => c3 w ?_⟩
  by_contra! h
  exact hw ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A best list may be changed to the right of one of its knots. -/
theorem change_right (ho : Opt (mass f n) D X p e s) (hx : x ∈ s) :
    ∃ r, Opt (mass f n) D X x e r ∧ (∀ w ∈ s, x.1 ≤ w.1 → w ∈ r) ∧ ∀ (A : Set ℝ) (r' : List Knot),
      Opt (mass f n) D X x e r' → (∀ w : Knot, w.1 ∉ A → (w ∈ r' ↔ w ∈ r)) →
        ∃ s', Opt (mass f n) D X p e s' ∧ (∀ w ∈ r', w ∈ s') ∧
          ∀ w : Knot, w.1 ∉ A → (w ∈ s' ↔ w ∈ s) := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
  obtain ⟨h1, h2⟩ := Edge.Parts.split ho
  refine ⟨_, h2, fun w hw hwx => ?_, fun A r' hr' hA => ?_⟩
  · refine (List.mem_append.1 hw).resolve_left fun h => ?_
    have := (List.pairwise_append.1 (Rest.steps_iff.1 ho.1.chain)).2.2 w h x (by simp)
    linarith [this.1]
  obtain ⟨v', rfl⟩ := Edge.Parts.eq_cons hr'.1
  refine ⟨_, Edge.Parts.join ho hx h1 hr', fun w hw => List.mem_append_right _ hw, fun w hw => ?_⟩
  rw [List.mem_append, List.mem_append, hA w hw]

/-- The same to the left of a knot. -/
theorem change_left (ho : Opt (mass f n) D X p e s) (hy : y ∈ s) :
    ∃ r, Opt (mass f n) D X p (some y) r ∧
      ∀ (A : Set ℝ) (r' : List Knot), Opt (mass f n) D X p (some y) r' →
        (∀ w : Knot, w.1 ∉ A → (w ∈ r' ↔ w ∈ r)) → ∃ s', Opt (mass f n) D X p e s' ∧
          (∀ w ∈ r', w ∈ s') ∧ ∀ w : Knot, w.1 ∉ A → (w ∈ s' ↔ w ∈ s) := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hy
  obtain ⟨h1, h2⟩ := Edge.Parts.split ho
  have mem (u : List Knot) (w : Knot) : w ∈ u ++ y :: v ↔ w ∈ u ++ [y] ∨ w ∈ v := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
  refine ⟨_, h1, fun A r' hr' hA => ?_⟩
  obtain ⟨u', rfl⟩ := Edge.Parts.eq_snoc hr'.1
  refine ⟨_, Edge.Parts.join ho hy hr' h2, fun w hw => (mem u' w).2 (.inl hw), fun w hw => ?_⟩
  rw [mem, mem, hA w hw]

/-- **The common knot for histograms**, if they have knots in `I` next to the shell. -/
theorem cut_shell (hf : Density f) (hs : Slow f I) (hI : IsClosed I) (hn : 0 < n)
    (hX : Function.Injective X) (hX0 : ∀ i, X i ≠ 0) (h : Shell f I X T) (hID : I ⊆ D)
    (hab : Icc a b ⊆ I) (ha : a ≤ T) (hb : 2 * T ≤ b)
    (hx : ∀ s, Gap.IsBest f D X s → ∃ x ∈ s, x.1 ∈ I ∧ x.1 ≤ T ∧
      (Ici x.1 ⊆ I ∨ ∃ y ∈ s, y.1 ∈ I ∧ 2 * T ≤ y.1)) : Cut f D X a b T (2 * T) := by
  obtain ⟨z, hz, H⟩ := take_shell hf hs hI hn hX hX0 h
  have hT0 := h.low.2
  refine ⟨z, hz, fun s hs' => ?_, fun t ht => ?_⟩
  · obtain ⟨x, hxs, hxI, hxT, hright⟩ := hx s hs'
    obtain ⟨p, e, ho, he, back⟩ := Edge.Err.core_opt hf hn hs'
    obtain ⟨r, hr, r1, r2⟩ := change_right ho hxs
    suffices ∃ r', Opt (mass f n) D X x e r' ∧ z ∈ r' ∧
        ∀ w : Knot, w.1 ∉ Ioo T (2 * T) → (w ∈ r' ↔ w ∈ r) by
      obtain ⟨r', k1, k2, k3⟩ := this
      obtain ⟨s', j1, j2, j3⟩ := r2 _ r' k1 k3
      exact ⟨s', back _ j1, j2 z k2, j3⟩
    rcases hright with hright | ⟨y, hys, hyI, hyT⟩
    · obtain rfl : e = none := he fun ⟨B, hB⟩ => by
        have := hB (hID (hright (show max x.1 (B + 1) ∈ Ici x.1 from le_max_left _ _)))
        linarith [le_max_right x.1 (B + 1)]
      have hc : ∀ t ∈ span x none, t ∈ I ↔ t ∈ D := fun t ht =>
        ⟨fun h => hID h, fun _ => hright ht.1⟩
      obtain ⟨r', k1, k2, k3⟩ := H x none r ((opt_congr hc).2 hr) hxT (by simp)
      exact ⟨r', (opt_congr hc).1 k1, k2, k3⟩
    · -- the knot `y` is in the right part
      have hyr : y ∈ r := r1 y hys (by have : 0 < T := hT0; linarith)
      obtain ⟨q, hq, q3⟩ := change_left hr hyr
      have hc : ∀ t ∈ span x (some y), t ∈ I ↔ t ∈ D := fun t ht =>
        ⟨fun h => hID h, fun _ => hs.interval.out hxI hyI ⟨ht.1, ht.2 y rfl⟩⟩
      obtain ⟨r', k1, k2, k3⟩ := H x (some y) q ((opt_congr hc).2 hq) hxT (by simpa using hyT)
      obtain ⟨s', j1, j2, j3⟩ := q3 _ r' ((opt_congr hc).1 k1) k3
      exact ⟨s', j1, j2 z k2, j3⟩
  · have hc : ∀ t ∈ span (a, below X a) (some (b, below X b)), t ∈ I ↔ t ∈ D := fun t ht =>
      ⟨fun h => hID h, fun _ => hab ⟨ht.1, ht.2 _ rfl⟩⟩
    have e1 (t : List Knot) := (opt_congr (V := mass f n) (X := X) (s := t) hc).trans
      (Edge.opt_iff hf.integrable hn)
    obtain ⟨t', k1, k2, k3⟩ := H _ _ t ((e1 t).2 ht) ha (by simpa using hb)
    exact ⟨t', (e1 t').1 k1, k2, k3⟩

end TameBins.Sure
