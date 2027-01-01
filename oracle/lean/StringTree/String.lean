module

public import StringTree.Main
import Mathlib.Tactic

/-! # The taut string is a greedy tree

Theorem 1 of section 1 of oracle/notes/raw-trees.md for the taut string of a sample. Take two points
a, c where the string touches the upper wall, and suppose that it only turns up between them.

* `string_tree`: start with the bin [a,c] and cut at the leftmost lowest point of the empirical
  distribution function below its chord, until there is none. This stops, and the cuts are the
  vertices of the string between a and c.
* `string_tree_ties`: if ties are broken in another way there may be more cuts, but every vertex is a
  cut and the string is a line on every bin.
* `string_tree_early`: if the tree stops early, all its cuts are still on the wall.
* `string_tree_down`: the same where the string touches the lower wall and only turns down.

`grenander_tree` is the case without a tube, for a density that is known to increase. -/

open Set
@[expose] public section
namespace OracleCount.StringTree
open TautString GeneralPilot

variable {n : ℕ} {X : Fin n → ℝ} {ε a c : ℝ} {B : Bins} {v : ℝ × ℝ → ℝ} {cs : List ℝ}
  {stop : ℝ → ℝ → Prop}

/-- Between a and c the string only turns up, and at a and c it touches the upper wall. -/
structure Up (X : Fin n → ℝ) (ε : ℝ) (B : Bins) (v : ℝ × ℝ → ℝ) (a c : ℝ) : Prop where
  lt : a < c
  nonneg : 0 ≤ a
  le_one : c ≤ 1
  left : path B v a = loCdf X a + ε
  right : path B v c = loCdf X c + ε
  turn : ∀ e ∈ B, ∀ e' ∈ B, e.2 = e'.1 → e.2 ∈ Ioo a c → v e < v e'

/-- Between a and c the string only turns down, and at a and c it touches the lower wall. -/
structure Down (X : Fin n → ℝ) (ε : ℝ) (B : Bins) (v : ℝ × ℝ → ℝ) (a c : ℝ) : Prop where
  lt : a < c
  nonneg : 0 ≤ a
  le_one : c ≤ 1
  left : path B v a = upCdf X a - ε
  right : path B v c = upCdf X c - ε
  turn : ∀ e ∈ B, ∀ e' ∈ B, e.2 = e'.1 → e.2 ∈ Ioo a c → v e' < v e

theorem Up.rise (H : Up X ε B v a c) {m : ℕ} {t : ℕ → ℝ} (hB : ∀ i < m, (t i, t (i+1)) ∈ B) :
    Rise (loCdf X) (path B v) ε m t (fun i => v (t i, t (i+1))) a c :=
  ⟨H.nonneg, H.le_one, H.left, H.right, fun i hi h =>
    H.turn _ (hB i (by omega)) _ (hB (i+1) hi) rfl h⟩

theorem Down.rise (H : Down X ε B v a c) {m : ℕ} {t : ℕ → ℝ} (hB : ∀ i < m, (t i, t (i+1)) ∈ B) :
    Rise (fun x => -upCdf X x) (fun x => -path B v x) ε m t (fun i => -v (t i, t (i+1))) a c :=
  ⟨H.nonneg, H.le_one, by rw [H.left]; ring, by rw [H.right]; ring, fun i hi h =>
    neg_lt_neg (H.turn _ (hB i (by omega)) _ (hB (i+1) hi) rfl h)⟩

/-- The vertices in terms of the knots. -/
theorem vertex_iff {m : ℕ} {t w : ℕ → ℝ} {L U S : ℝ → ℝ} (T : Taut L U S ε m t w) (hc : c ≤ 1)
    (hB : ∀ i < m, (t i, t (i+1)) ∈ B) (hB' : ∀ e ∈ B, ∃ i < m, e = (t i, t (i+1))) {x : ℝ}
    (hx : x ∈ Ioo a c) : (∃ e ∈ B, e.2 = x) ↔ ∃ i, i+1 < m ∧ t (i+1) = x := by
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hB' e he
    refine ⟨i, ?_, rfl⟩
    by_contra h
    have : i+1 = m := by omega
    simp only [this, T.one] at hx
    linarith [hx.2]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, hB i (by omega), rfl⟩

/-- **The taut string is a greedy tree**, where it turns up. -/
theorem string_tree (h : IsString X ε B v) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n) (hε : 0 ≤ ε)
    (H : Up X ε B v a c) :
    (∃ cs, Tree (FirstLowest (loCdf X)) (Done (loCdf X)) a cs c) ∧
    ∀ cs, Tree (FirstLowest (loCdf X)) (Done (loCdf X)) a cs c →
      ∀ x, x ∈ cs ↔ x ∈ Ioo a c ∧ ∃ e ∈ B, e.2 = x := by
  obtain ⟨m, t, T, hB, hB'⟩ := h.taut hX hn hε
  refine ⟨up_exists X H.lt, fun cs K x => ⟨fun hx => ?_, fun ⟨hx, he⟩ => ?_⟩⟩
  · have hx' := K.mem x hx
    exact ⟨hx', (vertex_iff T H.le_one hB hB' hx').mpr ((H.rise hB).first T K x hx)⟩
  · obtain ⟨i, hi, rfl⟩ := (vertex_iff T H.le_one hB hB' hx).mp he
    exact (H.rise hB).vertex T (fun _ _ _ h => h.1) K hi hx

/-- With any choice among tied lowest points: every vertex is a cut, and the string is a line on
every bin of the tree. -/
theorem string_tree_ties (h : IsString X ε B v) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
    (hε : 0 ≤ ε) (H : Up X ε B v a c) (K : Tree (Lowest (loCdf X)) (Done (loCdf X)) a cs c) :
    (∀ e ∈ B, e.2 ∈ Ioo a c → e.2 ∈ cs) ∧
    ∀ p q, Bin a cs c p q → ∀ y ∈ Icc p q, path B v y = chord (path B v) p q y := by
  obtain ⟨m, t, T, hB, hB'⟩ := h.taut hX hn hε
  refine ⟨fun e he hx => ?_, fun p q hb => (H.rise hB).line T (fun _ _ _ h => h) K hb⟩
  obtain ⟨i, hi, h1⟩ := (vertex_iff T H.le_one hB hB' hx).mp ⟨e, he, rfl⟩
  rw [← h1] at hx ⊢
  exact (H.rise hB).vertex T (fun _ _ _ h => h) K hi hx

/-- A tree that stops early, for any reason, has all its cuts on the wall. -/
theorem string_tree_early (h : IsString X ε B v) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
    (hε : 0 ≤ ε) (H : Up X ε B v a c) (K : Tree (Lowest (loCdf X)) stop a cs c) :
    ∀ x ∈ cs, path B v x = loCdf X x + ε := by
  obtain ⟨m, t, T, hB, hB'⟩ := h.taut hX hn hε
  exact (H.rise hB).cuts T (fun _ _ _ h => h) K

/-- **The taut string is a greedy tree**, where it turns down. The lowest points of minus the
empirical distribution function are the highest points above the chord. -/
theorem string_tree_down (h : IsString X ε B v) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
    (hε : 0 ≤ ε) (H : Down X ε B v a c) :
    (∃ cs, Tree (FirstLowest fun x => -upCdf X x) (Done fun x => -upCdf X x) a cs c) ∧
    ∀ cs, Tree (FirstLowest fun x => -upCdf X x) (Done fun x => -upCdf X x) a cs c →
      ∀ x, x ∈ cs ↔ x ∈ Ioo a c ∧ ∃ e ∈ B, e.2 = x := by
  obtain ⟨m, t, T, hB, hB'⟩ := h.taut hX hn hε
  refine ⟨down_exists X H.lt, fun cs K x => ⟨fun hx => ?_, fun ⟨hx, he⟩ => ?_⟩⟩
  · have hx' := K.mem x hx
    exact ⟨hx', (vertex_iff T H.le_one hB hB' hx').mpr ((H.rise hB).first T.neg K x hx)⟩
  · obtain ⟨i, hi, rfl⟩ := (vertex_iff T H.le_one hB hB' hx).mp he
    exact (H.rise hB).vertex T.neg (fun _ _ _ h => h.1) K hi hx

/-- **No tube, direction known.** The tree on [0,1] stops, and joining the empirical distribution
function by lines over its bins gives the greatest convex minorant. -/
theorem grenander_tree (X : Fin n → ℝ) :
    (∃ cs, Tree (FirstLowest (loCdf X)) (Done (loCdf X)) 0 cs 1) ∧
    ∀ cs, Tree (Lowest (loCdf X)) (Done (loCdf X)) 0 cs 1 → ∃ C, Minorant (loCdf X) 0 1 C ∧
      ∀ p q, Bin 0 cs 1 p q → ∀ y ∈ Icc p q, C y = chord (loCdf X) p q y :=
  ⟨up_exists X one_pos, fun _ K => tree_minorant (fun _ _ _ h => h) K⟩

end OracleCount.StringTree
