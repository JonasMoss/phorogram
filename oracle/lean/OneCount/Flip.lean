module

public import OneCount.Left
public import TameBins.GapEdgeMain

/-!
# Reflection

The reflection `x ↦ -x` of a plain density is plain (`plain_flip`). An event for the reflected
samples has the same probability (`likely_flip`). The number of bins on the right of a knot is the
number of bins on the left of the reflected knot (`rightCount_flip`).
-/

open MeasureTheory Set Filter TameBins
open scoped Topology
noncomputable section
@[expose] public section
namespace OneCount
open FreeCuts (Knot)
open Gap (IsBest IsCore knots cells)
open OracleCount.LineCount (LWHP)
open TameBins.Edge.Move

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {z : Knot} {u v : List Knot} {a b : ℝ}

/-! ## The density -/

theorem curved_flip (h : Curved f (0 - b) (0 - a)) : Curved (fun t => f (0 - t)) a b := by
  have := Agree.curved_view (z := 0) (σ := -1) (a := a) (b := b) h (by simp) fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have e : (fun t => f (0 - t)) = Exhaust.view f 0 (-1) := by
    funext t; simp only [Exhaust.view]; congr 1; ring
  rwa [e]

theorem shape_flip (h : Shape f) : Shape fun t => f (0 - t) := by
  refine ⟨density_flip h.density 0, ?_, fun l t hl => ?_⟩
  · obtain ⟨Z, hZ⟩ := h.pieces
    classical
    refine ⟨Z.image fun z => 0 - z, fun a b hab hz => ?_⟩
    have mem {x : ℝ} (hx : x ∈ Ioo a b) : 0 - x ∈ Ioo (0 - b) (0 - a) :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rcases hZ (0 - b) (0 - a) (by linarith) (fun z h1 h2 => hz _ (Finset.mem_image_of_mem _ h1)
      ⟨by linarith [h2.2], by linarith [h2.1]⟩) with h | ⟨c, hc, h⟩ | h
    · exact .inl fun x hx => h _ (mem hx)
    · exact .inr (.inl ⟨c, hc, fun x hx => h _ (mem hx)⟩)
    · exact .inr (.inr (curved_flip h))
  · -- the ends
    obtain ⟨l', t', hl', hlim, ht⟩ : ∃ l' t', IsEnd l' t' ∧ Tendsto (fun x : ℝ => 0 - x) l l' ∧
        ∀ x, t x = t' (0 - x) := by
      have neg : (fun x : ℝ => 0 - x) = Neg.neg := by funext x; simp
      rcases hl with ⟨hl, rfl⟩ | ⟨z, hl, rfl⟩
      · rcases hl with rfl | rfl
        · exact ⟨atBot, _, .inl ⟨.inr rfl, rfl⟩, neg ▸ tendsto_neg_atTop_atBot, fun x => by simp⟩
        · exact ⟨atTop, _, .inl ⟨.inl rfl, rfl⟩, neg ▸ tendsto_neg_atBot_atTop, fun x => by simp⟩
      · have et (x : ℝ) : |x - z| = |0 - x - -z| := by rw [← abs_neg]; congr 1; ring
        rcases hl with rfl | rfl
        · exact ⟨𝓝[<] (-z), _, .inr ⟨-z, .inr rfl, rfl⟩, by rw [neg]; exact tendsto_neg_nhdsGT, et⟩
        · exact ⟨𝓝[>] (-z), _, .inr ⟨-z, .inl rfl, rfl⟩, by rw [neg]; exact tendsto_neg_nhdsLT, et⟩
    obtain ⟨L, hL⟩ := h.order_lim l' t' hl'
    refine ⟨L, (hL.comp hlim).congr fun x => ?_⟩
    have hd : deriv (fun t => f (0 - t)) x = -deriv f (0 - x) := by
      simpa using deriv_comp_const_sub (f := f) 0 x
    simp only [Function.comp, order, hd, abs_neg, ht]

theorem interior_flip (D : Set ℝ) : interior (fD 0 D) = fD 0 (interior D) :=
  ((Homeomorph.subLeft (0 : ℝ)).preimage_interior D).symm

theorem plain_flip (h : Plain f D) : Plain (fun t => f (0 - t)) (fD 0 D) where
  shape := shape_flip h.shape
  domain := domain_flip h.domain 0
  cont := h.cont.comp (by fun_prop) fun _ hx => hx
  pos x hx := h.pos _ (by rw [interior_flip] at hx; exact hx)
  noFlat J hJ := by
    obtain ⟨h1, ⟨x, hx⟩, h3, c, hc, h4⟩ := hJ
    refine h.noFlat (fD 0 J) ⟨h1.preimage (by fun_prop), ⟨0 - x, by simpa [fD] using hx⟩, ?_, c, hc,
      ?_⟩
    · exact ⟨fun x hx y hy z hz => h3.out hy hx ⟨by linarith [hz.2], by linarith [hz.1]⟩⟩
    · refine (h4.image fun x => 0 - x).subset fun x hx => ⟨0 - x, ⟨hx.1, ?_⟩, by simp⟩
      simpa using hx.2

/-! ## The samples -/

theorem likely_flip (hf : Density f) {P : ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (h : LWHP (fun t => f (0 - t)) P) : LWHP f fun n X => P n fun i => 0 - X i := by
  refine h.congr fun n => ?_
  exact ((samples_flip hf n 0).measure_preimage_equiv (f := MeasurableEquiv.piCongrRight fun _ =>
    MeasurableEquiv.subLeft (0 : ℝ)) {X | ¬ P n X}).symm

/-! ## The counts -/

/-- The number of occupied bins on the right of `z`, the infinite bin included. -/
def rightCount (n : ℕ) (z : Knot) (v : List Knot) : ℝ := pairs occ (z :: (v ++ [(0, n)]))

theorem cells_count (n : ℕ) (u v : List Knot) (z : Knot) :
    ((cells n (u ++ z :: v)).length : ℝ) = leftCount u z + rightCount n z v := by
  rw [cells_pairs n (by simp), leftCount, rightCount]
  have := pairs_append occ z (v ++ [(0, n)]) ((0, 0) :: u)
  simpa using this

theorem rightCount_flip (h : ∀ y ∈ z :: v, y.2 ≤ n) :
    leftCount (flip 0 n v) (fk 0 n z) = rightCount n z v := by
  have e : ((0, 0) : Knot) :: (flip 0 n v ++ [fk 0 n z]) =
      ((z :: (v ++ [((0, n) : Knot)])).map (fk 0 n)).reverse := by
    simp [Edge.Move.flip, fk]
  rw [leftCount, rightCount, e, pairs_flip]
  refine pairs_congr _ fun p hp q hq => ?_
  have le {y : Knot} (hy : y ∈ z :: (v ++ [((0, n) : Knot)])) : y.2 ≤ n := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | hy | rfl
    exacts [h _ (by simp), h _ (by simp [hy]), le_rfl]
  have h1 := le hp
  have h2 := le hq
  have : (n - q.2 < n - p.2) ↔ p.2 < q.2 := by omega
  simp only [occ, fk, this]

theorem best_flip' (h : IsBest f D X (u ++ z :: v)) : IsBest (fun t => f (0 - t)) (fD 0 D)
    (fun i => 0 - X i) (flip 0 n v ++ fk 0 n z :: flip 0 n u) := by
  have := best_flip (a := 0) h
  simpa [Edge.Move.flip] using this

end OneCount
