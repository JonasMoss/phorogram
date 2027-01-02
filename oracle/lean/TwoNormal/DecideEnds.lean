module

public import TwoNormal.DecideChain
public import TameBins.FlatEnds
import Mathlib.Tactic

/-!
# A bin over the end of a flat interval

If a bin of a best core reaches over a place `x`, then `cut` at `x` bounds the jump of the means.
So the difference of `flow` between the left knot and `x` is at most the count error there, plus
the ratio of the two lengths times the errors on the other side (`end_left`, `end_right`).
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open FreeCuts (Knot below upto loss binLoss height)
open FreeCuts.Notch (Rel)
open TameBins.Gap (IsCore IsBest knots)
open TameBins.FlatPiece (core_iff cut sl ph sl_ph dv at')

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {c x : ℝ} {p q z : Knot}
  {u v : List Knot}

theorem ph_flow (hf : Integrable f) (h : p.1 < q.1) :
    ph f n p q = (flow f n c q.1 - flow f n c p.1) / (q.1 - p.1) + n * c := by
  have e : ∫ x in p.1..q.1, f x = (∫ x in (0 : ℝ)..q.1, f x) - ∫ x in (0 : ℝ)..p.1, f x :=
    (intervalIntegral.integral_interval_sub_left hf.intervalIntegrable
      hf.intervalIntegrable).symm
  have d0 : q.1 - p.1 ≠ 0 := (sub_pos.2 h).ne'
  unfold ph FreeCuts.mean flow
  rw [e]; field_simp; ring

theorem sl_sub (h : p.1 < q.1) : sl p q - ph f n p q = dv f n p q / (q.1 - p.1) := by
  rw [← sl_ph h]; field_simp [(sub_pos.2 h).ne']

/-- The algebra of both ends. -/
theorem ends_alg {g G e₁ e₂ d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (h : |(g / d₁ + n * c) - (G / d₂ + n * c)| ≤ |e₁ / d₁ - e₂ / d₂|) :
    |g| ≤ |e₁| + d₁ / d₂ * (|e₂| + |G|) := by
  have k1 : |g / d₁| ≤ |e₁ / d₁| + |e₂ / d₂| + |G / d₂| := by
    have a1 := abs_sub_abs_le_abs_sub (g / d₁) (G / d₂)
    have a2 := abs_sub (e₁ / d₁) (e₂ / d₂)
    rw [show g / d₁ + n * c - (G / d₂ + n * c) = g / d₁ - G / d₂ by ring] at h
    linarith
  rw [abs_div, abs_div, abs_div, abs_div, abs_of_pos h₁, abs_of_pos h₂, div_le_iff₀ h₁] at k1
  have e : (|e₁| / d₁ + |e₂| / d₂ + |G| / d₂) * d₁ = |e₁| + d₁ / d₂ * (|e₂| + |G|) := by
    field_simp; ring
  linarith

/-- **A bin over a place `x`, seen from the left knot.** -/
theorem end_left (hf : Integrable f) (hn : 0 < n) (h : IsBest f D X (u ++ p :: z :: v))
    (hx : x ∈ D) (h1 : p.1 < x) (h2 : x < z.1) :
    |flow f n c x - flow f n c p.1| ≤ |dv f n p (at' X x)| +
      (x - p.1) / (z.1 - x) * (|dv f n (at' X x) z| + |flow f n c z.1 - flow f n c x|) := by
  have g1 := (core_iff.1 h.1).2.1
  have hs : (u ++ [p]) ++ z :: v = u ++ p :: z :: v := by simp
  have hb := h
  rw [← hs] at hb
  have hu : ∀ a ∈ u ++ [p], a.1 < (at' X x).1 := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact ((List.pairwise_append.1 g1).2.2 a ha p (by simp)).1.trans h1
    · rw [List.mem_singleton.1 ha]; exact h1
  have hv : ∀ b ∈ z :: v, (at' X x).1 < b.1 := by
    intro b hb'
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact h2
    · have := (List.pairwise_append.1 g1).2.1
      exact h2.trans ((List.pairwise_cons.1 (List.pairwise_cons.1 this).2).1 b hb').1
  have k := cut hf hn hb (TameBins.FlatPiece.at_mem hx) hu hv (by simp) (by simp)
  simp only [TameBins.FlatPiece.lph_concat, TameBins.FlatPiece.lsl_concat,
    TameBins.FlatPiece.rsl_cons, TameBins.FlatPiece.rph_cons] at k
  have a1 : p.1 < (at' X x).1 := h1
  have a2 : (at' X x).1 < z.1 := h2
  rw [sl_sub a1, sl_sub a2, ph_flow (c := c) hf a1, ph_flow (c := c) hf a2] at k
  exact ends_alg (sub_pos.2 h1) (sub_pos.2 h2) k

/-- **A bin over a place `x`, seen from the right knot.** -/
theorem end_right (hf : Integrable f) (hn : 0 < n) (h : IsBest f D X (u ++ z :: q :: v))
    (hx : x ∈ D) (h1 : z.1 < x) (h2 : x < q.1) :
    |flow f n c q.1 - flow f n c x| ≤ |dv f n (at' X x) q| +
      (q.1 - x) / (x - z.1) * (|dv f n z (at' X x)| + |flow f n c x - flow f n c z.1|) := by
  have g1 := (core_iff.1 h.1).2.1
  have hs : (u ++ [z]) ++ q :: v = u ++ z :: q :: v := by simp
  have hb := h
  rw [← hs] at hb
  have hu : ∀ a ∈ u ++ [z], a.1 < (at' X x).1 := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact ((List.pairwise_append.1 g1).2.2 a ha z (by simp)).1.trans h1
    · rw [List.mem_singleton.1 ha]; exact h1
  have hv : ∀ b ∈ q :: v, (at' X x).1 < b.1 := by
    intro b hb'
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact h2
    · have := (List.pairwise_append.1 g1).2.1
      exact h2.trans ((List.pairwise_cons.1 (List.pairwise_cons.1 this).2).1 b hb').1
  have k := cut hf hn hb (TameBins.FlatPiece.at_mem hx) hu hv (by simp) (by simp)
  simp only [TameBins.FlatPiece.lph_concat, TameBins.FlatPiece.lsl_concat,
    TameBins.FlatPiece.rsl_cons, TameBins.FlatPiece.rph_cons] at k
  have a1 : z.1 < (at' X x).1 := h1
  have a2 : (at' X x).1 < q.1 := h2
  rw [sl_sub a1, sl_sub a2, ph_flow (c := c) hf a1, ph_flow (c := c) hf a2] at k
  rw [abs_sub_comm] at k
  have := ends_alg (n := n) (c := c) (sub_pos.2 h2) (sub_pos.2 h1) (by
    rw [abs_sub_comm (dv f n (at' X x) q / _)]; exact k)
  exact this

end TwoNormal.Decide
