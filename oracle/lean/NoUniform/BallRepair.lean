module

public import NoUniform.Repair
import Mathlib.Tactic

/-! # One more knot

One more knot costs little, if it is not close to an old one. With two such knots `repair_on` can be
used inside an interval. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open SharpCount

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {P : Bins}

/-- **One more knot** in a given interval. S bounds the squares of all count errors. -/
theorem add_knot (X : Fin n → ℝ) (hP : FreePartition P) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) : ∃ z ∈ Icc u v, ∃ Q, FreePartition Q ∧ OracleCount.IsKnot Q z ∧
      (∀ z', OracleCount.IsKnot P z' → OracleCount.IsKnot Q z') ∧ ∀ f, Continuous f → ∀ S,
        (∀ p q, 0 ≤ p → p ≤ q → q ≤ 1 → massErr f X p q ^ 2 ≤ S) →
          lossOf f X Q ≤ lossOf f X P + 4*S/(v-u) := by
  have hw : 0 < v - u := sub_pos.mpr huv
  have keep (f : ℝ → ℝ) (S : ℝ) (h : ∀ p q, 0 ≤ p → p ≤ q → q ≤ 1 → massErr f X p q ^ 2 ≤ S) :
      lossOf f X P ≤ lossOf f X P + 4*S/(v-u) := by
    have := (sq_nonneg _).trans (h 0 1 le_rfl zero_le_one le_rfl)
    have : 0 ≤ 4*S/(v-u) := by positivity
    linarith
  obtain ⟨d, hd, hdx⟩ := hP.covers ((u+v)/2) ⟨by linarith, by linarith⟩
  obtain ⟨k1, k2, k3⟩ := bin_knots hP hd
  obtain ⟨d0, d1, d2⟩ := hP.proper _ hd
  rcases le_or_gt u d.1 with h | h
  · exact ⟨d.1, ⟨h, by linarith [hdx.1]⟩, P, hP, k1, fun _ h => h, fun f _ S => keep f S⟩
  rcases le_or_gt d.2 v with h' | h'
  · exact ⟨d.2, ⟨by linarith [hdx.2], h'⟩, P, hP, k2, fun _ h => h, fun f _ S => keep f S⟩
  set m := (u+v)/2 with hm
  have a1 : d.1 < m := by linarith
  have a2 : m < d.2 := by linarith
  obtain ⟨sp, -⟩ := split_patch (f := fun _ => 0) (X := X) a1 a2
  obtain ⟨r1, r2⟩ := swap_free (n := n) hP d0 d1.le d2 k1 k2 sp
  have hbins {e : ℝ × ℝ} (he : e ∈ swap P d.1 d.2 ({(d.1,m)} ∪ {(m,d.2)})) :
      e ∈ P ∨ e = (d.1,m) ∨ e = (m,d.2) := by
    simp only [swap, insideBins, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at he
    tauto
  refine ⟨m, ⟨by linarith, by linarith⟩, _, r1, fun e he hlt => ?_, fun z hz e he hlt => ?_,
    fun f hf S hS => ?_⟩
  · rcases hbins he with h1 | rfl | rfl
    · rcases hP.sep e h1 d hd with rfl | h2 | h2
      · exfalso
        simp only [swap, insideBins, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          Prod.ext_iff] at he
        rcases he with ((h | h | h) | h) <;>
          first | linarith [h.2.1, h.2.2] | linarith [h.2]
      · linarith
      · linarith
    · exact le_rfl
    · exact (lt_irrefl _ hlt).elim
  · rcases hbins he with h1 | rfl | rfl
    · exact hz e h1 hlt
    · exact a2.le.trans (hz d hd hlt)
    · exact hz d hd (a1.trans hlt)
  · rw [r2 f X, k3, (split_patch (f := f) (X := X) a1 a2).2]
    have e1 := one_bin hf X a1 (sampleHeight X d.1 d.2)
    have e2 := one_bin hf X a2 (sampleHeight X d.1 d.2)
    have hi (p q : ℝ) : IntervalIntegrable (fun t => (f t - sampleHeight X d.1 d.2)^2) volume p q :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have e3 := intervalIntegral.integral_add_adjacent_intervals (hi d.1 m) (hi m d.2)
    have e4 : lossOf f X {d} = ∫ t in d.1..d.2, (f t - sampleHeight X d.1 d.2)^2 := by
      simp [lossOf, binLossOf]
    have hS0 := (sq_nonneg _).trans (hS 0 1 le_rfl zero_le_one le_rfl)
    have q1 (p q : ℝ) (h0 : 0 ≤ p) (h1 : (v-u)/2 ≤ q - p) (h2 : q ≤ 1) :
        massErr f X p q ^ 2/(q-p) ≤ 2*S/(v-u) := by
      rw [div_le_div_iff₀ (by linarith) hw]
      have := mul_le_mul_of_nonneg_right (hS p q h0 (by linarith) h2) hw.le
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*S by linarith)
      linarith
    have q2 := q1 d.1 m d0 (by linarith) (by linarith)
    have q3 := q1 m d.2 (by linarith) (by linarith) d2
    have e5 : 4*S/(v-u) = 2*S/(v-u) + 2*S/(v-u) := by ring
    linarith

end OracleCount.NoUniform
