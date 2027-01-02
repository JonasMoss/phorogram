module

public import RegularSecond.Spline.Error

/-! # Fourth moment rate for a short list of close counts -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Spline

variable {f v : ℝ → ℝ} {C F : ℝ} {m n J : ℕ}


/-- The degenerate pair term and the two centered sample means. -/
def cost (n b R V s t : ℝ) :=
  16 * n ^ 2 * (4 * n ^ 2 * (16 * R) ^ 2 + 3 * n * (64 * b ^ 2 * (16 * R))) /
      (n ^ 2) ^ 4 / t ^ 4 +
    2 * ((4 * V ^ 2 / n ^ 2 + 12 * s ^ 2 * V / n ^ 3) / t ^ 4)

theorem cost_ord {Kb KR KV Ks : ℝ} : ∃ K : ℝ, ∀ {n b R V s : ℝ}, 1 ≤ n →
    Ord n b Kb (1 / 6) → Ord n R KR (1 / 12) → Ord n V KV (-(5 / 6)) →
    Ord n s Ks (1 / 6) → Ord n (cost n b R V s (n ^ (-(5/6):ℝ))) K (-(1 / 6)) := by
  refine ⟨?_, fun {n b R V s} hn hb hR hV hs => ?_⟩
  rotate_left
  · have h0 : 0 < n := by linarith
    have e : cost n b R V s (n ^ (-(5/6):ℝ)) =
        (16384 * R ^ 2 * n⁻¹ ^ 4 + 49152 * (b ^ 2 * R) * n⁻¹ ^ 5) * (n ^ (5/6:ℝ)) ^ 4 +
        (8 * V ^ 2 * n⁻¹ ^ 2 + 24 * (s ^ 2 * V) * n⁻¹ ^ 3) * (n ^ (5/6:ℝ)) ^ 4 := by
      rw [cost, Real.rpow_neg h0.le]; field_simp; ring
    have hi : Ord n n⁻¹ 1 (-1) := by simpa using Ord.inv h0 one_pos (x := n) (a := 1) (by simp)
    have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
    rw [e]
    have t4 := (Ord.self h0 (5/6)).pow h0 4
    have a1 := (((k 16384 (by norm_num)).mul h0 (hR.pow h0 2)).mul h0 (hi.pow h0 4)).mul h0 t4
    have a2 := (((k 49152 (by norm_num)).mul h0 ((hb.pow h0 2).mul h0 hR)).mul h0 (hi.pow h0 5)).mul h0 t4
    have a3 := (((k 8 (by norm_num)).mul h0 (hV.pow h0 2)).mul h0 (hi.pow h0 2)).mul h0 t4
    have a4 := (((k 24 (by norm_num)).mul h0 ((hs.pow h0 2).mul h0 hV)).mul h0 (hi.pow h0 3)).mul h0 t4
    simp only [add_mul]
    exact (a1.add hn a2 (c := -(1 / 6)) (by norm_num) (by norm_num)).add hn
      (a3.add hn a4 (c := -(1 / 6)) (by norm_num) (by norm_num)) le_rfl le_rfl

end OracleCount.RegularSecond.Counter
