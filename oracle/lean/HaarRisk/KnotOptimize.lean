module

public import Mathlib.Tactic

/-! # Normalising the cubic lower bound

See `oracle/notes/knot-stein.md`, "How much width cost must remain",
equations (3), (4) and (6). The choice b = min(w, 1) / 32 works for
any positive normalised cost gap w. At zero the oracle bound suffices.
-/

@[expose] public section
namespace OracleCount.Knot

theorem rate_le_one {d : ℝ} (hd : 0 < d) (hd3 : d^3 = 6) : 3/(2*d) ≤ 1 := by
  apply (div_le_iff₀ (by positivity)).mpr
  by_contra! h
  have hc := pow_le_pow_left₀ hd.le (show d ≤ 3/2 by linarith) 3
  linarith

theorem optimize {loss cost count target L : ℝ}
    (hL : 0 < L) (ht : target ≤ L) (hc : target ≤ cost) (hn : count ≤ cost)
    (ho : target ≤ loss)
    (h : ∀ b : ℝ, 0 < b → b ≤ 1/16 →
      b^2 * (cost - target) - 8*b^3*count ≤ loss - target) :
    let w := (cost - target) / L
    w * min w 1 ^ 2 / 4096 ≤ loss / L - target / L := by
  intro w
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hc) hL.le
  rw [← sub_div, le_div_iff₀ hL]
  rcases hw.eq_or_lt with hw0 | hw0
  · rw [← hw0, zero_mul, zero_div, zero_mul]
    exact sub_nonneg.mpr ho
  let u := min w 1
  have hu : 0 < u := lt_min hw0 zero_lt_one
  have hu1 : u ≤ 1 := min_le_right ..
  have hwL : w * L = cost - target := div_mul_cancel₀ _ hL.ne'
  have hcount : u * count ≤ 2 * (cost - target) := by
    calc
      _ ≤ u * cost := mul_le_mul_of_nonneg_left hn hu.le
      _ = u * (cost - target) + u * target := by ring
      _ ≤ 1 * (cost - target) + w * L := by
        apply add_le_add (mul_le_mul_of_nonneg_right hu1 (sub_nonneg.mpr hc))
        exact (mul_le_mul_of_nonneg_left ht hu.le).trans
          (mul_le_mul_of_nonneg_right (min_le_left ..) hL.le)
      _ = _ := by rw [hwL]; ring
  have hb := h (u/32) (by positivity) (by linarith)
  calc
    _ = (cost - target) * u^2 / 4096 := by rw [← hwL]; unfold u; ring
    _ ≤ _ := by
      linarith only [hb, mul_le_mul_of_nonneg_left hcount (sq_nonneg u),
        mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg u)]

end OracleCount.Knot
