module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# The algebra of the decision

A chain rises by `a` over the length `ΔL`, by `z` over the zone of length `ΔZ`, and by `b` over
`ΔR`. The excess of its cost over that of one bin is about `δ² (1/ΔL + 1/ΔR)`, where `δ` is the
deviation at the zone from the chord (`excess`). With a knot in the zone the excess is at most the
gain `Rl` of the zone (`touch_alg`). Without one it is at least the gain (`none_alg`).
-/

noncomputable section
@[expose] public section
namespace TwoNormal.Decide

variable {a b z K₀ K₁ Kp Kq κ D ΔL ΔR ΔZ Rl T O O' V₀ V₁ Wb Zb Λ Z₁ : ℝ}

/-- **The excess of two bins over one.** The slope `κ` does not matter. -/
theorem excess (hL : 0 < ΔL) (hR : 0 < ΔR) (ha : a = K₀ - Kp + κ * ΔL)
    (hb : b = Kq - K₁ + κ * ΔR) (h0 : |K₀ - D| ≤ O) (h1 : |K₁ - D| ≤ O) (hp : |Kp| ≤ O')
    (hq : |Kq| ≤ O') : ∃ δ : ℝ, |δ - D| ≤ O + O' ∧
      a ^ 2 / ΔL + b ^ 2 / ΔR = (a + b) ^ 2 / (ΔL + ΔR) + δ ^ 2 * (1 / ΔL + 1 / ΔR) := by
  have hV : 0 < ΔL + ΔR := by linarith
  refine ⟨((K₀ - Kp) * ΔR + (K₁ - Kq) * ΔL) / (ΔL + ΔR), ?_, ?_⟩
  · have e : ((K₀ - Kp) * ΔR + (K₁ - Kq) * ΔL) / (ΔL + ΔR) - D =
        ((K₀ - D - Kp) * ΔR + (K₁ - D - Kq) * ΔL) / (ΔL + ΔR) := by field_simp; ring
    have k0 : |K₀ - D - Kp| ≤ O + O' := (abs_sub _ _).trans (add_le_add h0 hp)
    have k1 : |K₁ - D - Kq| ≤ O + O' := (abs_sub _ _).trans (add_le_add h1 hq)
    rw [e, abs_div, abs_of_pos hV, div_le_iff₀ hV]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hL, abs_of_pos hR]
    nlinarith [mul_le_mul_of_nonneg_right k0 hR.le, mul_le_mul_of_nonneg_right k1 hL.le]
  · subst ha hb
    field_simp
    ring

/-- **A knot in the zone.** Then the deviation `D` is not large. -/
theorem touch_alg (hL : 0 < ΔL) (hR : 0 < ΔR) (hZ : 0 ≤ ΔZ) (hV₀ : 0 < V₀) (hV0 : V₀ ≤ ΔL + ΔR)
    (hV1 : ΔL + ΔR ≤ V₁) (ha : a = K₀ - Kp + κ * ΔL) (hb : b = Kq - K₁ + κ * ΔR)
    (h0 : |K₀ - D| ≤ O) (h1 : |K₁ - D| ≤ O) (hp : |Kp| ≤ O') (hq : |Kq| ≤ O')
    (hz : |z| ≤ Zb) (hab : |a + b| ≤ Wb)
    (h : a ^ 2 / ΔL + b ^ 2 / ΔR - Rl - T ≤ (a + z + b) ^ 2 / (ΔL + ΔZ + ΔR)) :
    4 * D ^ 2 / V₁ ≤ Rl + T + 8 * |D| * (O + O') / V₀ + (2 * Wb * Zb + Zb ^ 2) / V₀ := by
  obtain ⟨δ, hδ, e⟩ := excess hL hR ha hb h0 h1 hp hq
  have hW0 := (abs_nonneg _).trans hab
  have hZ0 := (abs_nonneg _).trans hz
  have hO := (abs_nonneg _).trans hδ
  set V := ΔL + ΔR with hVdef
  have hV : 0 < V := hV₀.trans_le hV0
  -- the mean of the two lengths
  have g1 : 4 / V ≤ 1 / ΔL + 1 / ΔR := by
    rw [div_add_div _ _ hL.ne' hR.ne', div_le_div_iff₀ hV (by positivity), hVdef]
    nlinarith [sq_nonneg (ΔL - ΔR)]
  have g2 : D ^ 2 - 2 * |D| * (O + O') ≤ δ ^ 2 := by
    have k1 : |D * (δ - D)| ≤ |D| * (O + O') := by rw [abs_mul]; gcongr
    nlinarith [sq_nonneg (δ - D), neg_abs_le (D * (δ - D))]
  have g3 : (4 * D ^ 2 - 8 * |D| * (O + O')) / V ≤ δ ^ 2 * (1 / ΔL + 1 / ΔR) := by
    calc _ ≤ 4 * δ ^ 2 / V := by gcongr; linarith
      _ = δ ^ 2 * (4 / V) := by ring
      _ ≤ _ := by gcongr
  have g4 : (a + z + b) ^ 2 / (ΔL + ΔZ + ΔR) ≤ ((a + b) ^ 2 + (2 * Wb * Zb + Zb ^ 2)) / V := by
    have k1 : |(a + b) * z| ≤ Wb * Zb := by rw [abs_mul]; gcongr
    have k2 : z ^ 2 ≤ Zb ^ 2 := by rw [← sq_abs z]; gcongr
    have k3 : 0 ≤ (a + b) ^ 2 + (2 * Wb * Zb + Zb ^ 2) := by positivity
    refine div_le_div₀ k3 ?_ hV (by linarith)
    nlinarith [le_abs_self ((a + b) * z)]
  have g5 : 4 * D ^ 2 / V₁ ≤ 4 * D ^ 2 / V := by gcongr
  have g6 : 8 * |D| * (O + O') / V ≤ 8 * |D| * (O + O') / V₀ := by gcongr
  have g7 : (2 * Wb * Zb + Zb ^ 2) / V ≤ (2 * Wb * Zb + Zb ^ 2) / V₀ := by gcongr
  rw [sub_div] at g3
  rw [add_div] at g4
  linarith

/-- **No knot in the zone.** Then the gain is not large. -/
theorem none_alg (hΛ : 0 < Λ) (hL : Λ ≤ ΔL) (hR : Λ ≤ ΔR) (hZ : 0 ≤ ΔZ) (hZ1 : ΔZ ≤ Z₁)
    (hV₀ : 0 < V₀) (hV0 : V₀ ≤ ΔL + ΔR) (ha : a = K₀ - Kp + κ * ΔL)
    (hb : b = Kq - K₁ + κ * ΔR) (h0 : |K₀ - D| ≤ O) (h1 : |K₁ - D| ≤ O) (hp : |Kp| ≤ O')
    (hq : |Kq| ≤ O') (hz : |z| ≤ Zb) (hab : |a + b| ≤ Wb)
    (h : (a + z + b) ^ 2 / (ΔL + ΔZ + ΔR) - T ≤ a ^ 2 / ΔL + b ^ 2 / ΔR - Rl) :
    Rl ≤ 2 * (|D| + O + O') ^ 2 / Λ + Wb ^ 2 * Z₁ / V₀ ^ 2 + 2 * Wb * Zb / V₀ + T := by
  have hL0 := hΛ.trans_le hL
  have hR0 := hΛ.trans_le hR
  obtain ⟨δ, hδ, e⟩ := excess hL0 hR0 ha hb h0 h1 hp hq
  have hW0 := (abs_nonneg _).trans hab
  have hZ0 := (abs_nonneg _).trans hz
  set V := ΔL + ΔR
  have hV : 0 < V := hV₀.trans_le hV0
  have g1 : 1 / ΔL + 1 / ΔR ≤ 2 / Λ := by
    have k1 := one_div_le_one_div_of_le hΛ hL
    have k2 := one_div_le_one_div_of_le hΛ hR
    have k3 : 2 / Λ = 1 / Λ + 1 / Λ := by ring
    linarith
  have g2 : δ ^ 2 ≤ (|D| + O + O') ^ 2 := by
    rw [← sq_abs δ]
    have := abs_sub_abs_le_abs_sub δ D
    gcongr
    linarith
  have g3 : δ ^ 2 * (1 / ΔL + 1 / ΔR) ≤ 2 * (|D| + O + O') ^ 2 / Λ := by
    calc _ ≤ (|D| + O + O') ^ 2 * (2 / Λ) := by gcongr
      _ = _ := by ring
  have g4 : (a + b) ^ 2 / V ≤ (a + z + b) ^ 2 / (ΔL + ΔZ + ΔR) + Wb ^ 2 * Z₁ / V₀ ^ 2 +
      2 * Wb * Zb / V₀ := by
    have hV' : 0 < V + ΔZ := by linarith
    have k1 : |(a + b) * z| ≤ Wb * Zb := by rw [abs_mul]; gcongr
    have k2 : (a + b) ^ 2 ≤ Wb ^ 2 := by rw [← sq_abs]; gcongr
    have k3 : (a + b) ^ 2 / V = (a + b) ^ 2 / (V + ΔZ) + (a + b) ^ 2 * ΔZ / (V * (V + ΔZ)) := by
      field_simp
    have k4 : (a + b) ^ 2 * ΔZ / (V * (V + ΔZ)) ≤ Wb ^ 2 * Z₁ / V₀ ^ 2 := by
      have : V₀ ^ 2 ≤ V * (V + ΔZ) := by nlinarith
      have : 0 ≤ Z₁ := hZ.trans hZ1
      gcongr
    have k5 : (a + b) ^ 2 / (V + ΔZ) ≤ ((a + z + b) ^ 2 + 2 * Wb * Zb) / (V + ΔZ) := by
      gcongr
      nlinarith [neg_abs_le ((a + b) * z), sq_nonneg z]
    have k6 : 2 * Wb * Zb / (V + ΔZ) ≤ 2 * Wb * Zb / V₀ := by gcongr; linarith
    rw [add_div] at k5
    rw [show ΔL + ΔZ + ΔR = V + ΔZ by simp only [V]; ring]
    linarith
  linarith

end TwoNormal.Decide
