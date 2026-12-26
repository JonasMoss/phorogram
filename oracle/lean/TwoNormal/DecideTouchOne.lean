module

public import TwoNormal.DecideBounds
import Mathlib.Tactic

/-!
# A knot in the zone pays

`touch_one`: if a best core has a knot in the zone, then four times the square of the tilt is at
most the relief, up to `phiT`. The chain bound `touch_chain` and the algebra `touch_alg` give
`4 D² / (ℓ + 2δ) ≤ n c rel + n Φ₁` for the deviation `D` at the left end of the zone, and `m` is
close to `n p`.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open FreeCuts (Knot below upto)
open FreeCuts.Notch (Rel)
open TameBins.Gap (IsCore IsBest knots)
open TameBins.FlatPiece (dv at' at_mem num' smp Err Padded)

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {s : List Knot}
  {c α β p zL zR half F₀ Bm rel ti R ε₁ g ε₀ δ ℓ : ℝ} {m : ℕ}

/-- The error of the chain bound, over `n`. -/
def phi₁ (R ε₁ g ε₀ ℓ : ℝ) : ℝ :=
  R * ε₀ * (96 / g + 16) + 48 * R * (8 * ε₀ + ε₁ + R * g / ℓ) / ℓ +
    (36 * R * ε₀ + 18 * ε₀ ^ 2) / ℓ

theorem phi₁_nonneg (hR : 0 ≤ R) (h1 : 0 ≤ ε₁) (hg : 0 ≤ g) (h0 : 0 ≤ ε₀) (hℓ : 0 ≤ ℓ) :
    0 ≤ phi₁ R ε₁ g ε₀ ℓ := by
  unfold phi₁; positivity

/-- The error of the decision with a knot in the zone. -/
def phiT (R ε₁ g ε₀ δ ℓ p : ℝ) : ℝ := 2 * phi₁ R ε₁ g ε₀ ℓ + 216 * R ^ 2 * δ / p ^ 2 + 36 * ε₀ / p

namespace Ctx

variable (C : Ctx f n X s c α β p zL zR half F₀ Bm rel ti m R ε₁ g ε₀ δ)
include C

/-- **A knot in the zone pays.** -/
theorem touch_one (hT : ∃ z ∈ s, z.1 ∈ Icc zL zR) :
    4 * ti ^ 2 ≤ rel + phiT R ε₁ g ε₀ δ (β - α) p := by
  set u := √(n : ℝ)
  have hu := C.u_pos
  have hun : u ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have ℓ0 := C.ℓ_pos
  have hα01 : α ∈ Icc (0 : ℝ) 1 := ⟨C.α0, C.lt.le.trans C.β1⟩
  have hβ01 : β ∈ Icc (0 : ℝ) 1 := ⟨C.α0.trans C.lt.le, C.β1⟩
  have hBm := C.Bm_le'
  have e0 := C.ε₀0; have e01 := C.ε₀1; have e1 := C.ε₁0; have hR1 := C.R1
  have hg := C.g0; have hδ := C.δ0; have hc := C.c_lo
  have hzLR := C.zLR; have hzL := C.zL_ge; have hzR := C.zR_le
  have hh0 := C.half_pos; have hh8 := C.half_le; have hg8 := C.g8
  obtain ⟨u', P, m', Q, v, hF⟩ := frame C.hf C.hn C.hs hα01 hβ01 C.g0 C.δ0
    (by linarith [C.δg]) (by linarith [C.g8]) C.near.1 C.near.2 C.flow_lo C.flow_hi C.flow_le
    C.Bm0 C.glob (by positivity) C.left₀ C.right₀
  set E := 2 * (ε₀ * u + δ / g * (R * u + Bm))
  have hE : E ≤ 4 * (ε₀ * u) := C.E_le
  have hE0 : 0 ≤ E := by have := C.Bm0; positivity
  obtain ⟨z₀, z₁, k0, k1, Z0, Z1, z01, hI⟩ := touch_chain (w := half / 2) (Rl := n * c * rel)
    C.hf C.hn C.hs hF C.g0 hE0 C.Bm0 (by linarith) C.zL_ge C.zR_le C.zLR C.const C.flow_le
    C.glob C.zone_low hT
  set D := kdev X α β (at' X zL)
  have hPs : P ∈ s := by rw [hF.eq]; simp
  have hQs : Q ∈ s := by rw [hF.eq]; simp
  have hPk := C.knot hPs
  have hQk := C.knot hQs
  have hPQ : P.1 < Q.1 := by linarith [hF.P_hi, hF.Q_lo]
  have hp := C.kdev_lo hPk (by linarith [hF.P_lo, C.δg]) hF.P_hi.le hF.P_flow
  have hq := C.kdev_hi hQk hF.Q_lo.le (by linarith [hF.Q_hi, C.δg]) hF.Q_flow
  have h0 := C.kdev_zone k0 Z0.1 Z0.2
  have h1 := C.kdev_zone k1 Z1.1 Z1.2
  have hz := C.lev_zone k0 k1 Z0.1 z01 Z1.2
  have hPQl := lev_le (c := c) (F₀ := F₀) C.hf C.glob hPk hQk hPQ hF.P_flow hF.Q_flow
  have hu1 : ε₀ * u ≤ u / 10 := by have := mul_le_mul_of_nonneg_right e01 hu.le; linarith
  have uR : u ≤ R * u := le_mul_of_one_le_left hu.le hR1
  have hab : |(lev n c z₀ - lev n c P) + (lev n c Q - lev n c z₁)| ≤ 3 * (R * u) := by
    have e : (lev n c z₀ - lev n c P) + (lev n c Q - lev n c z₁) =
        (lev n c Q - lev n c P) - (lev n c z₁ - lev n c z₀) := by ring
    rw [e]
    have := abs_sub (lev n c Q - lev n c P) (lev n c z₁ - lev n c z₀)
    linarith
  have hO' : ε₁ * u + E + R * u / (β - α) * g ≤ ε₁ * u + 4 * (ε₀ * u) + R * u / (β - α) * g := by
    linarith
  have hZ1 := C.zR_eq; have hZ2 := C.zL_eq
  have hP1 := hF.P_hi; have hP2 := hF.P_lo; have hQ1 := hF.Q_lo; have hQ2 := hF.Q_hi
  have hz0 := Z0.1; have hz1 := Z1.2; have hz2 := Z1.1; have hz3 := Z0.2
  have hA := touch_alg (ΔZ := z₁.1 - z₀.1) (V₀ := (β - α) / 2) (V₁ := β - α + 2 * δ)
    (Rl := n * c * rel) (T := 8 * (R * u + 2 * (E + Bm)) * (E / g + Bm / (half / 2)) +
      4 * (R * u + 2 * (E + Bm)) * (E / g))
    (by linarith [Z0.1] : 0 < z₀.1 - P.1) (by linarith [Z1.2] : 0 < Q.1 - z₁.1)
    (by linarith : 0 ≤ z₁.1 - z₀.1) (by linarith) (by linarith [Z0.1, Z1.2, hF.Q_lo, hF.P_hi])
    (by linarith [hF.Q_hi, hF.P_lo])
    (lev_kdev (n := n) (c := c) (X := X) (α := α) (β := β) P z₀)
    (lev_kdev (n := n) (c := c) (X := X) (α := α) (β := β) z₁ Q) h0 h1
    (hp.trans hO') (hq.trans hO') hz hab (by
      have e1 : lev n c Q - lev n c P = (lev n c z₀ - lev n c P) + (lev n c z₁ - lev n c z₀) +
        (lev n c Q - lev n c z₁) := by ring
      have e2 : Q.1 - P.1 = (z₀.1 - P.1) + (z₁.1 - z₀.1) + (Q.1 - z₁.1) := by ring
      rw [e1, e2] at hI
      linarith)
  -- the errors, over `n`
  have W_le : R * u + 2 * (E + Bm) ≤ 2 * (R * u) := by linarith
  have W0 : 0 ≤ R * u + 2 * (E + Bm) := by have := C.Bm0; linarith
  have Eg : E / g ≤ 4 * (ε₀ * u) / g := div_le_div_of_nonneg_right hE hg.le
  have Eg0 : 0 ≤ E / g := div_nonneg hE0 hg.le
  have Bw : Bm / (half / 2) ≤ ε₀ * u := C.Bm_w
  have Bw0 : 0 ≤ Bm / (half / 2) := div_nonneg C.Bm0 (by linarith)
  have hRu : 0 ≤ R * u := by positivity
  have t1 : 8 * (R * u + 2 * (E + Bm)) * (E / g + Bm / (half / 2)) +
      4 * (R * u + 2 * (E + Bm)) * (E / g) ≤ u ^ 2 * (R * ε₀ * (96 / g + 16)) := by
    have a1 := mul_le_mul W_le (add_le_add Eg Bw) (add_nonneg Eg0 Bw0) (by positivity)
    have a2 := mul_le_mul W_le Eg Eg0 (by positivity)
    have : 8 * (2 * (R * u)) * (4 * (ε₀ * u) / g + ε₀ * u) + 4 * (2 * (R * u)) *
        (4 * (ε₀ * u) / g) = u ^ 2 * (R * ε₀ * (96 / g + 16)) := by ring
    linarith
  set O' := ε₁ * u + 4 * (ε₀ * u) + R * u / (β - α) * g
  have O'0 : 0 ≤ O' := by positivity
  have t2 : 8 * |D| * (4 * (ε₀ * u) + O') / ((β - α) / 2) ≤
      u ^ 2 * (48 * R * (8 * ε₀ + ε₁ + R * g / (β - α)) / (β - α)) := by
    have a := mul_le_mul_of_nonneg_right C.D_le (by positivity : 0 ≤ 4 * (ε₀ * u) + O')
    have e : u ^ 2 * (48 * R * (8 * ε₀ + ε₁ + R * g / (β - α)) / (β - α)) =
        8 * (3 * R * u) * (4 * (ε₀ * u) + O') / ((β - α) / 2) := by
      simp only [O']; field_simp; ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have t3 : (2 * (3 * (R * u)) * (3 * (ε₀ * u)) + (3 * (ε₀ * u)) ^ 2) / ((β - α) / 2) =
      u ^ 2 * ((36 * R * ε₀ + 18 * ε₀ ^ 2) / (β - α)) := by
    field_simp; ring
  have hA' : 4 * D ^ 2 / (β - α + 2 * δ) ≤ n * c * rel + n * phi₁ R ε₁ g ε₀ (β - α) := by
    have e1 : √(n : ℝ) = u := rfl
    have e2 : kdev X α β (at' X zL) = D := rfl
    rw [e1, e2, ← hun] at hA
    rw [← hun]; unfold phi₁
    linarith
  -- divide by `n c`
  have n0 : (0 : ℝ) < n := by exact_mod_cast C.hn
  have hN : 0 < (n : ℝ) * c := by positivity
  have ph0 := phi₁_nonneg (by linarith) e1.le hg.le e0.le ℓ0.le (g := g) (R := R)
  have hB : 4 * D ^ 2 / ((n : ℝ) * c * (β - α + 2 * δ)) ≤ rel + 2 * phi₁ R ε₁ g ε₀ (β - α) := by
    rw [mul_comm ((n : ℝ) * c), ← div_div, div_le_iff₀ hN]
    have : 0 ≤ (n : ℝ) * phi₁ R ε₁ g ε₀ (β - α) * (2 * c - 1) :=
      mul_nonneg (mul_nonneg n0.le ph0) (by linarith)
    linarith
  -- pass from `n c (ℓ + 2 δ)` to `m`
  have hM := C.m_low
  have np0 := C.np_pos
  have hM0 : (0 : ℝ) < m := by linarith
  have hpe := C.p_eq
  have hN₁ : (n : ℝ) * p ≤ n * c * (β - α + 2 * δ) := by
    rw [hpe]; have : 0 ≤ (n : ℝ) * c * δ := by positivity
    linarith
  have hN₁0 : 0 < (n : ℝ) * c * (β - α + 2 * δ) := by linarith
  have hdiff : (n : ℝ) * c * (β - α + 2 * δ) - m ≤ 2 * n * c * δ + R * u := by
    have := (abs_le.1 C.m_near).1
    have : (n : ℝ) * c * (β - α + 2 * δ) = n * p + 2 * n * c * δ := by rw [hpe]; ring
    linarith
  have hD2 : D ^ 2 ≤ 9 * R ^ 2 * n := by
    have : D ^ 2 = |D| ^ 2 := (sq_abs D).symm
    rw [this, ← hun]
    have := pow_le_pow_left₀ (abs_nonneg _) C.D_le 2
    have e : (3 * R * √(n : ℝ)) ^ 2 = 9 * R ^ 2 * u ^ 2 := by ring
    linarith
  have hgap0 : 0 ≤ 2 * n * c * δ + R * u := by positivity
  have hC : 4 * D ^ 2 / m - 4 * D ^ 2 / ((n : ℝ) * c * (β - α + 2 * δ)) ≤
      216 * R ^ 2 * δ / p ^ 2 + 36 * ε₀ / p := by
    rw [div_sub_div _ _ hM0.ne' hN₁0.ne']
    have p0 : 0 < p := by rw [hpe]; positivity
    have k1 : 4 * D ^ 2 * (n * c * (β - α + 2 * δ)) - m * (4 * D ^ 2) ≤
        36 * R ^ 2 * n * (2 * n * c * δ + R * u) := by
      have a1 := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ 4 * D ^ 2)
      have a2 := mul_le_mul_of_nonneg_right hD2 hgap0
      linarith
    have k2 : n * p / 2 * (n * p) ≤ m * (n * c * (β - α + 2 * δ)) :=
      mul_le_mul hM hN₁ np0.le hM0.le
    refine (div_le_div₀ (by positivity) k1 (by positivity) k2).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have e : (216 * R ^ 2 * δ / p ^ 2 + 36 * ε₀ / p) * (n * p / 2 * (n * p)) =
        108 * R ^ 2 * δ * n ^ 2 + 18 * ε₀ * n ^ 2 * p := by
      field_simp; ring
    rw [e]
    have h1 : 0 ≤ R ^ 2 * δ * n ^ 2 * (3 / 2 - c) :=
      mul_nonneg (by positivity) (by linarith [C.c_hi])
    have h2 := mul_le_mul_of_nonneg_left C.many (by positivity : (0 : ℝ) ≤ 18 * n)
    have e3 : (n : ℝ) ^ 2 = n * n := by ring
    linarith
  have ht := C.tilt_eq
  rw [show kdev X α β (at' X zL) = D from rfl] at ht
  rw [ht, mul_div_assoc', phiT]
  linarith

end Ctx

end TwoNormal.Decide
