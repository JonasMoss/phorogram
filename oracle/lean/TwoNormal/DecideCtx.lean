module

public import TwoNormal.DecideZone
import Mathlib.Tactic

/-!
# What one flat interval gives, abstractly

`Ctx` collects what the decision needs for one flat interval `[α, β]` with height `c`, zone
`[zL, zR]` of half width `half`, a best core `s`, the relief `rel`, the tilt `ti` and the number
`m` of observations in the interval. The constants `R`, `ε₁`, `g`, `ε₀`, `δ` are chosen in this
order; `n` is large.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open FreeCuts (Knot below upto)
open FreeCuts.Notch (Rel)
open TameBins.Gap (IsCore IsBest knots)
open TameBins.FlatPiece (dv at' num' smp Err Padded)

/-- The data for one flat interval. -/
structure Ctx (f : ℝ → ℝ) (n : ℕ) (X : Fin n → ℝ) (s : List Knot)
    (c α β p zL zR half F₀ Bm rel ti : ℝ) (m : ℕ) (R ε₁ g ε₀ δ : ℝ) : Prop where
  hf : Integrable f
  hn : 0 < n
  hs : IsBest f (Icc 0 1) X s
  hX : Function.Injective X
  α0 : 0 ≤ α
  β1 : β ≤ 1
  lt : α < β
  c_lo : 1 / 2 ≤ c
  c_hi : c ≤ 3 / 2
  p_eq : p = c * (β - α)
  zL_eq : zL = (α + β) / 2 - half
  zR_eq : zR = (α + β) / 2 + half
  half_pos : 0 < half
  half_le : 8 * half ≤ β - α
  const : ∀ t ∈ Icc α β, t ≤ zL + half / 2 ∨ zR - half / 2 ≤ t → flow f n c t = F₀
  flow_le : ∀ t ∈ Icc α β, |flow f n c t - F₀| ≤ Bm
  Bm0 : 0 ≤ Bm
  Bm_le : Bm ≤ ε₀ * √n * (half / 2)
  glob : ∀ z ∈ knots (Icc 0 1) X, ∀ z' ∈ knots (Icc 0 1) X, z.1 < z'.1 → |dv f n z z'| ≤ R * √n
  left₁ : Err f n (Icc 0 1) X (α - g) (α + g) (ε₁ * √n)
  right₁ : Err f n (Icc 0 1) X (β - g) (β + g) (ε₁ * √n)
  left₀ : Err f n (Icc 0 1) X (α - δ) (α + δ) (ε₀ * √n)
  right₀ : Err f n (Icc 0 1) X (β - δ) (β + δ) (ε₀ * √n)
  zone : Err f n (Icc 0 1) X zL zR (ε₀ * √n)
  no : ∀ i, X i ≠ α ∧ X i ≠ zL ∧ X i ≠ zR ∧ X i ≠ β
  near : (∃ q ∈ s, |q.1 - α| ≤ δ) ∧ ∃ q ∈ s, |q.1 - β| ≤ δ
  R1 : 1 ≤ R
  ε₀0 : 0 < ε₀
  ε₀1 : ε₀ ≤ 1 / 10
  ε₁0 : 0 < ε₁
  g0 : 0 < g
  g8 : 8 * g ≤ β - α
  δ0 : 0 < δ
  δg : 2 * δ ≤ g
  δε : δ * (R + 1) ≤ ε₀ * g
  one : 1 ≤ ε₀ * √n
  narrow : 2 * R * half ≤ ε₀ * (β - α)
  narrow₂ : 72 * R ^ 2 * half ≤ ε₀ * (β - α) ^ 2
  many : 2 * R ^ 3 * √n ≤ ε₀ * n * p
  zone_low : ∀ l : List Knot, l.Pairwise Rel → (∀ z ∈ l, z ∈ knots (Icc 0 1) X ∧ z.1 ∈ Icc zL zR) →
    -(n * c * rel) ≤ bins (tau f n c) l
  row : ∀ η' : ℝ, 0 < η' → rel < η' ∨ ∃ r : List Knot, r ≠ [] ∧ r.Pairwise Rel ∧
    (∀ z ∈ r, z ∈ knots (Icc 0 1) X ∧ z.1 ∈ Icc zL zR) ∧ bins (tau f n c) r ≤ -(n * c * (rel - η'))
  tilt_eq : ti ^ 2 = kdev X α β (at' X zL) ^ 2 / m
  m_eq : (m : ℝ) - n * c * (β - α) = dv f n (at' X α) (at' X β)
  m_def : m = num' α β X

end TwoNormal.Decide
