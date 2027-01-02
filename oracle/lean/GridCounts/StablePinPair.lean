module
public import GridCounts.StablePinCost
public import GridCounts.JumpWindowNear
import Mathlib.Tactic

/-! # A common zero-price budget for both constrained minima

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Add the two inequalities before estimating counts. The reference
count cancels. One unrestricted optimum at price −1 bounds the
combined excess for every sufficiently small pair of prices.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {n j : ℕ} {u h : ℝ} {p : Path × Path} {x : ℕ → ℝ}

theorem Route.pin_pair (hn : 0 < n) (hu : 0 < u) (hh : 0 ≤ h) (hh' : h ≤ 1/2)
    (hx : Route (latticeSites 0 u) 0 (u*n) x j)
    (hb : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j) (D : ℝ) :
    let S := latticeSites 0 u
    let W := linePath p
    let v := linePrice u h
    let d := 2*v*lineBins n u (-1) p
    ∃ y a z b, turnNear S 0 (u*n) d W y a ∧ turnNear S 0 (u*n) d W z b ∧
      pinsWide D x j y a ∧ pinsWide D x j z b ∧
      pathCost (fee W id (-v)) y 0 a = pinValue S 0 (u*n) W D x j (-v) ∧
      pathCost (fee W id v) z 0 b = pinValue S 0 (u*n) W D x j v := by
  intro S W v d
  have hs := sampleSites_finite 0 0 (u*n) hu
  obtain ⟨y,a,hy,py,ey⟩ := mem_routeCosts.mp (hx.pin_min hs W D (-v)).1
  obtain ⟨z,b,hz,pz,ez⟩ := mem_routeCosts.mp (hx.pin_min hs W D v).1
  refine ⟨y,a,z,b,⟨hy,?_⟩,⟨hz,?_⟩,py,pz,ey,ez⟩
  all_goals
    have hy' := ey.trans_le (hx.pin_bounds hs W D (-v)).2
    have hz' := ez.trans_le (hx.pin_bounds hs W D v).2
    rw [fee_path_price,fee_path_price _ _ (-v) x] at hy'
    rw [fee_path_price,fee_path_price _ _ v x] at hz'
    have hmin := hx.optimum_cost hs hb
    change pathCost (fee W id 0) x 0 j = segmentValue S 0 (u*n) (fee W id 0) at hmin
    have h₁ := hb.best y a (hy.left.trans hx.left.symm) (hy.right.trans hx.right.symm)
      hy.mem hy.inc
    have h₂ := hb.best z b (hz.left.trans hx.left.symm) (hz.right.trans hx.right.symm)
      hz.mem hz.inc
    obtain ⟨r,hr,hr',hrb⟩ := lineBins_attained hn hu (-1) p
    let N := lineBins n u (-1) p
    have h₃ := hb.best r N (hr.trans hx.left.symm) (hr'.trans hx.right.symm) hrb.mem hrb.inc
    have h₄ := hrb.best y a (hy.left.trans hr.symm) (hy.right.trans hr'.symm) hy.mem hy.inc
    rw [fee_path_price,fee_path_price _ _ (linePrice u (-1)) y] at h₄
    have hv : 0 ≤ v := by unfold v linePrice; positivity
    have h₅ : 0 ≤ (b:ℝ)*v := by positivity
    have h₆ := mul_le_mul_of_nonneg_left (sub_nonneg.mpr h₁) (sub_nonneg.mpr hh')
    have h₇ := mul_le_mul_of_nonneg_left h₄ hh
    unfold d v linePrice at *
    unfold S W N at *
    unfold segmentValue at hmin
    linarith only [hy',hz',hmin,h₁,h₂,h₅,h₆,h₇,mul_le_mul_of_nonneg_left h₃ hh]

end OracleCount.GridCone
