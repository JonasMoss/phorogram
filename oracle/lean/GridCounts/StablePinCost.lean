module
public import GridCounts.StablePin
public import GridCounts.StableSigned
import Mathlib.Tactic

/-! # The cost of prescribing the endpoints of wide bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Compare the two constrained minima with the two unrestricted ones
on the same window. The reference optimum is admissible for either
sign. Prices in this file are actual fees per bin.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def pinValue (S : Set ℝ) (l r : ℝ) (W : ℝ → ℝ) (D : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (v : ℝ) :=
  sInf (routeCosts S l r (pinsWide D x j) (fee W id v))

def pinCost (S : Set ℝ) (l r : ℝ) (W : ℝ → ℝ) (D : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (v : ℝ) :=
  pinValue S l r W D x j (-v) + pinValue S l r W D x j v -
    (segmentValue S l r (fee W id (-v)) + segmentValue S l r (fee W id v))

variable {S : Set ℝ} {l r D v : ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ} {j n : ℕ}

theorem Route.pin_min (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (W : ℝ → ℝ) (D v : ℝ) :
    IsLeast (routeCosts S l r (pinsWide D x j) (fee W id v)) (pinValue S l r W D x j v) :=
  hx.minimum (fun i hi _ => ⟨⟨i,hi.le,rfl⟩,⟨i+1,hi,rfl⟩⟩) hs _

theorem Route.pin_bounds (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (W : ℝ → ℝ) (D v : ℝ) :
    segmentValue S l r (fee W id v) ≤ pinValue S l r W D x j v ∧
    pinValue S l r W D x j v ≤ pathCost (fee W id v) x 0 j := by
  have hm := hx.pin_min hs W D v
  obtain ⟨y,m,hy,_,he⟩ := mem_routeCosts.mp hm.1
  exact ⟨(hx.minimum (P:=fun _ _ => True) trivial hs _).2
    (mem_routeCosts.mpr ⟨y,m,hy,trivial,he⟩),
    hm.2 (mem_routeCosts.mpr ⟨x,j,hx,fun i hi _ => ⟨⟨i,hi.le,rfl⟩,⟨i+1,hi,rfl⟩⟩,rfl⟩)⟩

theorem Route.pin_cost_nonneg (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (W : ℝ → ℝ) (D v : ℝ) : 0 ≤ pinCost S l r W D x j v :=
  sub_nonneg.mpr (add_le_add (hx.pin_bounds hs W D (-v)).1 (hx.pin_bounds hs W D v).1)

theorem Route.pin_cost_upper (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hb : BestPath S (fee W id 0) x j) (D v : ℝ) {y z : ℕ → ℝ} {a b : ℕ}
    (hy : Route S l r y a) (hy' : BestPath S (fee W id (-v)) y a)
    (hz : Route S l r z b) (hz' : BestPath S (fee W id v) z b) :
    pinCost S l r W D x j v ≤ v*((a:ℝ)-b) := by
  have h₁ := (hx.pin_bounds hs W D (-v)).2
  have h₂ := (hx.pin_bounds hs W D v).2
  have h₃ := hb.best y a (hy.left.trans hx.left.symm) (hy.right.trans hx.right.symm) hy.mem hy.inc
  have h₄ := hb.best z b (hz.left.trans hx.left.symm) (hz.right.trans hx.right.symm) hz.mem hz.inc
  unfold pinCost
  rw [← hy.optimum_cost hs hy',← hz.optimum_cost hs hz',fee_path_price,
    fee_path_price _ _ v z]
  rw [fee_path_price] at h₁ h₂
  linarith only [h₁,h₂,h₃,h₄]

theorem Route.pin_cost_line {u h : ℝ} {p : Path × Path} (hn : 0 < n) (hu : 0 < u)
    (hx : Route (latticeSites 0 u) 0 (u*n) x j)
    (hb : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j) (D : ℝ) :
    pinCost (latticeSites 0 u) 0 (u*n) (linePath p) D x j (linePrice u h) ≤
      linePrice u h * lineBinsGap n u h p := by
  obtain ⟨y,ha,hb',hy⟩ := lineBins_attained hn hu (-h) p
  obtain ⟨z,hc,hd,hz⟩ := lineBins_attained hn hu h p
  rw [show linePrice u (-h) = -linePrice u h by simp [linePrice]] at hy
  exact hx.pin_cost_upper (sampleSites_finite _ _ _ hu) hb _ _ (hy.route ha hb') hy
    (hz.route hc hd) hz

end OracleCount.GridCone
