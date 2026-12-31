module
public import GridCounts.StableEnergyLimit
public import GridCounts.StableNested
public import GridCounts.StableVariationLimit
import Mathlib.Tactic

/-! # Comparison with one reference fit at zero price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For the capped slope test it suffices to choose one optimum on each
realization and compare to competitors optimal on their own knots.
Allow arbitrarily small total missed variation in each direction.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {u d η b s : ℝ} {k : ℕ} {p : Path × Path}

theorem BestPath.own_sites {S : Set ℝ} {F : ℝ → ℝ → ℝ} {x : ℕ → ℝ} {j : ℕ}
    (hx : BestPath S F x j) : BestPath (x '' Iic j) F x j := by
  refine ⟨fun i hi => ⟨i,hi,rfl⟩,hx.inc,?_⟩
  intro y m hy₀ hym hm hi
  refine hx.best _ _ hy₀ hym ?_ hi
  intro i hi
  obtain ⟨n,hn,he⟩ := hm i hi
  exact he ▸ hx.mem n hn

/-- Both orientations matter since the cap is per bin of the first path. -/
def energyFits (k : ℕ) (u d b η : ℝ) (p : Path × Path) : Prop :=
  let W := linePath p
  let S := latticeSites 0 u
  let t := (1/u)^((1:ℝ)/5)
  ∃ z v, Route S 0 (u*k) z v ∧ BestPath S (fee W id 0) z v ∧
    ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear S 0 (u*k) d W y m →
      BestPath (y '' Iic m) (fee W id 0) y m →
      missedTurn W z v y m ≤ η → missedTurn W y m z v ≤ η →
      cappedEnergy W (1/t^6) z v y m ≤ b ∧ cappedEnergy W (1/t^6) y m z v ≤ b

theorem energyFits.no_gap {g : ℝ} (hf : energyFits k u d b η p)
    (hu : 0 < u) (hg : 0 ≤ g) (hd : g ≤ d)
    (hc : ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
      turnNear (latticeSites 0 u) 0 (u*k) g (linePath p) x j →
      Route (latticeSites 0 u) 0 (u*k) y m → s < (j:ℝ)-m →
      b < cappedEnergy (linePath p) (1/((1/u)^((1:ℝ)/5))^6) x j y m)
    (hn : ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
      turnNear (latticeSites 0 u) 0 (u*k) g (linePath p) x j →
      turnNear (latticeSites 0 u) 0 (u*k) g (linePath p) y m →
      (∀ i ≤ j, x i ∈ y '' Iic m) → (m:ℝ)-j ≤ s)
    (hv : ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
      turnNear (latticeSites 0 u) 0 (u*k) g (linePath p) x j →
      BestPath (x '' Iic j) (fee (linePath p) id 0) x j →
      turnNear (latticeSites 0 u) 0 (u*k) g (linePath p) y m →
      missedTurn (linePath p) x j y m ≤ η) :
    p ∉ nearGap k u g (3*s) := by
  obtain ⟨z,v,hz,hb,h⟩ := hf
  have hz' := hz.turnNear_of_best (sampleSites_finite _ _ _ hu) hb hg
  have h₁ {x : ℕ → ℝ} {j : ℕ}
      (hx : turnNear (latticeSites 0 u) 0 (u*k) g (linePath p) x j) :
      (j:ℝ)-v ≤ 2*s ∧ (v:ℝ)-j ≤ s := by
    obtain ⟨y,m,hy,hm,hmj⟩ := hx.prune_zero
    obtain ⟨h₂,h₃⟩ := h (hy.mono hd) hm.own_sites (hv hz' hb.own_sites hy) (hv hy hm.own_sites hz')
    have h₄ : (v:ℝ)-m ≤ s := le_of_not_gt fun hgt => (hc hz' hy.1 hgt).not_ge h₂
    have h₅ : (m:ℝ)-v ≤ s := le_of_not_gt fun hgt => (hc hy hz hgt).not_ge h₃
    constructor <;> linarith only [hn hy hx hm.mem,h₄,h₅,Nat.cast_le (α:=ℝ) |>.mpr hmj]
  rintro ⟨j,m,ht,⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩
  linarith only [ht,(h₁ (x:=x) ⟨hx,hx'⟩).1,(h₁ (x:=y) ⟨hy,hy'⟩).2]

end OracleCount.GridCone
