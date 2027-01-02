module
public import GridCounts.StablePriceAttackPredict
public import GridCounts.StableSlideKnotLimit
import Mathlib.Tactic

/-! # A slope prediction for long bins without a return assumption

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Round the slide cell up to a later ramp cell contained in the outgoing
bin. Except in a marked cell the exterior secant has almost the same
slope, so a fixed number of offsets suffices.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc Ioo)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def priceCell (d b : ℝ) := ⌊b/d⌋₊ + 2

variable {S : Set ℝ} {r D d b c γ L h H : ℝ} {n i j m : ℕ}
  {w : Path × Path} {x y : ℕ → ℝ}

theorem priceCell_inside {p q : ℝ} (hd : 0 < d) (hb : 0 ≤ b)
    (hb₁ : p-d ≤ b) (hb₂ : b ≤ p) (hw : 4*d ≤ q-p) :
    p ≤ priceCell d b*d ∧ ((priceCell d b:ℝ)+1)*d ≤ q := by
  have h₁ := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hb hd.le))
  have h₂ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (b/d))
  unfold priceCell
  push_cast
  constructor <;> linarith only [h₁,h₂,hb₁,hb₂,hw]

theorem turnNear.secant_predict (hx : turnNear S 0 r γ (linePath w) x j)
    (hy : turnNear S 0 r γ (linePath w) y m) (hi : i < j)
    (hd : 0 < d) (hD : 0 < D) (hH : 512*H ≤ D*d)
    (hl : x i ≤ n*d) (hr : ((n:ℝ)+1)*d ≤ x (i+1))
    (hc : n ∉ rampCells S r γ H d ⌊r/d⌋₊ (linePath w)) :
    ⌊8*edgeSlope (linePath w) (x i) (x (i+1))/D⌋ -
      secantCode D d n (linePath w) y m ∈ slideLabels 1 := by
  let u := (n:ℝ)*d
  let v := ((n:ℝ)+1)*d
  have hu : 0 ≤ u := by unfold u; positivity
  have huv : u ≤ v := by unfold u v; linarith only [hd]
  have hn : n < ⌊r/d⌋₊ := Nat.le_floor ((le_div_iff₀ hd).mpr (by
    push_cast; exact hr.trans (hx.1.site hi).2.2))
  have hdiff : |(rampHeight (linePath w) x j v - rampHeight (linePath w) y m v) -
      (rampHeight (linePath w) x j u - rampHeight (linePath w) y m u)| ≤ 512*H :=
    le_of_not_gt fun h => hc (mem_filter.mpr
      ⟨mem_range.mpr hn,x,j,y,m,hx,hy,v,⟨huv,le_rfl⟩,h⟩)
  apply mem_slideLabels hD
  have he : (rampHeight (linePath w) x j v - rampHeight (linePath w) y m v) -
      (rampHeight (linePath w) x j u - rampHeight (linePath w) y m u) =
      edgeSlope (linePath w) (x i) (x (i+1))*d - rampLin (linePath w) u v y m := by
    rw [← hy.1.rampHeight_diff _ hu huv]
    have h₁ := hx.1.rampHeight_bin (linePath w) hi (p:=u) hl (huv.trans hr)
    have h₂ := hx.1.rampHeight_bin (linePath w) hi (p:=v) (hl.trans huv) hr
    unfold u v at *
    linarith only [h₁,h₂]
  rw [he] at hdiff
  rw [← mul_div_cancel_right₀ (edgeSlope _ _ _) hd.ne',← sub_div,abs_div,abs_of_pos hd,
    div_le_iff₀ hd]
  linarith only [hdiff,hH,mul_pos hD hd]

def priceUnmatched (S : Set ℝ) (r D γ h L : ℝ) (w : Path × Path) (x : ℕ → ℝ) (j : ℕ) :=
  (range j).filter fun i => i+2 ≤ j ∧ 3*h ≤ x (i+1)-x i ∧
    x (i+1)-x i + 3*D/4 ≤ x (i+2)-x (i+1) ∧ D ≤ x (i+2)-x (i+1) ∧
    ∃ y m, turnNear S 0 r γ (linePath w) y m ∧ slideClear h L (x (i+1)) y m

def priceIndex (d h : ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  priceCell d (slideIndex h (x (i+1))*h)

theorem priceUnmatched.inside (hx : Route S 0 r x j)
    (hm : i ∈ priceUnmatched S r D γ h L w x j) (hh : 0 < h) (hd : 3*h ≤ d)
    (hd' : 4*d ≤ D) : x (i+1) ≤ priceIndex d h x i*d ∧
      ((priceIndex d h x i:ℝ)+1)*d ≤ x (i+2) := by
  obtain ⟨_,hi,h₁,_,hw,_⟩ := mem_filter.mp hm
  have hp : 3*h ≤ x (i+1) := by linarith only [h₁,(hx.site (show i ≤ j by omega)).2.1]
  have hpos := slideIndex_interval hh hp hd
  exact priceCell_inside (by linarith) (by positivity) hpos.1 hpos.2 (hd'.trans hw)

theorem priceUnmatched.inj (hx : Route S 0 r x j)
    (hh : 0 < h) (hd : 3*h ≤ d) (hd' : 4*d ≤ D) :
    Set.InjOn (priceIndex d h x) (↑(priceUnmatched S r D γ h L w x j)) := by
  have hlt {i k} (hi : i ∈ priceUnmatched S r D γ h L w x j)
      (hk : k ∈ priceUnmatched S r D γ h L w x j) (hik : i < k) :
      priceIndex d h x i ≠ priceIndex d h x k := by
    have h₁ := (priceUnmatched.inside hx hi hh hd hd').2
    have h₂ := (priceUnmatched.inside hx hk hh hd hd').1
    have h₃ := hx.mono.monotoneOn (mem_filter.mp hi).2.1 (show k+1 ≤ j by
      have := (mem_filter.mp hk).2.1; omega) (by omega : i+2 ≤ k+1)
    intro he
    rw [he] at h₁
    linarith only [h₁,h₂,h₃,hd,hh]
  intro i hi k hk he
  exact le_antisymm (le_of_not_gt fun h => hlt hk hi h he.symm)
    (le_of_not_gt fun h => hlt hi hk h he)

end OracleCount.GridCone
