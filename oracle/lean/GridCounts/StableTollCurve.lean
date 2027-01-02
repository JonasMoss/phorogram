module
public import GridCounts.StableTollThrough
public import GridCounts.StableScaleProfile
import Mathlib.Tactic

/-! # A common bound on both price second differences

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each difference is nonnegative. Add them to recover the paired gain
and apply the scale estimate at the price and its double.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u h b ε q r R ρ : ℝ} {n j : ℕ} {p : Path × Path} {x : ℕ → ℝ}

theorem Route.toll_curve (hn : 0 < n) (hu : 0 < u) (hh : 0 < h)
    (hr : 0 < r) (hε : 0 < ε)
    (hp : scaleLoss n u h ρ p ≤ (r*ε)*((n:ℝ)*u*(1/u)^((1:ℝ)/5)))
    (hx : Route (latticeSites 0 u) 0 (u*n) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j)
    (hb : b ∈ Icc (r*h) (h/2)) {v : ℝ} (hv : v = -linePrice u b ∨ v = linePrice u b) :
    let G := fun w => tollMeter (latticeSites 0 u) 0 (linePath p) x j w (u*n)
    G (2*v) - 2*G v ≤ 2*(b*ε*((n:ℝ)*u)*u) := by
  intro G
  have hb₀ := (mul_pos hr hh).trans_le hb.1
  have h₁ := (scaleLoss_gain hn hu hh hr hε hp
    (show b ∈ Icc (r*h) h from ⟨hb.1,by linarith only [hb.2,hh]⟩)).2
  have h₂ := (scaleLoss_gain hn hu hh hr hε hp
    (show 2*b ∈ Icc (r*h) h from
      ⟨by linarith only [hb.1,hb₀],by linarith only [hb.2]⟩)).1
  rw [show linePrice u (2*b) = 2*linePrice u b by unfold linePrice; ring] at h₂
  have hpair (z : ℝ) : G (-linePrice u z) + G (linePrice u z) = priceGain n u z p := by
    have h₃ (w : ℝ) : G w = tollGain (latticeSites 0 u) 0 x (fee (linePath p) id w) j := by
      simpa only [hx.right] using hx.toll_meter_at (W:=linePath p) (v:=w) le_rfl
    rw [h₃,h₃]
    exact hx.toll_gain_pair hu ox
  have h₄ := hpair (2*b)
  rw [show linePrice u (2*b) = 2*linePrice u b by unfold linePrice; ring,← mul_neg] at h₄
  have h₅ (w : ℝ) : 0 ≤ G (2*w) - 2*G w := by
    have hs := sampleSites_finite 0 0 (u*n) hu
    obtain ⟨y,m,hy,_,_,he⟩ := hx.toll_through hs (A:=∅) (by simp [viaSites]) (linePath p) w
    have h₀ := hy.toll_meter_mono hs (linePath p) 0
      (show UsesSite y m 0 from ⟨0,Nat.zero_le _,hy.left⟩)
      (show UsesSite y m (u*n) from ⟨m,le_rfl,hy.right⟩) ((hy.site le_rfl).2.1.trans_eq hy.right)
    rw [hy.toll_meter_start] at h₀
    have ht := hx.toll_meter_double hs ox hy w
    dsimp only at ht
    rw [he,tollThrough,sum_empty,mul_zero,zero_add] at ht
    exact h₀.trans ht
  rcases hv with rfl|rfl
  · linarith only [h₁,h₂,hpair b,h₄,h₅ (linePrice u b)]
  linarith only [h₁,h₂,hpair b,h₄,h₅ (-linePrice u b)]

end OracleCount.GridCone
