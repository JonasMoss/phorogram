module
public import GridCounts.StableScalePick
import Mathlib.Tactic

/-! # Nearly optimal pairs on an interval of prices

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Measure a pair of routes by its total excess at zero and the difference
of the two counts. At any other price its value is affine in that price.
Two support inequalities give simultaneous control of both statistics.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u h : ℝ} {n : ℕ} {p : Path × Path}

def pairExcess (n : ℕ) (u : ℝ) (p : Path × Path) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m : ℕ) :=
  pathCost (fee (linePath p) id 0) x 0 j + pathCost (fee (linePath p) id 0) y 0 m -
    2 * lineZeroMin n u p

def pairNear (n : ℕ) (u : ℝ) (p : Path × Path) (b γ : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  let S := latticeSites 0 u
  let F := fun v => fee (linePath p) id v
  let v := linePrice u b
  Route S 0 (u*n) x j ∧ Route S 0 (u*n) y m ∧
    pathCost (F (-v)) x 0 j + pathCost (F v) y 0 m ≤
      segmentValue S 0 (u*n) (F (-v)) + segmentValue S 0 (u*n) (F v) + γ

variable {x y : ℕ → ℝ} {j m : ℕ} {b γ : ℝ}

theorem pairNear.support (hp : pairNear n u p b γ x j y m) (hu : 0 < u) (a : ℝ) :
    linePrice u a * ((j:ℝ)-m) - pairExcess n u p x j y m ≤ priceGain n u a p := by
  obtain ⟨hx,hy,_⟩ := hp
  have hs := sampleSites_finite 0 0 (u*n) hu
  have aux {z : ℕ → ℝ} {k : ℕ} (hz : Route (latticeSites 0 u) 0 (u*n) z k) (v : ℝ) :
      segmentValue (latticeSites 0 u) 0 (u*n) (fee (linePath p) id v) ≤
        pathCost (fee (linePath p) id 0) z 0 k + k*v := by
    rw [← fee_path_price]
    exact (hz.minimum (P:=fun _ _ => True) trivial hs _).2
      (mem_routeCosts.mpr ⟨z,k,hz,trivial,rfl⟩)
  dsimp only [priceGain,pairExcess]
  linarith only [aux hx (-linePrice u a),aux hy (linePrice u a)]

theorem pairNear.value (hp : pairNear n u p b γ x j y m) :
    priceGain n u b p ≤ linePrice u b * ((j:ℝ)-m) - pairExcess n u p x j y m + γ := by
  have hc := hp.2.2
  rw [fee_path_price,fee_path_price _ _ (linePrice u b)] at hc
  dsimp only [priceGain,pairExcess]
  linarith only [hc]

theorem pairNear.scale (hp : pairNear n u p b γ x j y m) (hn : 0 < n) (hu : 0 < u)
    (hb : 0 ≤ b) (hbh : 2*b ≤ h) (ρ : ℝ) :
    let G := lineBinsGap n u h p
    let v := linePrice u b
    let E := pairExcess n u p x j y m
    let B := linePrice u h * scaleLoss n u h ρ p
    0 ≤ E ∧ E ≤ B + 2*γ ∧ |v * (((j:ℝ)-m) - G)| ≤ B + γ := by
  intro G v E B
  have he : 0 ≤ E := by
    have h₀ := hp.support hu 0
    rw [priceGain_zero,show linePrice u 0 = 0 by simp [linePrice]] at h₀
    unfold E
    linarith only [h₀]
  have hγ : 0 ≤ γ := by linarith only [hp.support hu b,hp.value]
  have hl := (priceGain_bounds hn hu h ρ p)
  have h₀ : 0 ≤ B := hl.1.trans hl.2
  have h₁ := priceGain_support hn hu p h b
  have hv : 0 ≤ v := by unfold v linePrice; positivity
  have h₂ : 2*v ≤ linePrice u h := by
    unfold v linePrice
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbh (by positivity)
  have h₃ : v * (((j:ℝ)-m) - G) ≤ γ := by
    rcases le_total ((j:ℝ)-m) G with hle|hle
    · exact (mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr hle)).trans hγ
    have hm := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hle)
    dsimp only [G,v] at *
    linarith only [hp.support hu h,hp.value,h₁,hm]
  refine ⟨he,?_,abs_le.mpr ⟨?_,h₃.trans (le_add_of_nonneg_left h₀)⟩⟩
  all_goals
    dsimp only [B,v,G,E] at *
    linarith only [hl.2,h₁,hp.value,h₃,he]

end OracleCount.GridCone
