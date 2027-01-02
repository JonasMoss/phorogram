module
public import GridCounts.StableEscapeLimit
import Mathlib.Tactic

/-! # Probability tests for repeated excursions

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Both inclusions use the same signed comparison for an exact
optimum and an arbitrary near minimizer.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def escapeGap (k M N : ℕ) (u d h H b : ℝ) : Set (Path × Path) :=
  {p | ∃ x y j m, Route (latticeSites 0 u) 0 (u*k) x j ∧
    BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j ∧
    turnNear (latticeSites 0 u) 0 (u*k) d (linePath p) y m ∧
    b < |((escapeKnots (linePath p) h H M N x j y m).card:ℝ) -
      (escapeKnots (linePath p) h H M N y m x j).card|}

variable {k M N : ℕ} {u d d' h H g a : ℝ} {E : Set (Path × Path)}

theorem escapeControl.near (hc : escapeControl k M N u d h H a E) (hg : g ≤ h)
    (hu : 0 < u) (hk : 0 < k) (hd : d' ≤ d) {d₁ : ℝ} (hd₁ : d' ≤ d₁) (b : ℝ) :
    nearGap k u d' (2*(a+b)) ⊆ E ∪ escapeGap k M N u d₁ g H b := by
  rintro p ⟨j,m,hgap,⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩
  apply or_iff_not_imp_left.mpr
  intro hp
  by_contra hf
  obtain ⟨z,hz₀,hz₁,hz⟩ := lineBins_attained hk hu 0 p
  have hr := hz.route hz₀ hz₁
  rw [show linePrice u 0 = 0 by simp [linePrice]] at hz
  have h {w n} (hw : turnNear (latticeSites 0 u) 0 (u*k) d' (linePath p) w n) :
      |(lineBins k u 0 p:ℝ)-n| ≤ a+b := by
    have hs := hc p hp hr hz (hw.mono hd) g hg
    have h₁ : |((escapeKnots (linePath p) g H M N z (lineBins k u 0 p) w n).card:ℝ) -
        (escapeKnots (linePath p) g H M N w n z (lineBins k u 0 p)).card| ≤ b :=
      le_of_not_gt fun hlt => hf ⟨z,w,_,n,hr,hz,hw.mono hd₁,hlt⟩
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hs,abs_le.mp h₁])
  linarith only [hgap,(abs_le.mp (h (w:=x) ⟨hx,hx'⟩)).1,(abs_le.mp (h (w:=y) ⟨hy,hy'⟩)).2]

theorem escapeControl.escape (hc : escapeControl k M N u d h H a E) (hg : g ≤ h)
    (hu : 0 < u) (hd₀ : 0 ≤ d') (hd : d' ≤ d) {d₁ : ℝ} (hd₁ : d' ≤ d₁) (b : ℝ) :
    escapeGap k M N u d' g H (a+b) ⊆ E ∪ nearGap k u d₁ b := by
  rintro p ⟨x,y,j,m,hx,hb,hy,hgap⟩
  apply or_iff_not_imp_left.mpr
  intro hp
  have h := hc p hp hx hb (hy.mono hd) g hg
  have hn : lineNearCount k u d₁ j p :=
    ⟨x,hx,(hx.turnNear_of_best (sampleSites_finite _ _ _ hu) hb (hd₀.trans hd₁)).2⟩
  have hm : lineNearCount k u d₁ m p := ⟨y,hy.1,(hy.mono hd₁).2⟩
  rcases lt_abs.mp hgap with hgap|hgap
  · exact ⟨j,m,by linarith only [abs_le.mp h,hgap],hn,hm⟩
  · exact ⟨m,j,by linarith only [abs_le.mp h,hgap],hm,hn⟩

end OracleCount.GridCone
