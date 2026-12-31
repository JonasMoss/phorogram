module
public import GridCounts.StableOrderLimit
import Mathlib.Tactic

/-! # Replacing a count gap by a gap of ordered starts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The comparison holds for any smaller height margin. Count both
orientations, keeping the sign of the count difference.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def orderedGap (k M : ℕ) (u d h b : ℝ) : Set (Path × Path) :=
  {p | ∃ x y j m, Route (latticeSites 0 u) 0 (u*k) x j ∧
    BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j ∧
    turnNear (latticeSites 0 u) 0 (u*k) d (linePath p) y m ∧
    b < |((orderedKnots (linePath p) h M x j y m).card:ℝ) -
      (orderedKnots (linePath p) h M y m x j).card|}

variable {k M : ℕ} {u d d' h g a : ℝ} {E : Set (Path × Path)}

theorem orderControl.gap (hc : orderControl k M u d h a E) (hg : g ≤ h)
    {p : Path × Path} (hp : p ∉ E) {x y : ℕ → ℝ} {j m : ℕ}
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (hb : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j)
    (hy : turnNear (latticeSites 0 u) 0 (u*k) d (linePath p) y m) :
    |((j:ℝ)-m) - (((orderedKnots (linePath p) g M x j y m).card:ℝ) -
      (orderedKnots (linePath p) g M y m x j).card)| ≤ a := by
  have hw (x y : ℕ → ℝ) (j m : ℕ) :
      ((orderedKnots (linePath p) h M x j y m).card:ℝ) ≤
        (orderedKnots (linePath p) g M x j y m).card ∧
      ((orderedKnots (linePath p) g M x j y m).card:ℝ) ≤ (missedKnots x j y m).card :=
    ⟨Nat.cast_le.mpr (Finset.card_le_card (orderedKnots_mono hg)),
      Nat.cast_le.mpr (Finset.card_filter_le _ _)⟩
  rw [hy.1.count_missing hx]
  obtain ⟨h₁,h₂⟩ := hw x y j m
  obtain ⟨h₃,h₄⟩ := hw y x m j
  exact abs_le.mpr (by constructor <;> linarith only [hc p hp hx hb hy,h₁,h₂,h₃,h₄])

theorem orderControl.near (hc : orderControl k M u d h a E) (hg : g ≤ h)
    (hu : 0 < u) (hk : 0 < k) (hd : d' ≤ d) {d₁ : ℝ} (hd₁ : d' ≤ d₁) (b : ℝ) :
    nearGap k u d' (2*(a+b)) ⊆ E ∪ orderedGap k M u d₁ g b := by
  rintro p ⟨j,m,hgap,⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩
  apply or_iff_not_imp_left.mpr
  intro hp
  by_contra hf
  obtain ⟨z,hz₀,hz₁,hz⟩ := lineBins_attained hk hu 0 p
  have hr := hz.route hz₀ hz₁
  rw [show linePrice u 0 = 0 by simp [linePrice]] at hz
  have h {w n} (hw : turnNear (latticeSites 0 u) 0 (u*k) d' (linePath p) w n) :
      |(lineBins k u 0 p:ℝ)-n| ≤ a+b := by
    have hs := hc.gap hg hp hr hz (hw.mono hd)
    have h₁ : |((orderedKnots (linePath p) g M z (lineBins k u 0 p) w n).card:ℝ) -
        (orderedKnots (linePath p) g M w n z (lineBins k u 0 p)).card| ≤ b :=
      le_of_not_gt fun hlt => hf ⟨z,w,_,n,hr,hz,hw.mono hd₁,hlt⟩
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hs,abs_le.mp h₁])
  linarith only [hgap,(abs_le.mp (h (w:=x) ⟨hx,hx'⟩)).1,(abs_le.mp (h (w:=y) ⟨hy,hy'⟩)).2]

theorem orderControl.ordered (hc : orderControl k M u d h a E) (hg : g ≤ h)
    (hu : 0 < u) (hd₀ : 0 ≤ d') (hd : d' ≤ d) {d₁ : ℝ} (hd₁ : d' ≤ d₁) (b : ℝ) :
    orderedGap k M u d' g (a+b) ⊆ E ∪ nearGap k u d₁ b := by
  rintro p ⟨x,y,j,m,hx,hb,hy,hgap⟩
  apply or_iff_not_imp_left.mpr
  intro hp
  have h := hc.gap hg hp hx hb (hy.mono hd)
  have hn : lineNearCount k u d₁ j p :=
    ⟨x,hx,(hx.turnNear_of_best (sampleSites_finite _ _ _ hu) hb (hd₀.trans hd₁)).2⟩
  have hm : lineNearCount k u d₁ m p := ⟨y,hy.1,(hy.mono hd₁).2⟩
  rcases lt_abs.mp hgap with hgap|hgap
  · exact ⟨j,m,by linarith only [abs_le.mp h,hgap],hn,hm⟩
  · exact ⟨m,j,by linarith only [abs_le.mp h,hgap],hm,hn⟩

end OracleCount.GridCone
