module
public import GridCounts.StableDetour
public import GridCounts.StableSplice
public import GridCounts.JumpCriterion
import Mathlib.Tactic

/-! # Testing count imbalance on long stretches

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The comparison is with a single exact optimizer at zero price.
On the event where short stretches have few disputed knots, the two
failure probabilities compare up to a change in tolerance.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u d d' a b : ℝ} {k M : ℕ} {E : Set (Path × Path)}

/-- Net imbalance after omitting knots between common ends at
distance at most M edges, tested on each route separately. -/
def farGap (k M : ℕ) (u d b : ℝ) : Set (Path × Path) :=
  {p | ∃ x y j m, Route (latticeSites 0 u) 0 (u*k) x j ∧
    BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j ∧
    turnNear (latticeSites 0 u) 0 (u*k) d (linePath p) y m ∧
    b < |((farKnots M x j y m).card:ℝ) - (farKnots M y m x j).card|}

def shortControl (k M : ℕ) (u d a : ℝ) (E : Set (Path × Path)) : Prop :=
  ∀ p ∉ E, ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
    BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
    turnNear (latticeSites 0 u) 0 (u*k) d (linePath p) y m →
    ((nearKnots M x j y m).card:ℝ) + (nearKnots M y m x j).card ≤ a

theorem turnNear.mono {S : Set ℝ} {l r : ℝ} {x : ℕ → ℝ} {j : ℕ} {W : ℝ → ℝ}
    (hx : turnNear S l r d W x j) (hd : d ≤ d') : turnNear S l r d' W x j :=
  ⟨hx.1,hx.2.trans (by gcongr)⟩

theorem Route.turnNear_of_best {l r : ℝ} {S : Set ℝ} {j : ℕ} {x : ℕ → ℝ} {W : ℝ → ℝ}
    (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hb : BestPath S (fee W id 0) x j) (hd : 0 ≤ d) : turnNear S l r d W x j :=
  ⟨hx,(hx.optimum_cost hs hb).trans_le (le_add_of_nonneg_right hd)⟩

theorem shortControl.near (hc : shortControl k M u d a E)
    (hu : 0 < u) (hk : 0 < k) (hd : d' ≤ d) {d₁ : ℝ} (hd₁ : d' ≤ d₁) (b : ℝ) :
    nearGap k u d' (2*(a+b)) ⊆ E ∪ farGap k M u d₁ b := by
  rintro p ⟨j,m,hgap,⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩
  apply or_iff_not_imp_left.mpr
  intro hp
  by_contra hf
  obtain ⟨z,hz₀,hz₁,hz⟩ := lineBins_attained hk hu 0 p
  have hr := hz.route hz₀ hz₁
  rw [show linePrice u 0 = 0 by simp [linePrice]] at hz
  have h {w n} (hw : turnNear (latticeSites 0 u) 0 (u*k) d' (linePath p) w n) :
      |(lineBins k u 0 p:ℝ)-n| ≤ a+b := by
    have hs := hc p hp hr hz (hw.mono hd)
    have h₁ : |((farKnots M z (lineBins k u 0 p) w n).card:ℝ) -
        (farKnots M w n z (lineBins k u 0 p)).card| ≤ b :=
      le_of_not_gt fun hlt => hf ⟨z,w,_,n,hr,hz,hw.mono hd₁,hlt⟩
    rw [route_count_detour hr hw.1 M]
    refine (abs_add_le _ _).trans (add_le_add ?_ h₁)
    refine (abs_sub _ _).trans ?_
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] using hs
  linarith only [hgap,(abs_le.mp (h (w:=x) ⟨hx,hx'⟩)).1,(abs_le.mp (h (w:=y) ⟨hy,hy'⟩)).2]

theorem shortControl.far (hc : shortControl k M u d a E)
    (hu : 0 < u) (hd₀ : 0 ≤ d') (hd : d' ≤ d) {d₁ : ℝ} (hd₁ : d' ≤ d₁) (b : ℝ) :
    farGap k M u d' (a+b) ⊆ E ∪ nearGap k u d₁ b := by
  rintro p ⟨x,y,j,m,hx,hb,hy,hgap⟩
  apply or_iff_not_imp_left.mpr
  intro hp
  have h := hc p hp hx hb (hy.mono hd)
  have he := route_count_detour hx hy.1 M
  have hn : lineNearCount k u d₁ j p :=
    ⟨x,hx,(hx.turnNear_of_best (sampleSites_finite _ _ _ hu) hb (hd₀.trans hd₁)).2⟩
  have hm : lineNearCount k u d₁ m p := ⟨y,hy.1,(hy.mono hd₁).2⟩
  have h₁ := Nat.cast_nonneg (α:=ℝ) (nearKnots M x j y m).card
  have h₂ := Nat.cast_nonneg (α:=ℝ) (nearKnots M y m x j).card
  rcases lt_abs.mp hgap with hgap|hgap
  · exact ⟨j,m,by linarith only [h,he,hgap,h₁],hn,hm⟩
  · exact ⟨m,j,by linarith only [h,he,hgap,h₂],hm,hn⟩

end OracleCount.GridCone
