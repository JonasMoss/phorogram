module

public import JumpRisk.Main
public import JumpRisk.LineMain
public import JumpRisk.Tree.Average

/-! # A pilot that averages dyadic trees

`treeAverage` is the weighted mean of the clipped least squares lines on all dyadic trees, computed
from one sample in three equal parts. On the unit interval (k,k+1] and for a height B:

* the first part gives the least squares lines on every tree of depth at most m = ⌊n/3⌋, clipped to
  [0,B] (`cand`),
* the second part gives the weights (`avg`): the tree T with L pieces has the weight
  exp(-m S/(2B)), S = ∫g² - (2/m) Σ g(W_i) + 32 B L/m, where g is the fit on T,
* the third part selects one of 2s+2 heights (`piece`), s = 1 + ⌊log₂ m⌋.

`average_pilot`: the risk is o(n^{-2/3}) for every density of bounded variation on [0,1].
`average_rule`: the histogram of the whole sample nearest to it attains the oracle risk. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot FrequencyRule

/-- The average over all trees of depth at most m. -/
def allTrees : Fitter := fun B m => avg B m m

theorem allTrees_good : allTrees.Good where
  meas B m := measurable_avg B m m
  cand h p := avg_cand h p
  dead := fun {_ _} h {_} hp => avg_dead h hp
  risk := fun {_ _ _ _ _} h hB hM hm {_} hT {_} hg => avg_risk h hB hM hm hT hg

/-- **The average of trees**, from the sample X of size n. -/
def treeAverage (n : ℕ) (X : Fin n → ℝ) : ℝ → ℝ := lineEst allTrees_good n X

/-- What the definition says on (0,1]. -/
theorem treeAverage_eq (n : ℕ) (X : Fin n → ℝ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    ∃ i : Fin (2 * size (n/3) + 2), treeAverage n X x =
      avg (height (size (n/3)) i) (n/3) (n/3) (parts 0 X).1 x := by
  have h : ⌈x⌉ = 1 := Int.ceil_eq_iff.2 (by simpa using hx)
  refine ⟨choice allTrees_good (size (n/3)) (n/3) (parts 0 X), ?_⟩
  rw [treeAverage, lineEst, h, cellEst, piece]
  simp [allTrees]

/-- **The average of trees has risk o(n^{-2/3})** for every density of bounded variation on [0,1]. -/
theorem average_pilot {f : ℝ → ℝ} (hf : BVDensity f) : PilotRisk f treeAverage :=
  unit_pilot (linePilot allTrees_good) (fun _ h => line_pilot allTrees_good h) hf

/-- The same on the whole line. -/
theorem average_pilot_line {f : ℝ → ℝ} (hf : LineBV f) : LineRisk.LinePilotRisk f treeAverage :=
  line_pilot allTrees_good hf

/-- **The nearest histogram attains the oracle risk.** The rule does not depend on f. -/
theorem average_rule : ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins, (∀ n, CountableRule (B n)) ∧
    (∀ n X, PilotNear (treeAverage n X) X (B n X) (1 / ((n:ℝ) + 1))) ∧
    ∀ f : ℝ → ℝ, BVDensity f →
      (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (GeneralPilot.sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂GeneralPilot.sampleLaw f n) atTop
        (𝓝 (limitRisk f)) := by
  choose B hR hB using fun n => exists_near_rule ((average_pilot uniform_bv).l2 n)
    (by positivity : (0:ℝ) < 1 / ((n:ℝ) + 1))
  exact ⟨B, hR, hB, fun f h =>
    near_sharp h (average_pilot h) (fun n => by positivity) tol_lim hR hB (oracleLimit f h)⟩

/-- The uniform density, and a density with a jump. -/
example : PilotRisk (fun _ => 1) treeAverage := average_pilot uniform_bv

theorem jump_bv : BVDensity fun x => if x ≤ 1/2 then 3/2 else 1/2 := by
  have ha (s : Set ℝ) : AntitoneOn (fun x : ℝ => if x ≤ 1/2 then (3/2:ℝ) else 1/2) s :=
    fun x _ y _ hxy => by
      dsimp only
      split_ifs with p q <;> first | exact absurd (hxy.trans p) q | norm_num
  have hv : BoundedVariationOn (fun x : ℝ => -(if x ≤ 1/2 then (3/2:ℝ) else 1/2)) (Icc 0 1) :=
    MonotoneOn.boundedVariationOn (C := 3/2) (ha _).neg fun x _ => by split_ifs <;> norm_num
  refine ⟨?_, fun x _ => by split_ifs <;> norm_num, ?_⟩
  · have h := LipschitzWith.id.neg.comp_boundedVariationOn hv
    simpa [Function.comp_def] using h
  · have h1 : ∫ x in (0:ℝ)..1/2, (if x ≤ 1/2 then (3/2:ℝ) else 1/2) = ∫ x in (0:ℝ)..1/2, 3/2 :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => by
        rw [uIoc_of_le (by norm_num)] at hx; exact ite_eq_left hx.2)
    have h2 : ∫ x in (1/2:ℝ)..1, (if x ≤ 1/2 then (3/2:ℝ) else 1/2) = ∫ x in (1/2:ℝ)..1, 1/2 :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => by
        rw [uIoc_of_le (by norm_num)] at hx; exact ite_eq_right (not_le.2 hx.1))
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1/2) (ha _).intervalIntegrable
      (ha _).intervalIntegrable, h1, h2]
    norm_num

example : PilotRisk (fun x => if x ≤ 1/2 then 3/2 else 1/2) treeAverage := average_pilot jump_bv

end OracleCount.JumpRisk
