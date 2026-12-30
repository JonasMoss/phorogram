module
public import GridCounts.StableVisitSwitch
public import GridCounts.StableShell
import Mathlib.Tactic

/-! # Gaussian probability of a change in avoidability

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each prescribed shift takes the event into the mandatory sites
and leaves the original event. Use a disjoint packing in increment space.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem visit_switch_prob {u v γ d H R : ℝ} {n : ℕ}
    (k : ℕ) (hu : 0 < u) (hR : 0 < R) (hH : 0 < H) (hn : 0 < n)
    (hd : n*|d| ≤ R) (hsmall : 10*R*H + 20*R^2 ≤ u) (z : ℝ) :
    lineLaw.real {p | visitSwitch (latticeSites 0 u) 0 (u*k) z v γ d n (linePath p)} ≤
      exp 1 / n * lineLaw.real {p | ¬ visitAvoid (latticeSites 0 u) 0 (u*k) z v γ (linePath p)} +
        32*u^2/H^4 := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  by_cases hz : z ∈ latticeSites 0 u ∩ Set.Ioo 0 (u*k)
  · obtain ⟨i,j,hij,hshift⟩ := jump_shift hu hz
    let W := fun a : Fin k → ℝ => readGrid (1/u) (gridPath a)
    have hm : ∀ a ∈ latticeSites 0 u ∩ Icc 0 (u*k), Measurable (fun w => W w a) :=
      fun a _ => (by unfold W readGrid; fun_prop)
    have he := measurableSet_visitSwitch hs hm z v γ d n
    have hf := (measurableSet_visitAvoid hs hm z v γ).compl
    rw [stable_read hu (visitSwitch _ _ _ z v γ d n) he (fun h => visitSwitch.congr hs h),
      stable_read hu (fun V => ¬ visitAvoid (latticeSites 0 u) 0 (u*k) z v γ V)
        hf (fun h => not_congr (visitAvoid.congr hs h))]
    refine stable_pack hu hR hH hn hij he hf hd ?_ hsmall
    intro w hw b hb hn'
    have h := hw.2.2 b hb hn'
    have heq : ¬ visitAvoid (latticeSites 0 u) 0 (u*k) z v γ (W (w+stableShift i j (b*d))) := by
      apply (not_congr (visitAvoid.congr (c:=0) hs ?_)).mp h
      intro a ha
      rw [add_zero]
      exact hshift w (b*d) a ha
    exact ⟨heq,fun h => heq h.2.1⟩
  have he : {p | visitSwitch (latticeSites 0 u) 0 (u*k) z v γ d n (linePath p)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h => hz h.1
  rw [he,measureReal_empty]
  positivity

end OracleCount.GridCone
