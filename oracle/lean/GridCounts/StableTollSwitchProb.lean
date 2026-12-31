module
public import GridCounts.StableTollSwitch
public import GridCounts.StableShell
import Mathlib.Tactic

/-! # Gaussian cost of switching a selected prefix

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Charge each site once against its mandatory probability on the whole
window. Neither the prefix length nor the number of endpoints enters.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem toll_switch_prob {u v γ d H R : ℝ} {n : ℕ}
    (k : ℕ) (hu : 0 < u) (hR : 0 < R) (hH : 0 < H) (hn : 0 < n)
    (hd : n*|d| ≤ R) (hsmall : 10*R*H + 20*R^2 ≤ u) (z s : ℝ) (rule : ℝ → Finset ℝ → ℝ) :
    lineLaw.real {p | tollSwitch (latticeSites 0 u) 0 (u*k) z s R v γ d n rule (linePath p)} ≤
      exp 1 / n * lineLaw.real {p | ¬ visitAvoid (latticeSites 0 u) 0 (u*k) z 0 0 (linePath p)} +
        32*u^2/H^4 := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  by_cases hz : z ∈ latticeSites 0 u ∩ Set.Ioo 0 (u*k)
  · obtain ⟨i,j,hij,hshift⟩ := jump_shift hu hz
    let W := fun a : Fin k → ℝ => readGrid (1/u) (gridPath a)
    have hm : ∀ a ∈ latticeSites 0 u ∩ Icc 0 (u*k), Measurable (fun w => W w a) :=
      fun a _ => (by unfold W readGrid; fun_prop)
    have he := measurableSet_tollSwitch hs hm z s R v γ d n rule
    have hf := (measurableSet_visitAvoid hs hm z 0 0).compl
    rw [stable_read hu (tollSwitch _ _ _ z s R v γ d n rule) he (fun h => tollSwitch.congr hs h),
      stable_read hu (fun V => ¬ visitAvoid (latticeSites 0 u) 0 (u*k) z 0 0 V)
        hf (fun h => not_congr (visitAvoid.congr hs h))]
    refine stable_pack hu hR hH hn hij he hf hd ?_ hsmall
    intro w hw b hb hn'
    exact tollSwitch.shift hs hw hb hn' hd (hshift w (b*d))
  have he : {p | tollSwitch (latticeSites 0 u) 0 (u*k) z s R v γ d n rule (linePath p)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h => hz h.1
  rw [he,measureReal_empty]
  positivity

end OracleCount.GridCone
