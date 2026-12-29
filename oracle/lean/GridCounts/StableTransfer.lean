module
public import GridCounts.StableGaussian
public import GridCounts.StableSiteMeas
public import GridCounts.StableSiteFiber
public import GridCounts.StableScale
import Mathlib.Tactic

/-! # The probability of an almost profitable split

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At a site not required by the optimum, the small outer band is
compared with a whole interval of heights forcing selection of that
same site. This uses the random optimum, including its choice of edge.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {u D H η : ℝ}

private theorem stable_read (hu : 0 < u) (Q : (ℝ → ℝ) → Prop)
    (hQ : MeasurableSet {v : Fin k → ℝ | Q (readGrid (1/u) (gridPath v))})
    (hc : ∀ {W W' : ℝ → ℝ} {c : ℝ},
      (∀ a ∈ latticeSites 0 u ∩ Icc 0 (u*k), W' a = W a + c) → (Q W ↔ Q W')) :
    lineLaw.real {p | Q (linePath p)} = (normalProduct 0 (fun _ : Fin k => u.toNNReal)).real
      {v | Q (readGrid (1/u) (gridPath v))} := by
  have hl := lineSteps_law k 0 hu
  rw [← hl.map_eq,map_measureReal_apply hl.measurable hQ]
  congr 1
  ext p
  apply hc (c := -linePath p 0)
  intro a ha
  obtain ⟨i,rfl⟩ := jump_site_index hu ha
  rw [← Function.comp_apply (f := gridPath) (g := lineSteps k 0 u),← lineGrid_eq,
    jump_readGrid hu,lineGrid,zero_add,sub_eq_add_neg]

theorem splitShell_prob (k : ℕ) (hu : 0 < u) (hD : 0 < D) (hH : 0 < H)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hsmall : 10*D*H + 20*D^2 ≤ u) (z : ℝ) :
    lineLaw.real {p | splitShell (latticeSites 0 u) 0 (u*k) z D η (linePath p)} ≤
      exp 1 * η * lineLaw.real {p | splitUsed (latticeSites 0 u) 0 (u*k) z (linePath p)} +
        32*u^2/H^4 := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  by_cases hz : z ∈ latticeSites 0 u ∩ Ioo 0 (u*k)
  · obtain ⟨i,j,hij,hshift⟩ := jump_shift hu hz
    let W := fun v : Fin k → ℝ => readGrid (1/u) (gridPath v)
    have hm : ∀ a ∈ latticeSites 0 u ∩ Icc 0 (u*k), Measurable (fun v => W v a) :=
      fun a _ => (by unfold W readGrid; fun_prop)
    have he := measurableSet_splitShell hs hm z D η
    have hf := measurableSet_splitUsed hs hm z
    rw [stable_read hu (splitShell _ _ _ z D η) he (fun h => splitShell_congr h),
      stable_read hu (splitUsed _ _ _ z) hf (fun h => splitUsed_congr h)]
    refine stable_gaussian hu hD hH hη hij he hf ?_ hη1 hsmall
    intro v
    exact splitShell_fiber hs ⟨0,by simp⟩ ⟨k,by simp⟩ hD
      (fun s => W (v + fun t => if t = i then s else if t = j then -s else 0)) (W v)
      (hshift v)
  · have he : {p | splitShell (latticeSites 0 u) 0 (u*k) z D η (linePath p)} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun p hp => hz hp.1
    rw [he,measureReal_empty]
    positivity

end OracleCount.GridCone
