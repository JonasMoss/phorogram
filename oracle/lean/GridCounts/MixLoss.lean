module
public import GridCounts.LongPath
public import GridCounts.WindowSample
public import SharpRisk.FewBins
import Mathlib.Tactic

/-! # The path cost is the histogram loss

For oracle/notes/ratio-one-general.md, §§1–3. The cumulative count
uses (l,u] and the histogram uses [l,u). Off the lattice these
conventions agree for every grid path and every target at once.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

theorem path_histLoss {n j : ℕ} {x : ℕ → ℝ} {z : Fin n → ℝ} {q : ℝ → ℝ}
    {a G : ℝ} {allowed : ℝ → Prop} (T : ℝ)
    (hmiss : ∀ i, z i ∉ latticeSites a (1/G)) (hq : ContinuousOn q (Icc 0 1))
    (hm : ∀ i ≤ j, x i ∈ latticeSites a (1/G)) (hi : ∀ i < j, x i < x (i+1))
    (hb : PartitionOn allowed (pathBins x j)) :
    histLoss q z (pathBins x j) = pathCost (windowFee z T G q 0) x 0 j := by
  have hc : Continuous (ext q) := hq.comp_continuous (by fun_prop) clip_mem
  have hmono : StrictMonoOn x (Iic j) :=
    strictMonoOn_of_lt_succ ordConnected_Iic (fun i _ _ hij => hi i hij)
  have hinj : InjOn (fun i => (x i,x (i+1))) (↑(Finset.range j) : Set ℕ) := by
    intro i hi k hk he
    exact hmono.injOn (Finset.mem_range.mp hi).le (Finset.mem_range.mp hk).le
      (congrArg Prod.fst he)
  rw [← histLoss_ext q,hb.histLoss_cont z hc,lossOf,pathBins,Finset.sum_image hinj,
    pathCost,← Finset.range_eq_Ico]
  refine Finset.sum_congr rfl ?_
  intro i h
  have hij := Finset.mem_range.mp h
  have hp := hb.proper _ (show (x i,x (i+1)) ∈ pathBins x j from
    Finset.mem_image.mpr ⟨i,h,rfl⟩)
  simp only [binLossOf,sampleHeight,windowFee,histogramFee,samplePrice,zero_mul,zero_div,
    add_zero,observedMass_sub hp.1 (hi i hij).le,← long_sampleMass hmiss (hm _ hij.le) (hm _ hij)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (hi i hij).le]
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hp.1.trans ht.1,ht.2.trans hp.2.2⟩
  dsimp only
  rw [ext_eq ht',sub_sq_comm]

end OracleCount.GridCone
