module
public import HaarRisk.TreeBias
public import HaarRisk.DictBase
import Mathlib.Tactic

/-! The empirical objective is the recursive cost evaluated at the scaled
centered left CDF. This identity holds for every sample, including ties. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk GeneralPilot

theorem Tree.Valid.fold_bins {η l r : ℝ} {T : Tree} (hv : T.Valid η l r)
    (c : ℝ → ℝ → ℝ) :
    T.fold (fun _ _ _ => 0) c l r = ∑ e ∈ T.bins l r, c e.1 e.2 := by
  induction T generalizing l r with
  | leaf => simp [Tree.fold,Tree.bins]
  | split t L R ih jh =>
    rw [Tree.fold,zero_add,Tree.bins,Finset.sum_union hv.bins_disjoint]
    rw [Tree.Valid] at hv
    rw [ih hv.2.2.2.2.1,jh hv.2.2.2.2.2]

theorem empirical_fold {f : ℝ → ℝ} {n : ℕ} (X : Fin n → ℝ) (m : ℝ) {η : ℝ}
    {T : Tree} (hf : H1Density f) (hv : T.Valid η 0 1) :
    T.fold (fun _ _ _ => 0) (treeCost (ext f)
      (fun x => m * (leftCDF X x - prim (ext f) x)) m) 0 1 =
    m^2 * lossOf f X (T.bins 0 1) := by
  rw [hv.fold_bins,lossOf,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨hl,hw,hr⟩ := hv.bins_free.proper e he
  have heq : binLossOf f X e.1 e.2 = binLossOf (ext f) X e.1 e.2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hw.le]
    intro x hx
    simp only [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1,hx.2.trans hr⟩)]
  rw [heq,binLossOf_bias hf.dens.cont X hw,massErr,sampleMass_eq X hw.le,treeCost]
  ring

end OracleCount.HaarRisk
