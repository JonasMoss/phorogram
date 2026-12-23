module

public import SharpCount.InnerStep
public import SharpRisk.BlockLimit

/-! # From a density on [0,1] to a density on the line

The proofs use a continuous extension of f to the line. The quantities of the perturbed comparison
use the values of f on [0,1] only. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Ext
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {l r : ℝ}

theorem int_ext {F : ℝ → ℝ → ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    ∫ x in l..r, F x (ext f x) = ∫ x in l..r, F x (f x) :=
  intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le hlr] at hx
    simp only [ext_eq (f := f) ⟨hl.trans hx.1, hx.2.trans hr⟩]

theorem prim_ext (hl : 0 ≤ l) (hr : l ≤ 1) : prim (ext f) l = prim f l :=
  int_ext (F := fun _ y => y) le_rfl hl hr

theorem binLossOf_ext (X : Fin n → ℝ) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    binLossOf (ext f) X l r = binLossOf f X l r :=
  int_ext (F := fun _ y => (y - sampleHeight X l r)^2) hl hlr hr

theorem histLoss_ext (X : Fin n → ℝ) (B : Bins) : histLoss (ext f) X B = histLoss f X B :=
  int_ext (F := fun x y => (histogram X B x - y)^2) le_rfl zero_le_one le_rfl

theorem histTube_ext (a : ℝ) (X : Fin n → ℝ) (B : Bins) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    histTube a (ext f) X B l r = histTube a f X B l r :=
  int_ext (F := fun x y => tri a (gap X B x / (n:ℝ)^(1/3:ℝ)) * ((n:ℝ)^(1/3:ℝ) * y)) hl hlr hr

theorem excess_ext {X : Fin n → ℝ} {B : Bins} {e : ℝ} : Excess (ext f) X B e ↔ Excess f X B e := by
  unfold Excess; rw [histLoss_ext, oracleLoss_ext]

variable {N m J : ℕ}

theorem blockCost_ext (X : Fin n → ℝ) (hJ : J < N) (hm : 0 < m) {i j : ℕ} (hij : i < j)
    (hj : j ≤ m) : blockCost (ext f) X N m J i j = blockCost f X N m J i j := by
  rw [blockCost, blockCost, binLossOf_ext X (node_nonneg _ _ _ _) (node_mono N m J hij.le)
    (node_le_one hJ hm hj)]

theorem blockTube_ext (a : ℝ) (X : Fin n → ℝ) (hJ : J < N) (hm : 0 < m) {i j : ℕ}
    (hj : j ≤ m) : blockTube a (ext f) X N m J i j = blockTube a f X N m J i j := by
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl := (Finset.mem_Ico.mp hl).2
  rw [prim_ext (node_nonneg _ _ _ _) (node_le_one hJ hm (by omega)),
    prim_ext (node_nonneg _ _ _ _) (node_le_one hJ hm (by omega))]

theorem blockOpt_ext (X : Fin n → ℝ) (hJ : J < N) (hm : 0 < m) :
    blockOpt (ext f) X N m J = blockOpt f X N m J :=
  opt_congr fun _ _ h h' => blockCost_ext X hJ hm h h'

theorem tiltOpt_ext (a η : ℝ) (X : Fin n → ℝ) (hJ : J < N) (hm : 0 < m) :
    tiltOpt a η (ext f) X N m J = tiltOpt a η f X N m J :=
  opt_congr fun i j h h' => by rw [blockCost_ext X hJ hm h h', blockTube_ext a X hJ hm h']

end OracleCount.SharpCount.Ext
