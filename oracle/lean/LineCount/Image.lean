module

public import LineCount.Cut
public import LineCount.Ends
import Mathlib.Tactic

/-! # The bins of a window as a partition of [0,1]

A patch C of [u,u+w] is the image of a partition P of [0,1]. If C is near optimal for f then P is
near optimal for the pilot cφ. The counts are the same. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {f : ℝ → ℝ} {J : Set ℝ} {u w q v a b τ : ℝ} {n N : ℕ} {X : Fin n → ℝ} {Y : Fin N → ℝ}
  {B C D P : Bins}

/-- Every patch of [u,u+w] comes from a partition of [0,1]. -/
theorem exists_unit (hw : 0 < w) (hC : Patch (fun _ => True) u (u+w) C) :
    ∃ P, FreePartition P ∧ onLine u w P = C := by
  have h1 := hC.affine (-u/w) (inv_pos.mpr hw)
  have e1 (x : ℝ) : -u/w + w⁻¹*x = (x-u)/w := by field_simp; ring
  simp only [e1, sub_self, zero_div, add_sub_cancel_left, div_self hw.ne'] at h1
  refine ⟨_, ⟨h1.proper, h1.knots, h1.sep, h1.covers⟩, ?_⟩
  unfold onLine
  rw [Finset.image_image]
  have e2 (x : ℝ) : u+w*((x-u)/w) = x := by field_simp; ring
  simp only [Function.comp_def, e2, Prod.mk.eta, Finset.image_id']

theorem number_onLine (hw : 0 < w) (p : ℝ × ℝ → Prop) (P : Bins) :
    number p (onLine u w P) = number (fun e => p (u+w*e.1, u+w*e.2)) P := by
  classical
  unfold number onLine
  rw [Finset.filter_image, Finset.card_image_of_injective _ (affine_inj u hw)]

theorem occupied_number (X : Fin n → ℝ) (B : Bins) :
    occupied X B = number (fun e => 0 < sampleMass X e.1 e.2) B := by
  unfold occupied number; congr!

theorem size_number (X : Fin n → ℝ) (B : Bins) (k : ℕ) :
    sizeCount X B k = number (fun e => (n:ℝ)*sampleMass X e.1 e.2 = k) B := by
  unfold sizeCount number; congr!

theorem number_congr {p p' : ℝ × ℝ → Prop} (h : ∀ e ∈ B, p e ↔ p' e) :
    number p B = number p' B := by
  classical
  unfold number; congr 1; exact Finset.filter_congr h

/-- The counts agree in both scales. -/
theorem counts_onLine (hw : 0 < w) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    (hP : FreePartition P) : occupied X (onLine u w P) = occupied Y P ∧
      ∀ k, sizeCount X (onLine u w P) k = sizeCount Y P k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h1 (e) (he : e ∈ P) := hS e.1 e.2 (hP.proper e he).1 (hP.proper e he).2.2
  constructor
  · rw [occupied_number, occupied_number, number_onLine hw]
    refine number_congr fun e he => ?_
    dsimp only
    rw [← mul_pos_iff_of_pos_left hn', ← h1 e he, mul_pos_iff_of_pos_left hN']
  · intro k
    rw [size_number, size_number, number_onLine hw]
    exact number_congr fun e he => by dsimp only; rw [h1 e he]

theorem onLine_mono {P Q : Bins} (h : P ⊆ Q) : onLine u w P ⊆ onLine u w Q :=
  Finset.image_subset_image h

/-- Near optimality of the image in the unit scale. -/
theorem Win.near_patch (h : Win f u w q) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hP : Patch (fun _ => True) a b P)
    (hopt : ∀ D, Patch (fun _ => True) (u+w*a) (u+w*b) D →
      lossOf f X (onLine u w P) ≤ lossOf f X D + τ) (hD : Patch (fun _ => True) a b D) :
    lossOf (ext fun x => q*n/N*unitFun f u w q x) Y P ≤
      lossOf (ext fun x => q*n/N*unitFun f u w q x) Y D + (n/N:ℝ)^2*w*τ := by
  have hw := h.hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h1 := mul_le_mul_of_nonneg_left (hopt (onLine u w D) (hD.affine u hw)) hw.le
  rw [mul_add, h.loss hS hn hN ha hb hP, h.loss hS hn hN ha hb hD] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (n/N:ℝ))
  have e1 (z : ℝ) : (n/N:ℝ)^2*((N/n:ℝ)^2*z) = z := by field_simp
  rw [mul_add, e1, e1] at h2
  linarith

theorem Win.pilot_near (h : Win f u w q) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    (hP : FreePartition P) (hopt : ∀ D, Patch (fun _ => True) u (u+w) D →
      lossOf f X (onLine u w P) ≤ lossOf f X D + τ) :
    PilotNear (fun x => q*n/N*unitFun f u w q x) Y P ((n/N:ℝ)^2*w*τ) := by
  have hc : Continuous (ext fun x => q*n/N*unitFun f u w q x) := by
    rw [ext_const_mul]; exact continuous_const.mul h.h1.dens.cont
  refine ⟨hP, fun D hD => ?_⟩
  rw [← GeneralPilot.histLoss_ext, ← GeneralPilot.histLoss_ext _ _ D, hP.histLoss_cont Y hc,
    hD.histLoss_cont Y hc]
  exact h.near_patch hS hn hN le_rfl le_rfl ⟨hP.proper, hP.knots, hP.sep, hP.covers⟩
    (by simpa using hopt) ⟨hD.proper, hD.knots, hD.sep, hD.covers⟩

/-- Knots of the patch inside the window are knots of the fit. -/
theorem knot_of_patch (hu : IsKnot B u) (hv : IsKnot B v)
    (hBC : insideBins B u v ⊆ C) {x : ℝ} (hux : u < x) (hxv : x < v) (hx : IsKnot C x) :
    IsKnot B x := by
  intro e he hlt
  by_cases h1 : e.1 < u
  · exact (hu e he h1).trans hux.le
  · push Not at h1
    exact hx e (hBC (Finset.mem_filter.mpr ⟨he, h1, hv e he (hlt.trans hxv)⟩)) hlt

theorem knot_onLine (hw : 0 < w) (hx : IsKnot P a) : IsKnot (onLine u w P) (u+w*a) := by
  intro e he hlt
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  dsimp only at hlt ⊢
  have h1 : d.1 < a := lt_of_mul_lt_mul_left (by linarith : w*d.1 < w*a) hw.le
  have := hx d hd h1
  gcongr

/-- **Near optimality between two knots** in the unit scale. B is near optimal, and the patch
contains the bins of B between the knots. -/
theorem NearIn.between (hB : NearIn J f X τ B) (hJ : IsUpperSet J) (hf : SquareDensity f)
    (h : Win f u w q) (huJ : u ∈ J) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    (hP : FreePartition P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hPa : IsKnot P a)
    (hPb : IsKnot P b) (hBa : IsKnot B (u+w*a)) (hBb : IsKnot B (u+w*b))
    (hBP : insideBins B (u+w*a) (u+w*b) ⊆ onLine u w P) :
    NearBetween (fun x => q*n/N*unitFun f u w q x) Y P a b ((n/N:ℝ)^2*w*τ) := by
  have hw := h.hw
  have hP' := hP.inside_patch ha hb hPa hPb
  refine ⟨hPa, hPb, fun D hD => h.near_patch hS hn hN ha hb hP' (fun D' hD' => ?_) hD⟩
  refine hB.replace hJ hf.integrable hf.sq (by gcongr) (hJ (by nlinarith) huJ) hBa hBb
    (hP'.affine u hw) (fun e he => ?_) hD'
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (hBP he)
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp he
  dsimp only at h1 h2
  exact (mem_onLine hw).mpr (Finset.mem_filter.mpr ⟨hd,
    le_of_mul_le_mul_left (by linarith : w*a ≤ w*d.1) hw,
    le_of_mul_le_mul_left (by linarith : w*d.2 ≤ w*b) hw⟩)

end OracleCount.LineCount
