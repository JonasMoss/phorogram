module

public import Budget.Defs
public import SharpRisk.LowerParts
import Mathlib.Tactic

/-! # The ends of a block, with a price per step

The chains of `SharpRisk.Ends` when every step has the extra cost θ. They have at most three steps,
so the price adds at most 3θ. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk SharpRisk.Setting

/-- Scaled loss of one bin between two mesh points, with the price θ. -/
def cellP (θ : ℝ) (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (z D : ℝ) (i j : ℕ) : ℝ :=
  cellCost f X z D i j + θ

theorem opt_leP (θ : ℝ) (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (z D : ℝ) {i j : ℕ} (h : i < j) :
    SharpRisk.opt (cellP θ f X z D) j ≤
      SharpRisk.opt (cellP θ f X z D) i + (cellCost f X z D i j + θ) :=
  opt_le (cellP θ f X z D) h

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T k i j : ℕ}
  {z D U ε η ω R s t θ : ℝ}

section
variable (S : Setting f g X B T k z D U ε η ω R)
include S

/-- **Right end.** From the last knot s, rounded down to the mesh, to the end of the block. -/
theorem right_endP (hθ : 0 ≤ θ) (hs1 : z + U ≤ s) (hs2 : s ≤ z + T*U - U) (hi : i < T*k)
    (hsi : s ∈ Ico (pt z D i) (pt z D (i+1)))
    (hno : ∀ x ∈ Ioo (s+η*U) (z + T*U - U), ¬ SharpRisk.IsKnot B x) :
    SharpRisk.opt (cellP θ f X z D) (T*k) ≤
      SharpRisk.opt (cellP θ f X z D) i + n*sqErr f X B s (z+T*U) +
      2*η*n*U*(T*U)*en g (pt z D i) (z+T*U) +
      9*n*U^2*en g (z+T*U-3*U) (z+T*U) + R/2 + 2*θ := by
  have hU := S.U_pos
  have hn := S.np
  have hη := S.η_pos
  have hD := S.D_le_third
  have hηU := S.ηU_pos
  have hηU' := S.ηU_le
  have hR := S.R_nonneg
  have hk := S.k_pos
  have hT := S.Tk_le
  have hsi2 := hsi.2
  rw [pt_succ] at hsi2
  have hT' : (0:ℝ) < T := by have := S.five; positivity
  have hw : 0 ≤ 2*η*n*U*(T*U) := by positivity
  have ei := S.pt_le_end hi.le
  have p1 := mul_nonneg hw (en_nonneg (g := g) ei)
  have ik : i ≤ T*k-k := by
    by_contra! h
    have := S.pt_lt h
    rw [S.pt_last] at this; linarith [hsi.1]
  rcases le_or_gt (z + T*U - 2*U) s with hc | hc
  · have h1 := opt_leP θ f X z D hi
    have h2 := S.cost_short le_rfl (by simp) (by omega : i+k ≤ T*k)
      (show z+T*U-3*U ≤ pt z D i by linarith) S.pt_end.le
      (by rw [S.pt_end]; linarith)
    have p2 := mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
      (show s ≤ z+T*U by linarith))
    linarith
  · have hik : i + k ≤ T*k-k := by
      by_contra! h
      have h1 := S.pt_lt h
      have h2 : pt z D (i+k) = pt z D i + U := by rw [S.unit]; unfold pt; push_cast; ring
      rw [S.pt_last, h2] at h1; linarith [hsi.1]
    have h1 := opt_leP θ f X z D (show i < T*k-k by omega)
    have h2 := opt_leP θ f X z D (show T*k-k < T*k by omega)
    have h3 := S.cost_short le_rfl (by simp) (by omega : T*k-k+k ≤ T*k)
      (show z+T*U-3*U ≤ pt z D (T*k-k) by rw [S.pt_last]; linarith) S.pt_end.le
      (by rw [S.pt_end, S.pt_last]; linarith)
    have h4 := S.cost_base (by omega : T*k-k ≤ T*k) (by simp) hik
    rw [S.pt_last] at h4
    have q1 : pt z D i ≤ s+η*U := by linarith [hsi.1]
    have q2 : s+η*U ≤ z+T*U-U := by linarith
    have h5 := bias_trim S.dens (ρ := 2*(η*U)) q1 q2 (by linarith)
    change _ ≤ _ + _*en g _ _ at h5
    have r1 := S.right
    have r0 := S.left
    have h6 := bias_le_sqErr (X := X) S.dens.cont S.part (show 0 ≤ s+η*U by linarith) q2
      (by linarith) hno
    have h7 := sqErr_mono (X := X) S.dens.cont S.part (show 0 ≤ s by linarith)
      (show s ≤ s+η*U by linarith) q2 (show z+T*U-U ≤ z+T*U by linarith) r1
    have h8 : 2*(η*U)*(z+T*U-U-pt z D i)*en g (pt z D i) (z+T*U-U) ≤
        2*(η*U)*(T*U)*en g (pt z D i) (z+T*U) := by
      refine mul_le_mul ?_ (en_mono S.dens le_rfl (q1.trans q2) (by linarith))
        (en_nonneg (q1.trans q2)) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith [S.le_pt i]) (by positivity)
    have h9 := mul_le_mul_of_nonneg_left (show bias f (pt z D i) (z+T*U-U) ≤
      sqErr f X B s (z+T*U) + 2*(η*U)*(T*U)*en g (pt z D i) (z+T*U) by linarith) hn.le
    linarith

/-- **Left end.** From the start of the block to the first knot t, rounded down to the mesh. -/
theorem left_endP (hθ : 0 ≤ θ) (ht1 : z + U ≤ t) (ht2 : t ≤ z + T*U - U) (hj : j < T*k)
    (htj : t ∈ Ico (pt z D j) (pt z D (j+1))) (hno : ∀ x ∈ Ioo (z+U) t, ¬ SharpRisk.IsKnot B x) :
    SharpRisk.opt (cellP θ f X z D) j ≤ n*sqErr f X B z t + 9*n*U^2*en g z (z+3*U) + R/2 + 2*θ := by
  have hU := S.U_pos
  have hn := S.np
  have hR := S.R_nonneg
  have hk := S.k_pos
  have hT := S.Tk_le
  have hD := S.D_le_third
  have hηU' := S.ηU_le
  have r0 := S.left
  have r1 := S.right
  have z0 : pt z D 0 = z := by simp [pt]
  have htj2 := htj.2
  rw [pt_succ] at htj2
  have hkj : k ≤ j := by
    by_contra! h
    have := S.pt_le h
    rw [S.pt_unit, pt_succ] at this; linarith
  rcases lt_or_ge t (z+2*U) with hc | hc
  · have h1 := opt_leP θ f X z D (show 0 < j by omega)
    have h2 := S.cost_short hj.le (by simp) (by omega : 0+k ≤ j) z0.ge
      (show pt z D j ≤ z+3*U by linarith [htj.1]) (by rw [z0]; linarith [htj.1])
    have p2 := mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
      (show z ≤ t by linarith))
    rw [opt_zero] at h1
    linarith
  · have hkj2 : k + k ≤ j := by
      by_contra! h
      have h1 := S.pt_le h
      have h2 : pt z D (k+k) = z + 2*U := by rw [S.unit]; unfold pt; push_cast; ring
      rw [h2, pt_succ] at h1; linarith
    have h1 := opt_leP θ f X z D hk
    have h2 := opt_leP θ f X z D (show k < j by omega)
    have h3 := S.cost_short (by omega : k ≤ T*k) (by simp) (by omega : 0+k ≤ k) z0.ge
      (show pt z D k ≤ z+3*U by rw [S.pt_unit]; linarith) (by rw [z0, S.pt_unit]; linarith)
    have h4 := S.cost_flat hj.le (by simp) hkj2
      (by rw [S.pt_unit]; exact fun x hx => hno x ⟨hx.1, hx.2.trans_le htj.1⟩)
    have h5 := sqErr_mono (X := X) S.dens.cont S.part r0 (S.le_pt k)
      (S.pt_le hkj) htj.1 (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5 hn.le
    rw [opt_zero] at h1
    linarith

/-- **No knots** at distance one unit or more from the ends. -/
theorem no_knotsP (hno : ∀ x ∈ Icc (z+U) (z+T*U-U), ¬ SharpRisk.IsKnot B x) :
    SharpRisk.opt (cellP θ f X z D) (T*k) ≤ n*sqErr f X B z (z+T*U) + 9*n*U^2*en g z (z+3*U) +
      9*n*U^2*en g (z+T*U-3*U) (z+T*U) + R + 3*θ := by
  have hU := S.U_pos
  have hn := S.np
  have hR := S.R_nonneg
  have hk := S.k_pos
  have hT := S.Tk_le
  have z0 : pt z D 0 = z := by simp [pt]
  have h1 := opt_leP θ f X z D hk
  have h2 := opt_leP θ f X z D (show k < T*k-k by omega)
  have h3 := opt_leP θ f X z D (show T*k-k < T*k by omega)
  have c1 := S.cost_short (by omega : k ≤ T*k) (by simp) (by omega : 0+k ≤ k) z0.ge
    (show pt z D k ≤ z+3*U by rw [S.pt_unit]; linarith) (by rw [z0, S.pt_unit]; linarith)
  have c2 := S.cost_flat (by omega : T*k-k ≤ T*k) (by simp) (by omega : k+k ≤ T*k-k)
    (by rw [S.pt_unit, S.pt_last]; exact fun x hx => hno x ⟨hx.1.le, hx.2.le⟩)
  have c3 := S.cost_short le_rfl (by simp) (by omega : T*k-k+k ≤ T*k)
    (show z+T*U-3*U ≤ pt z D (T*k-k) by rw [S.pt_last]; linarith) S.pt_end.le
    (by rw [S.pt_end, S.pt_last]; linarith)
  have h5 := sqErr_mono (X := X) S.dens.cont S.part S.left (S.le_pt k)
    (S.pt_le (by omega : k ≤ T*k-k)) (S.pt_le_end (by omega : T*k-k ≤ T*k)) S.right
  have h6 := mul_le_mul_of_nonneg_left h5 hn.le
  rw [opt_zero] at h1
  linarith

end
end OracleCount.Budget
