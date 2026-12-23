module

public import LineRisk.Couple
public import SharpRisk.Compare
public import SharpRisk.BlockLimit

/-! # Quantities of a rescaled copy

How count errors, bin losses, chains and energies change under y ↦ o + W y. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open SharpRisk
variable {f φ γ : ℝ → ℝ} {o W s t l r : ℝ} {n : ℕ} {X Y : Fin n → ℝ}

theorem copy_massErr (h : Copy f φ X Y o W s t) (hf : Continuous f) (hφ : Continuous φ)
    (hl : s ≤ l) (hlr : l ≤ r) (hr : r ≤ t) :
    massErr φ Y l r = massErr f X (o+W*l) (o+W*r) := by
  rw [massErr, massErr, h.mass l r hl hlr hr, prim_sub hf, prim_sub hφ, ← copy_integral,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hlr] at hy
  exact h.dens y ⟨hl.trans hy.1, hy.2.trans hr⟩

/-- Energies scale with W³. -/
theorem copy_en (hγ : ∀ y ∈ Ioo (1/8:ℝ) (7/8), γ y = W^2*deriv f (o+W*y))
    (hl : 1/8 < l) (hlr : l ≤ r) (hr : r < 7/8) :
    en γ l r = W^3 * en (deriv f) (o+W*l) (o+W*r) := by
  rw [en, en, ← copy_integral, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hlr] at hy
  rw [hγ y ⟨hl.trans_le hy.1, hy.2.trans_lt hr⟩]
  ring

theorem pt_mono (z : ℝ) {D : ℝ} (hD : 0 ≤ D) : Monotone (pt z D) := fun i j h => by
  have : (i:ℝ) ≤ j := by exact_mod_cast h
  unfold pt; gcongr

theorem pt_strict (z : ℝ) {D : ℝ} (hD : 0 < D) : StrictMono (pt z D) := fun i j h => by
  have : (i:ℝ) < j := by exact_mod_cast h
  unfold pt; gcongr

/-- Chains of cells scale with W. -/
theorem copy_opt (h : Copy f φ X Y o W s t) {z D : ℝ} (hD : 0 < D) {m : ℕ} (hz : s ≤ z)
    (hm : pt z D m ≤ t) :
    opt (cellCost φ Y z D) m = W * opt (cellCost f X (o+W*z) (W*D)) m := by
  rw [← opt_smul _ h.hW.le]
  refine opt_congr fun i j hij hj => ?_
  have h1 : s ≤ pt z D i := hz.trans (by unfold pt; nlinarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
  have h2 : pt z D j ≤ t := (pt_mono z hD.le hj).trans hm
  have h3 (i : ℕ) : o+W*pt z D i = pt (o+W*z) (W*D) i := by unfold pt; ring
  rw [cellCost, cellCost, h.bin h1 (pt_strict z hD hij) h2, h3, h3]
  ring

end OracleCount.LineRisk
