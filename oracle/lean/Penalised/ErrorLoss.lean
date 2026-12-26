module
public import Penalised.SumBaseline
import Mathlib.Tactic

/-! For fixed fitted cuts the empirical tilt is affine, with slope equal
to the scaled integrated squared loss on the complete blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {n k : ℕ}

def blockISE (f : ℝ → ℝ) (X : Fin n → ℝ) (x : Fin k → ℝ) (w : ℝ)
    (l : Fin k → List Bin) :=
  ∑ i, total (fun e => binLossOf f X (x i+w*e.1) (x i+w*e.2)) (l i)

def fittedSum (f : ℝ → ℝ) (X : Fin n → ℝ) (x : Fin k → ℝ) (w p q : ℝ)
    (l : Fin k → List Bin) :=
  w * ∑ i, total (empiricalBlockCost f X (x i) w (f (x i)) p q) (l i)

theorem fittedSum_tilt (f : ℝ → ℝ) (X : Fin n → ℝ) (x : Fin k → ℝ) (w p q : ℝ)
    (l : Fin k → List Bin) :
    fittedSum f X x w p q l = fittedSum f X x w p 0 l + q*n*w*blockISE f X x w l := by
  unfold fittedSum blockISE
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  induction l i with
  | nil => simp [total]
  | cons e t ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    simp only [empiricalBlockCost,binLossOf] at ih ⊢
    linear_combination ih

private theorem loss_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (x : ℝ)
    {w a b : ℝ} {l : List Bin} (hw : 0 < w) (hl : Tiles a b l) :
    0 ≤ total (fun e => binLossOf f X (x+w*e.1) (x+w*e.2)) l := by
  induction hl with
  | nil => simp [total]
  | @cons a b c t hab _ ih =>
    simp only [total,List.map_cons,List.sum_cons]
    refine add_nonneg ?_ ih
    exact intervalIntegral.integral_nonneg_of_forall
      (show x+w*a ≤ x+w*b by
        have : a ≤ b := by linarith
        gcongr) (fun _ => sq_nonneg _)

theorem blockISE_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (x : Fin k → ℝ)
    {w : ℝ} {J : ℕ} {l : Fin k → List Bin} (hw : 0 < w) (hl : ∀ i, Tiles 0 J (l i)) :
    0 ≤ blockISE f X x w l :=
  Finset.sum_nonneg fun i _ => loss_nonneg f X _ hw (hl i)

end OracleCount.Penalised.Local
