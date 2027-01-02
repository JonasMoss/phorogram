module
public import GridCounts.GaussGrid
public import GridCounts.GaussPath
public import GridCounts.GaussProductTV
import Mathlib.Tactic

/-! # Summing the Gaussian comparison on a window

For oracle/notes/ratio-one-general.md §5, Step 2, (5.2). The error in
the variance is paid once per cell. The drift error is paid per unit
of rescaled length.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {l r T Λ x R m D : ℝ} {t : Fin (k+1) → Icc l r}
  {f : ℝ → ℝ} {L : ℝ≥0}

/-- The two contributions to (5.2), with u the absolute slope error. -/
def gaussError (m D L R T Λ u : ℝ) :=
  4 * √R * (D*R/m) * (√Λ/T) + 4 * √(R*(R^2/m)) * (u + L*(R/T))

private theorem sum_error {u : ℝ} (hm : 0 < m) (hd : 0 ≤ D)
    (hu : 0 ≤ u) (hR : 0 ≤ R) (ht : WindowGrid T Λ x R t) (L : ℝ≥0) :
    √(8 * ((k:ℝ) * ((D*R/(m*T))^2 + 1/Λ * (R^2/m * (u + L*(R/T))^2)))) ≤
      gaussError m D L R T Λ u := by
  have hT := ht.time
  have hΛ := ht.mesh
  let a := 4 * √R * (D*R/m) * (√Λ/T)
  let b := 4 * √(R*(R^2/m)) * (u + L*(R/T))
  change _ ≤ a + b
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg ha hb, ?_⟩
  calc
    _ ≤ 8 * (2*R*Λ * ((D*R/(m*T))^2 + 1/Λ * (R^2/m * (u + L*(R/T))^2))) := by
      gcongr
      exact ht.size
    _ = a^2 + b^2 := by
      unfold a b
      simp only [mul_pow,div_pow,Real.sq_sqrt hΛ.le,Real.sq_sqrt hR,
        Real.sq_sqrt (show 0 ≤ R*(R^2/m) by positivity)]
      field_simp
      ring
    _ ≤ _ := by linarith only [mul_nonneg ha hb]

/-- Reference increments have variance f(x)/Λ. -/
def refVariance (k : ℕ) (f : ℝ → ℝ) (x Λ : ℝ) (_ : Fin k) := (f x/Λ).toNNReal

theorem gauss_increment_tv (hf : H1Density f) (hm : 0 < m) (hmin : ∀ z ∈ Icc (0:ℝ) 1, m ≤ f z)
    (hd : BoundedSlope 0 1 D f)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hx : x ∈ Ioo (0:ℝ) 1) (hR : 0 ≤ R) (ht : WindowGrid T Λ x R t)
    (s : ℝ) {E : Set (Fin k → ℝ)} (he : MeasurableSet E) :
    |(normalProduct (gridDrift f T x s t) (gridVariance f T t)).real E -
      (normalProduct 0 (refVariance k f x Λ)).real E| ≤
        gaussError m D L R T Λ |s - deriv f x| := by
  have hfx := hm.trans_le (hmin x (Ioo_subset_Icc_self hx))
  have hw : 0 < f x/Λ := div_pos hfx ht.mesh
  have hc (i : Fin k) := gauss_cell_bound hf hm hmin hd hl hx ht.time hR
    (ht.left.trans (t i.castSucc).property.1)
    (show (t i.castSucc).val < (t i.succ).val from ht.increasing Fin.castSucc_lt_succ)
    ((t i.succ).property.2.trans ht.right)
    (ht.lower.trans (t i.castSucc).property.1) ((t i.succ).property.2.trans ht.upper) s
  have hv (i : Fin k) : 0 < gridVariance f T t i := Real.toNNReal_pos.mpr (hc i).1
  have hw' (i : Fin k) : 0 < refVariance k f x Λ i := Real.toNNReal_pos.mpr hw
  refine (normalProduct_tv (gridDrift f T x s t) hv hw' he).trans (le_trans ?_
    (sum_error hm hd.nonneg (abs_nonneg _) hR ht L))
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  conv_rhs => rw [← nsmul_eq_mul, ← Fintype.card_fin k, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hpos,hvar,hshift⟩ := hc i
  have heq : 1/Λ * f x = f x/Λ := by ring
  rw [ht.step i,heq] at hvar hshift
  unfold gridVariance gridDrift refVariance
  rw [Real.coe_toNNReal _ hpos.le, Real.coe_toNNReal _ hw.le]
  exact add_le_add ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hvar 2)) hshift

end OracleCount.GridCone
