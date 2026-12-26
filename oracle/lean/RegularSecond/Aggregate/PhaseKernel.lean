module

public import RegularSecond.Aggregate.PhaseCompare

/-! # The diagonal correction at arbitrary origins -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

namespace Phases

variable {δ h c : ℝ} {k : ℝ → ℝ → ℝ} {n m : ℕ}

/-- The kernel contribution left after bin averaging. -/
def diff (k : ℝ → ℝ → ℝ) (h b x y : ℝ) :=
  k x y - avg (fun z => k z y) h b x

theorem diff_le (K : Ker univ δ k) (hd : 0 < δ) (hh : 0 < h) (b x y : ℝ) :
    |diff k h b x y| ≤ 7 * h / δ ^ 2 := by
  have he := H1.sq (K.spl y)
  have : IsFiniteMeasure (volume.restrict (cell h b (bin h b x))) :=
    ⟨by simpa using (volume_cell_ne_top (h := h) (a := b) (bin h b x)).lt_top⟩
  have hi : IntegrableOn (fun z => k z y) (cell h b (bin h b x)) :=
    (he.restrict _).integrable one_le_two
  have eq : diff k h b x y =
      (∫ z in cell h b (bin h b x), (k x y - k z y)) / h := by
    rw [integral_sub (integrableOn_const (volume_cell_ne_top _)) hi,
      setIntegral_const_cell hh, diff, avg, mass]
    field_simp
  rw [eq, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  have ht := norm_setIntegral_le_of_norm_le_const (volume_cell_ne_top (h := h) (a := b)
    (bin h b x)).lt_top (f := fun z => k x y - k z y) (C := 7 * h / δ ^ 2) fun z hz => by
      rw [Real.norm_eq_abs]
      refine (K.lip (Or.inl rfl) hd (mem_univ x) (mem_univ z) y).trans ?_
      rw [mul_div_right_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      obtain ⟨a1,a2⟩ := (bin_eq_iff (a := b) (x := x) hh).mp rfl
      obtain ⟨b1,b2⟩ := hz
      rw [abs_le]; constructor <;> linarith
  rwa [volume_cell hh, Real.norm_eq_abs] at ht

/-- For expected regret the diagonal can be handled pointwise. This is
the same scale already absorbed by Anchored.diagonal_gap. -/
theorem diagonal_le (hc : 0 < c) (hn : 0 < n) (hm : 0 < m)
    (K : Ker univ (gap4 c n) k) (b : ℝ) (X : Fin n → ℝ) :
    |(∑ i, diff k (1/m) b (X i) (X i)) / (n:ℝ)^2| ≤ fac c n m := by
  have hd : 0 < gap4 c n := by unfold gap4; positivity
  rw [abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)^2)]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    diff_le K hd (by positivity : 0 < (1:ℝ)/m) b (X i) (X i)) (sq_nonneg _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, fac]
  exact le_of_eq (by field_simp)

end Phases
end OracleCount.RegularSecond.Aggregate
