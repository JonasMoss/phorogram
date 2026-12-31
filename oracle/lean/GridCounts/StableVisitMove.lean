module
public import GridCounts.StableVisitDensity
import Mathlib.Tactic

/-! # Moving a bounded collection of lattice heights

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Pay only for the increments touching a moved site. The two changes
on a shared increment combine before comparing Gaussian densities.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


def visitMove {k : ℕ} (v : Fin k → ℝ) (z : ℕ → ℝ) (i : Fin k) :=
  v i + (z (i.val+1) - z i.val)

def visitTouched (k : ℕ) (I : Finset ℕ) :=
  (univ : Finset (Fin k)).filter fun i => i.val ∈ I ∨ i.val+1 ∈ I

theorem visitTouched_card (k : ℕ) (I : Finset ℕ) : (visitTouched k I).card ≤ 2*I.card := by
  rw [← card_image_of_injective _ (Fin.val_injective (n:=k))]
  have hs : (visitTouched k I).image Fin.val ⊆ I ∪ I.image (·-1) := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    rcases (mem_filter.mp hn).2 with h|h
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_image.mpr ⟨_,h,Nat.add_sub_cancel _ _⟩)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))

private theorem visit_move_one {u x z κ H : ℝ} (hu : 0 < u)
    (hx : |x| ≤ H*√u) (hz : |z| ≤ 2*(κ*√u)) :
    -(x^2)/(2*u) - (-(x+z)^2)/(2*u) ≤ 2*κ*H+2*κ^2 := by
  have h₁ := mul_le_mul hx hz (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [← abs_mul] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at h₂
  rw [← sub_div,div_le_iff₀ (by positivity)]
  linear_combination 2*((le_abs_self _).trans h₁) + h₂ + (4*κ*H+4*κ^2)*Real.sq_sqrt hu.le

theorem visit_move_density {k : ℕ} {u κ H K : ℝ} (hu : 0 < u)
    (hκ : 0 ≤ κ) (hH : 0 ≤ H) (v : Fin k → ℝ) (z : ℕ → ℝ)
    {I : Finset ℕ} (hI : (I.card:ℝ) ≤ K) (hzero : ∀ i ∉ I, z i = 0)
    (hz : ∀ i ∈ I, |z i| ≤ κ*√u) (hv : ∀ i ∈ visitTouched k I, |v i| ≤ H*√u) :
    normalDensity 0 (fun _ => u.toNNReal) v ≤
      exp (4*K*κ*(H+κ)) * normalDensity 0 (fun _ => u.toNNReal) (visitMove v z) := by
  let f (w : Fin k → ℝ) (i : Fin k) := -(w i)^2/(2*u)
  have hb (i : ℕ) : |z i| ≤ κ*√u := by
    by_cases hi : i ∈ I
    · exact hz i hi
    rw [hzero i hi,abs_zero]
    positivity
  have hsum : ∑ i, f v i ≤ 4*K*κ*(H+κ) + ∑ i, f (visitMove v z) i := by
    rw [← sub_le_iff_le_add,← sum_sub_distrib,← sum_subset (subset_univ (visitTouched k I))]
    · refine (sum_le_sum (g:=fun _ => 2*κ*H+2*κ^2) ?_).trans ?_
      · intro i hi
        refine visit_move_one hu (hv i hi) ?_
        exact (abs_sub ..).trans ((add_le_add (hb _) (hb _)).trans_eq (two_mul _).symm)
      rw [sum_const,nsmul_eq_mul]
      have hcard : ((visitTouched k I).card:ℝ) ≤ 2*K := by
        have hc := Nat.cast_le (α:=ℝ) |>.mpr (visitTouched_card k I)
        push_cast at hc
        linarith only [hc,hI]
      exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2*κ*H+2*κ^2)).trans_eq (by ring)
    intro i _ hi
    simp only [visitTouched,mem_filter,mem_univ,true_and,not_or] at hi
    simp [f,visitMove,hzero i.val hi.1,hzero _ hi.2]
  unfold normalDensity gaussianPDFReal
  simp only [Pi.zero_apply,sub_zero,Real.coe_toNNReal _ hu.le]
  rw [prod_mul_distrib,prod_mul_distrib,← Real.exp_sum,← Real.exp_sum,
    mul_left_comm (exp (4*K*κ*(H+κ))),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hsum)
    (prod_nonneg fun t _ => inv_nonneg.mpr (sqrt_nonneg _))

end OracleCount.GridCone
