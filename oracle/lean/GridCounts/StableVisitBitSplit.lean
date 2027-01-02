module
public import GridCounts.StableVisitFlipMoment
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! # Splitting a family of masks according to one bit

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two slices need not have equal size. An empty slice has zero
weight, and the average over it is zero.
-/

open Real Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitSlice {ι : Type*} [Fintype ι] (A : Finset (Option ι → Bool)) (b : Bool) :
    Finset (ι → Bool) :=
  univ.filter fun f => (Equiv.piOptionEquivProd (β:=fun _ : Option ι => Bool)).symm (b,f) ∈ A

def visitAvg {α : Type*} (A : Finset α) (F : α → ℝ) := (∑ f ∈ A, F f) / (A.card:ℝ)

theorem visit_slice_sum {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (A : Finset (Option ι → Bool)) (F : (Option ι → Bool) → α) :
    let E := (Equiv.piOptionEquivProd (β:=fun _ : Option ι => Bool)).symm
    ∑ f ∈ A, F f = (∑ f ∈ visitSlice A true, F (E (true,f))) +
      ∑ f ∈ visitSlice A false, F (E (false,f)) := by
  intro E
  have h := E.sum_comp (fun f => if f ∈ A then F f else 0)
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_filter,← sum_filter,← sum_filter] at h
  simpa only [filter_mem_eq_inter,univ_inter,visitSlice] using h.symm

theorem visit_slice_card {ι : Type*} [Fintype ι] (A : Finset (Option ι → Bool)) :
    (visitSlice A true).card + (visitSlice A false).card = A.card := by
  simpa using (visit_slice_sum A (fun _ => (1:ℕ))).symm

private theorem visitAvg_weight {α : Type*} (A : Finset α) (F : α → ℝ) (t : ℝ) :
    (A.card:ℝ)/t * visitAvg A F = (∑ f ∈ A, F f) / t := by
  rcases A.eq_empty_or_nonempty with rfl|h
  · simp
  have hc : (A.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  rw [visitAvg,div_mul_eq_mul_div,mul_div_cancel₀ _ hc]

theorem visit_slice_avg {ι : Type*} [Fintype ι] {A : Finset (Option ι → Bool)}
    (ha : A.Nonempty) (F : (Option ι → Bool) → ℝ) :
    let p := ((visitSlice A true).card:ℝ)/A.card
    let E := (Equiv.piOptionEquivProd (β:=fun _ : Option ι => Bool)).symm
    visitAvg A F = p*visitAvg (visitSlice A true) (fun f => F (E (true,f))) +
      (1-p)*visitAvg (visitSlice A false) (fun f => F (E (false,f))) := by
  intro p E
  have h : (A.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ha).ne'
  have hp : 1-p = ((visitSlice A false).card:ℝ)/A.card := by
    have hc : ((visitSlice A true).card:ℝ) + (visitSlice A false).card = A.card := by
      exact_mod_cast visit_slice_card A
    unfold p
    rw [← div_self h,← sub_div,sub_eq_iff_eq_add.mpr (by linarith only [hc])]
  rw [hp]
  unfold p
  rw [visitAvg_weight,visitAvg_weight,← add_div,visitAvg,visit_slice_sum A F]

theorem visitAvg_sq {α : Type*} (A : Finset α) (F : α → ℝ) :
    (visitAvg A F)^2 ≤ visitAvg A (fun f => (F f)^2) := by
  have h := sq_sum_le_card_mul_sum_sq (s:=A) (f:=F)
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp [visitAvg]
  have hc : (A.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ha).ne'
  rw [visitAvg,div_pow,visitAvg]
  exact (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq (by field_simp)

end OracleCount.GridCone
