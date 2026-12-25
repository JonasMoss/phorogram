module

public import RegularSecond.Shared.Risk
public import RegularSecond.Sharp.Decouple

/-! # Choosing the phase of each bump

`shiftK` is the change of the bin indicator on S when the phase moves by one half. `swing` is the
resulting change of the loss. If all grids of a family look, on each S j, like the base grid or its
half shift, then the best of them gains the negative parts of all swings. -/

open MeasureTheory Set
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- One if x and y share a bin. -/
def eqb (h a x y : ℝ) : ℝ := if bin h a x = bin h a y then 1 else 0

def ind (S : Set ℝ) : ℝ → ℝ := S.indicator fun _ => 1

def shiftK (S : Set ℝ) (h a x y : ℝ) : ℝ :=
  ind S x * ind S y * (eqb h (a - h / 2) x y - eqb h a x y)

def shiftL (f : ℝ → ℝ) (S : Set ℝ) (h a x : ℝ) : ℝ := ∫ y, f y * shiftK S h a x y

/-- The change of the loss when the grid moves by half a bin on S only. -/
def swing (f : ℝ → ℝ) (S : Set ℝ) (h a : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  quad (1 / (n ^ 2 * h)) (shiftK S h a) (fun x => 2 / (n * h) * shiftL f S h a x) X

variable {f f' : ℝ → ℝ} {h a : ℝ} {S : Set ℝ} {n : ℕ}

theorem eqb_comm (h a x y : ℝ) : eqb h a x y = eqb h a y x := by simp only [eqb, eq_comm]

theorem eqb_nonneg (h a x y : ℝ) : 0 ≤ eqb h a x y := by rw [eqb]; split <;> norm_num

theorem eqb_le (h a x y : ℝ) : eqb h a x y ≤ 1 := by rw [eqb]; split <;> norm_num

theorem measurable_eqb (h a : ℝ) : Measurable fun p : ℝ × ℝ => eqb h a p.1 p.2 :=
  Measurable.ite (measurableSet_eq_fun ((measurable_bin h a).comp measurable_fst)
    ((measurable_bin h a).comp measurable_snd)) measurable_const measurable_const

theorem measurable_eqb' (h a x : ℝ) : Measurable fun y => eqb h a x y :=
  (measurable_eqb h a).comp (measurable_const.prodMk measurable_id)

theorem mass_bin (hh : 0 < h) (x : ℝ) : mass f h a (bin h a x) = ∫ y, f y * eqb h a x y := by
  rw [mass, ← integral_indicator (measurableSet_cell h a _)]
  congr 1; ext y
  by_cases hy : bin h a y = bin h a x
  · rw [indicator_of_mem ((bin_eq_iff hh).mp hy), eqb, ite_eq_left hy.symm, mul_one]
  · rw [indicator_of_notMem (fun h' => hy ((bin_eq_iff hh).mpr h')), eqb,
      ite_eq_right (Ne.symm hy), mul_zero]

theorem ind_nonneg (S : Set ℝ) (x : ℝ) : 0 ≤ ind S x := indicator_nonneg (fun _ _ => zero_le_one) _

theorem ind_le (S : Set ℝ) (x : ℝ) : ind S x ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) _

theorem shiftK_bdd (S : Set ℝ) (h a x y : ℝ) : |shiftK S h a x y| ≤ 1 := by
  have h1 := eqb_nonneg h a x y
  have h2 := eqb_le h a x y
  have h3 := eqb_nonneg h (a - h / 2) x y
  have h4 := eqb_le h (a - h / 2) x y
  rw [shiftK, abs_mul, abs_of_nonneg (mul_nonneg (ind_nonneg S x) (ind_nonneg S y))]
  have h5 : ind S x * ind S y ≤ 1 := by
    nlinarith [ind_le S x, ind_nonneg S y, ind_le S y, ind_nonneg S x]
  have h6 : |eqb h (a - h / 2) x y - eqb h a x y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [mul_nonneg (ind_nonneg S x) (ind_nonneg S y), abs_nonneg (eqb h (a - h / 2) x y -
    eqb h a x y)]

theorem shiftK_comm (S : Set ℝ) (h a x y : ℝ) : shiftK S h a x y = shiftK S h a y x := by
  rw [shiftK, shiftK, eqb_comm h a, eqb_comm h (a - h / 2), mul_comm (ind S x)]

theorem measurable_shiftK (hS : MeasurableSet S) (h a : ℝ) :
    Measurable fun p : ℝ × ℝ => shiftK S h a p.1 p.2 :=
  (((measurable_const.indicator hS).comp measurable_fst).mul
    ((measurable_const.indicator hS).comp measurable_snd)).mul
    ((measurable_eqb h (a - h / 2)).sub (measurable_eqb h a))

theorem integrable_mul_bdd (hf : Integrable f) {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x, |g x| ≤ B) : Integrable fun x => f x * g x :=
  hf.mul_bdd (c := B) hg.aestronglyMeasurable (.of_forall hB)

theorem measurable_shiftK' (hS : MeasurableSet S) (h a x : ℝ) :
    Measurable fun y => shiftK S h a x y :=
  (measurable_shiftK hS h a).comp (measurable_const.prodMk measurable_id)

theorem shiftL_bdd (hf : Density f f') (S : Set ℝ) (h a x : ℝ) : |shiftL f S h a x| ≤ 1 := by
  rw [← hf.mass]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) hf.integrable (.of_forall fun y => ?_))
  simp only [abs_mul, abs_of_nonneg (hf.nonneg y)]
  exact mul_le_of_le_one_right (hf.nonneg y) (shiftK_bdd _ _ _ _ _)

theorem measurable_shiftL (hf : Measurable f) (hS : MeasurableSet S) (h a : ℝ) :
    Measurable (shiftL f S h a) := by
  have : StronglyMeasurable fun p : ℝ × ℝ => f p.2 * shiftK S h a p.1 p.2 :=
    ((hf.comp measurable_snd).mul (measurable_shiftK hS h a)).stronglyMeasurable
  exact this.integral_prod_right.measurable

/-- The loss as a quadratic form. -/
theorem loss_quad (hh : 0 < h) (hf : MemLp f 2 volume) (X : Fin n → ℝ) :
    loss f h a X = (∫ x, f x ^ 2) + quad (1 / (n ^ 2 * h)) (eqb h a)
      (fun x => 2 / (n * h) * ∫ y, f y * eqb h a x y) X := by
  have h1 (i k : Fin n) : (if bin h a (X k) = bin h a (X i) then (1:ℝ) else 0) =
      eqb h a (X i) (X k) := by simp only [eqb, eq_comm]
  rw [loss_eq_sum hh hf, quad]
  simp only [mass_bin hh, h1]
  rw [← Finset.mul_sum (s := (Finset.univ : Finset (Fin n))) (a := 2 / ((n:ℝ) * h))]
  ring

/-- The kernel of a mixed grid. -/
def mixK (S : ℕ → Set ℝ) (F : Finset ℕ) (h a x y : ℝ) : ℝ :=
  eqb h a x y + ∑ j ∈ F, shiftK (S j) h a x y

theorem base_add_swing (hh : 0 < h) (hf : Density f f') {S : ℕ → Set ℝ}
    (hS : ∀ j, MeasurableSet (S j)) (F : Finset ℕ) (X : Fin n → ℝ) :
    loss f h a X + ∑ j ∈ F, swing f (S j) h a X = (∫ x, f x ^ 2) +
      quad (1 / (n ^ 2 * h)) (mixK S F h a)
        (fun x => 2 / (n * h) * ∫ y, f y * mixK S F h a x y) X := by
  have h1 (x : ℝ) : ∫ y, f y * mixK S F h a x y =
      (∫ y, f y * eqb h a x y) + ∑ j ∈ F, shiftL f (S j) h a x := by
    simp only [mixK, mul_add, Finset.mul_sum, shiftL]
    have i1 : Integrable fun y => f y * eqb h a x y :=
      integrable_mul_bdd hf.integrable (measurable_eqb' h a x) (B := 1) fun y => by
        rw [abs_of_nonneg (eqb_nonneg _ _ _ _)]; exact eqb_le _ _ _ _
    have i2 (j : ℕ) : Integrable fun y => f y * shiftK (S j) h a x y :=
      integrable_mul_bdd hf.integrable (measurable_shiftK' (hS j) h a x)
        fun y => shiftK_bdd _ _ _ _ _
    rw [integral_add i1 (integrable_finsetSum _ fun j _ => i2 j),
      integral_finsetSum _ fun j _ => i2 j]
  rw [loss_quad hh hf.sq]
  simp only [swing, quad, h1]
  simp only [mixK, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]
  have h2 : ∑ x : Fin n, ∑ i ∈ F, 2 / (n * h) * shiftL f (S i) h a (X x) =
      ∑ i ∈ F, ∑ x : Fin n, 2 / (n * h) * shiftL f (S i) h a (X x) := Finset.sum_comm
  have h3 : ∑ x : Fin n, ∑ x1 : Fin n, ∑ i ∈ F, 1 / (n ^ 2 * h) * shiftK (S i) h a (X x) (X x1) =
      ∑ i ∈ F, ∑ x : Fin n, ∑ x1 : Fin n, 1 / (n ^ 2 * h) * shiftK (S i) h a (X x) (X x1) := by
    rw [Finset.sum_comm (s := F)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [h2, h3]
  ring

end OracleCount.RegularSecond
