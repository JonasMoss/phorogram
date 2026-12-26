module

public import RegularSecond.LineFormula.Atoms

/-! # Counts on disjoint sets: the effect of one observation -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ} {J : Finset ℤ} {S : ℤ → Set ℝ}

open Classical in
/-- The centred count of a set. -/
def dev (ν : Measure ℝ) (S : Set ℝ) (X : Fin n → ℝ) : ℝ :=
  (∑ i, if X i ∈ S then (1:ℝ) else 0) - n * ν.real S

/-- One observation, centred. -/
def xi (ν : Measure ℝ) (S : Set ℝ) (x : ℝ) : ℝ := S.indicator 1 x - ν.real S

/-- The sum of the squares, centred. -/
def sq2 (ν : Measure ℝ) (J : Finset ℤ) (S : ℤ → Set ℝ) (X : Fin n → ℝ) : ℝ :=
  ∑ j ∈ J, (dev ν (S j) X ^ 2 - n * ν.real (S j) * (1 - ν.real (S j)))

omit [IsProbabilityMeasure ν] in
theorem dev_succ (T : Set ℝ) (X : Fin (n + 1) → ℝ) :
    dev ν T X = dev ν T (fun i => X i.succ) + xi ν T (X 0) := by
  classical
  simp only [dev, xi, Fin.sum_univ_succ, indicator_apply, Pi.one_apply]
  push_cast; ring

omit [IsProbabilityMeasure ν] in
theorem measurable_dev {T : Set ℝ} (hT : MeasurableSet T) :
    Measurable fun X : Fin n → ℝ => dev ν T X := by
  classical
  refine (Finset.measurable_sum _ fun i _ => ?_).sub_const _
  exact Measurable.ite (hT.preimage (measurable_pi_apply i)) measurable_const measurable_const

theorem dev_abs_le (T : Set ℝ) (X : Fin n → ℝ) : |dev ν T X| ≤ n := by
  classical
  have h1 : 0 ≤ ∑ i, if X i ∈ T then (1:ℝ) else 0 := Finset.sum_nonneg fun _ _ => by positivity
  have h2 : (∑ i, if X i ∈ T then (1:ℝ) else 0) ≤ n := by
    calc _ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = n := by simp
  have h3 : 0 ≤ ν.real T := measureReal_nonneg
  have h4 : ν.real T ≤ 1 := measureReal_le_one
  have h5 : (0:ℝ) ≤ n := n.cast_nonneg
  rw [abs_le, dev]; constructor <;> nlinarith

omit [IsProbabilityMeasure ν] in
theorem measurable_xi {T : Set ℝ} (hT : MeasurableSet T) : Measurable (xi ν T) :=
  (measurable_one.indicator hT).sub_const _

/-- Bounded measurable functions are integrable. -/
theorem int_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : Measurable g) (C : ℝ) (h : ∀ x, |g x| ≤ C) : Integrable g μ :=
  .of_bound hg.aestronglyMeasurable C (.of_forall h)

omit [IsProbabilityMeasure ν] in
theorem ind_int {T : Set ℝ} (hT : MeasurableSet T) : ∫ x, T.indicator (1 : ℝ → ℝ) x ∂ν = ν.real T := by
  rw [integral_indicator_one hT]

theorem ind_integrable {T : Set ℝ} (hT : MeasurableSet T) :
    Integrable (T.indicator (1 : ℝ → ℝ)) ν :=
  (integrable_const (1:ℝ)).indicator hT

theorem xi_mean {T : Set ℝ} (hT : MeasurableSet T) : ∫ x, xi ν T x ∂ν = 0 := by
  unfold xi
  rw [integral_sub (ind_integrable hT) (integrable_const _), ind_int hT]; simp

/-- Centring decreases the second moment. -/
theorem center_sq {g : ℝ → ℝ} (hg : Integrable g ν) (hg2 : Integrable (fun x => g x ^ 2) ν) :
    ∫ x, (g x - ∫ y, g y ∂ν) ^ 2 ∂ν ≤ ∫ x, g x ^ 2 ∂ν := by
  set m := ∫ y, g y ∂ν with hm
  have e : ∫ x, (g x - m) ^ 2 ∂ν = (∫ x, g x ^ 2 ∂ν) - m ^ 2 := by
    have : ∀ x, (g x - m) ^ 2 = g x ^ 2 - 2 * m * g x + m ^ 2 := fun x => by ring
    simp_rw [this]
    have i1 := hg.const_mul (2 * m)
    have i2 : Integrable (fun x => g x ^ 2 - 2 * m * g x) ν := hg2.sub i1
    rw [integral_add i2 (integrable_const _), integral_sub hg2 i1, integral_const_mul, ← hm]
    simp; ring
  rw [e]; linarith [sq_nonneg m]

section disjoint
variable (hS : ∀ j, MeasurableSet (S j)) (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
include hd

omit [IsProbabilityMeasure ν] in
/-- At most one of the sets contains a point. -/
theorem ind_sum_sq (b : ℤ → ℝ) (x : ℝ) : (∑ j ∈ J, b j * (S j).indicator 1 x) ^ 2 =
    ∑ j ∈ J, b j ^ 2 * (S j).indicator 1 x := by
  by_cases h : ∃ j ∈ J, x ∈ S j
  · obtain ⟨j, hj, hx⟩ := h
    have h0 : ∀ i ∈ J, i ≠ j → x ∉ S i := fun i hi hij hx' =>
      Set.disjoint_left.mp (hd i hi j hj hij) hx' hx
    rw [Finset.sum_eq_single_of_mem j hj fun i hi hij => by simp [h0 i hi hij],
      Finset.sum_eq_single_of_mem j hj fun i hi hij => by simp [h0 i hi hij]]
    simp [hx]
  · push Not at h
    rw [Finset.sum_eq_zero fun j hj => by simp [h j hj],
      Finset.sum_eq_zero fun j hj => by simp [h j hj]]
    simp

include hS

theorem mass_sum_le : ∑ j ∈ J, ν.real (S j) ≤ 1 := by
  rw [← measureReal_biUnion_finset (fun i hi j hj hij => hd i hi j hj hij) fun j _ => hS j]
  exact measureReal_le_one

/-- One linear combination. -/
theorem lin_sq (b : ℤ → ℝ) : ∫ x, (∑ j ∈ J, b j * xi ν (S j) x) ^ 2 ∂ν ≤
    ∑ j ∈ J, b j ^ 2 * ν.real (S j) := by
  let g (x : ℝ) := ∑ j ∈ J, b j * (S j).indicator (1 : ℝ → ℝ) x
  have i0 (b : ℤ → ℝ) : Integrable (fun x => ∑ j ∈ J, b j * (S j).indicator (1 : ℝ → ℝ) x) ν :=
    integrable_finsetSum _ fun j _ => (ind_integrable (hS j)).const_mul _
  have mean (b : ℤ → ℝ) : ∫ x, ∑ j ∈ J, b j * (S j).indicator (1 : ℝ → ℝ) x ∂ν =
      ∑ j ∈ J, b j * ν.real (S j) := by
    rw [integral_finsetSum _ fun j _ => (ind_integrable (hS j)).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, ind_int (hS j)]
  have e1 (x : ℝ) : g x ^ 2 = ∑ j ∈ J, b j ^ 2 * (S j).indicator 1 x := ind_sum_sq hd b x
  have h := center_sq (ν := ν) (g := g) (i0 b) (by simp_rw [e1]; exact i0 _)
  simp_rw [e1] at h
  rw [mean fun j => b j ^ 2, show ∫ y, g y ∂ν = _ from mean b] at h
  refine le_trans (le_of_eq ?_) h
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [g, xi, mul_sub, Finset.sum_sub_distrib]

theorem xi_sq_sum (x : ℝ) : ∑ j ∈ J, xi ν (S j) x ^ 2 ≤ 2 := by
  have h1 := mass_sum_le (ν := ν) hS hd
  have h2 := ind_sum_sq hd (fun _ => 1) x
  simp only [one_mul, one_pow] at h2
  have h4 : ∑ j ∈ J, (S j).indicator (1 : ℝ → ℝ) x ≤ 1 := by nlinarith
  calc _ ≤ ∑ j ∈ J, ((S j).indicator (1 : ℝ → ℝ) x + ν.real (S j)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h5 : 0 ≤ ν.real (S j) := measureReal_nonneg
        have h6 : ν.real (S j) ≤ 1 := measureReal_le_one
        by_cases h : x ∈ S j <;> simp [xi, h] <;> nlinarith
    _ ≤ 2 := by rw [Finset.sum_add_distrib]; linarith

/-- The increment by one observation. -/
theorem step (y : ℤ → ℝ) : (∫ x, ∑ j ∈ J, (2 * y j * xi ν (S j) x + xi ν (S j) x ^ 2 -
      ν.real (S j) * (1 - ν.real (S j))) ∂ν = 0) ∧
    ∫ x, (∑ j ∈ J, (2 * y j * xi ν (S j) x + xi ν (S j) x ^ 2 -
      ν.real (S j) * (1 - ν.real (S j)))) ^ 2 ∂ν ≤ 8 * ∑ j ∈ J, y j ^ 2 * ν.real (S j) + 8 := by
  have hxi (j) (x) : |xi ν (S j) x| ≤ 1 := by
    have h5 : 0 ≤ ν.real (S j) := measureReal_nonneg
    have h6 : ν.real (S j) ≤ 1 := measureReal_le_one
    by_cases h : x ∈ S j <;> simp only [xi, h, indicator_of_mem, indicator_of_notMem,
      not_false_eq_true, Pi.one_apply, abs_le] <;> constructor <;> linarith
  have i1 (j) : Integrable (xi ν (S j)) ν := int_bdd (measurable_xi (hS j)) 1 (hxi j)
  have i2 (j) : Integrable (fun x => xi ν (S j) x ^ 2) ν :=
    int_bdd ((measurable_xi (hS j)).pow_const 2) 1 fun x => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hxi j x)
  have m2 (j) : ∫ x, xi ν (S j) x ^ 2 ∂ν = ν.real (S j) * (1 - ν.real (S j)) := by
    have : ∀ x, xi ν (S j) x ^ 2 = (1 - 2 * ν.real (S j)) * (S j).indicator 1 x +
        ν.real (S j) ^ 2 := fun x => by
      by_cases h : x ∈ S j <;> simp [xi, h] ; ring
    simp_rw [this]
    rw [integral_add ((ind_integrable (hS j)).const_mul _) (integrable_const _), integral_const_mul,
      ind_int (hS j)]
    simp; ring
  constructor
  · have i3 (j) : Integrable (fun x => 2 * y j * xi ν (S j) x + xi ν (S j) x ^ 2) ν :=
      ((i1 j).const_mul _).add (i2 j)
    have i4 (j) : Integrable (fun x => 2 * y j * xi ν (S j) x + xi ν (S j) x ^ 2 -
      ν.real (S j) * (1 - ν.real (S j))) ν := (i3 j).sub (integrable_const _)
    rw [integral_finsetSum _ fun j _ => i4 j]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_sub (i3 j) (integrable_const _),
      integral_add ((i1 j).const_mul _) (i2 j), integral_const_mul, xi_mean (hS j), m2]
    simp
  let A (x : ℝ) := ∑ j ∈ J, 2 * y j * xi ν (S j) x
  let B (x : ℝ) := ∑ j ∈ J, xi ν (S j) x ^ 2
  have mA : Measurable A := Finset.measurable_sum _ fun j _ => (measurable_xi (hS j)).const_mul _
  have mB : Measurable B := Finset.measurable_sum _ fun j _ => (measurable_xi (hS j)).pow_const 2
  have bA (x) : |A x| ≤ ∑ j ∈ J, |2 * y j| := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hxi j x))
  have hB0 (x) : 0 ≤ B x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB2 (x) : B x ≤ 2 := xi_sq_sum hS hd x
  have iA : Integrable (fun x => A x ^ 2) ν := int_bdd (mA.pow_const 2) ((∑ j ∈ J, |2 * y j|) ^ 2)
    fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bA x) 2
  have iB : Integrable B ν := int_bdd mB 2 fun x => by rw [abs_of_nonneg (hB0 x)]; exact hB2 x
  have iB2 : Integrable (fun x => B x ^ 2) ν := int_bdd (mB.pow_const 2) 4 fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hB0 x, hB2 x]
  set b := ∫ x, B x ∂ν with hb
  have eb : b = ∑ j ∈ J, ν.real (S j) * (1 - ν.real (S j)) := by
    simp only [b, B]
    rw [integral_finsetSum _ fun j _ => i2 j]
    exact Finset.sum_congr rfl fun j _ => m2 j
  have iC : Integrable (fun x => (B x - b) ^ 2) ν := by
    have : ∀ x, (B x - b) ^ 2 = B x ^ 2 - 2 * b * B x + b ^ 2 := fun x => by ring
    simp_rw [this]
    exact (iB2.sub (iB.const_mul _)).add (integrable_const _)
  have h1 : ∫ x, A x ^ 2 ∂ν ≤ 4 * ∑ j ∈ J, y j ^ 2 * ν.real (S j) :=
    (lin_sq hS hd fun j => 2 * y j).trans_eq (by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring)
  have h2 : ∫ x, (B x - b) ^ 2 ∂ν ≤ 4 := (center_sq iB iB2).trans (by
    calc _ ≤ ∫ _, (4:ℝ) ∂ν := integral_mono iB2 (integrable_const _) fun x => by
          have := hB0 x; have := hB2 x; dsimp only; nlinarith
      _ = 4 := by simp)
  calc _ ≤ ∫ x, (2 * A x ^ 2 + 2 * (B x - b) ^ 2) ∂ν := by
        refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
          ((iA.const_mul 2).add (iC.const_mul 2)) (.of_forall fun x => ?_)
        dsimp only
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← eb]
        change (A x + B x - b) ^ 2 ≤ _
        nlinarith [sq_nonneg (A x - (B x - b))]
    _ = 2 * (∫ x, A x ^ 2 ∂ν) + 2 * ∫ x, (B x - b) ^ 2 ∂ν := by
        rw [integral_add (iA.const_mul 2) (iC.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith

end disjoint
end OracleCount.RegularSecond.LineFormula
