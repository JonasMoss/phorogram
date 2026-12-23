module

public import GeneralPilot.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Projection onto continuous linear splines

The L²[0,1] projection onto the span of the hats at the nodes i/J, i = 0, …, J. It is given by
the kernel hatKernel J x t = ∑ᵢⱼ (G⁻¹)ᵢⱼ hatᵢ(x) hatⱼ(t), where G is the Gram matrix of the hats.
All identities hold pointwise, for the continuous representative.

* `hatProj_eq`: the projection is a spline, with coefficients `hatCoef J q`.
* `kerOp_hatSum`: the kernel reproduces splines at every point of the line.
* `hatProj_orth`, `hatProj_sq_le`: orthogonality and contraction.
* `hatProj_sqDist_le`: ‖Πq - f‖² ≤ ‖q - f‖² + ‖a - f‖² for every spline a.
* `hatSum_refine`: the spline spaces are nested. -/

open MeasureTheory Set Filter
open scoped Topology Matrix
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

variable {J : ℕ} {c : ℕ → ℝ} {q f u : ℝ → ℝ}

/-! ### Integrals against splines -/

theorem unitVol_int (g : ℝ → ℝ) : (∫ x in (0:ℝ)..1, g x) = ∫ x, g x ∂unitVol :=
  intervalIntegral.integral_of_le zero_le_one

instance unitVol_finite : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance

theorem memLp_ii (h : MemLp u 2 unitVol) : IntervalIntegrable u volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (h.integrable (by norm_num))

/-- A continuous function is in L²[0,1]. -/
theorem cont_memLp (h : Continuous u) : MemLp u 2 unitVol := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.continuousOn (s := Icc 0 1))
  refine MemLp.of_bound h.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)

theorem hatSum_memLp (J : ℕ) (c : ℕ → ℝ) : MemLp (hatSum J c) 2 unitVol :=
  cont_memLp (hatSum_cont J c)

/-- The integral of the hat at i/J against u. -/
def hatMoment (J : ℕ) (u : ℝ → ℝ) (i : ℕ) : ℝ := ∫ x in (0:ℝ)..1, hat J i x * u x

theorem hatSum_integral (c : ℕ → ℝ) (hu : IntervalIntegrable u volume 0 1) :
    (∫ x in (0:ℝ)..1, hatSum J c x * u x) =
      ∑ i ∈ Finset.range (J+1), c i * hatMoment J u i := by
  simp only [hatSum, Finset.sum_mul, hatMoment, mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · intro i _
    exact (hu.continuousOn_mul (hat_cont J i).continuousOn).const_mul _

theorem hatSum_node (hJ : 0 < J) {i : ℕ} (hi : i ≤ J) (c : ℕ → ℝ) :
    hatSum J c (i / J) = c i := by
  have hJ' : (J:ℝ) ≠ 0 := by positivity
  have e : (J:ℝ) * (i / J) = i := by field_simp
  rcases hi.lt_or_eq with h | rfl
  · rw [hatSum_cell h c e.ge (by linarith), e]; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
    rw [hatSum_cell (Nat.lt_succ_self k) c (by rw [e]; push_cast; linarith)
      (by rw [e]; push_cast; linarith), e]
    push_cast; ring

/-- A spline of norm zero has zero coefficients. -/
theorem hatSum_inj (hJ : 0 < J) (h : (∫ x in (0:ℝ)..1, hatSum J c x ^ 2) = 0) {i : ℕ}
    (hi : i ≤ J) : c i = 0 := by
  by_contra hne
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have : 0 < ∫ x in (0:ℝ)..1, hatSum J c x ^ 2 := by
    refine intervalIntegral.integral_pos zero_lt_one (by fun_prop) (fun x _ => sq_nonneg _)
      ⟨i / J, ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one hJ']; exact_mod_cast hi
    · rw [hatSum_node hJ hi]; positivity
  exact this.ne' h

/-! ### The Gram matrix and its inverse -/

/-- The Gram matrix of the hats on [0,1]. -/
def hatGram (J : ℕ) : Matrix (Fin (J+1)) (Fin (J+1)) ℝ :=
  Matrix.of fun i j => hatMoment J (hat J j) i

theorem hatMoment_comm (J i j : ℕ) : hatMoment J (hat J j) i = hatMoment J (hat J i) j := by
  simp only [hatMoment, mul_comm]

theorem hatGram_symm (J : ℕ) : (hatGram J)ᵀ = hatGram J := by
  ext i j; exact hatMoment_comm J j i

theorem hatMoment_hatSum (J : ℕ) (c : ℕ → ℝ) (i : ℕ) :
    hatMoment J (hatSum J c) i =
      ∑ j ∈ Finset.range (J+1), hatMoment J (hat J j) i * c j := by
  have h := hatSum_integral (J := J) c ((hat_cont J i).intervalIntegrable 0 1)
  rw [hatMoment]
  simp only [mul_comm (hat J i _)]
  rw [h]
  exact Finset.sum_congr rfl fun j _ => by rw [hatMoment_comm, mul_comm]

theorem hatGram_det (hJ : 0 < J) : IsUnit (hatGram J).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let c : ℕ → ℝ := fun i => if h : i < J+1 then v ⟨i, h⟩ else 0
  have hc : ∀ i : Fin (J+1), c i = v i := fun i => dite_eq_left i.isLt
  refine hv (funext fun i => ?_)
  rw [← hc, Pi.zero_apply]
  refine hatSum_inj hJ ?_ (Nat.lt_succ_iff.mp i.isLt)
  simp only [sq]
  rw [hatSum_integral c ((hatSum_cont J c).intervalIntegrable 0 1)]
  refine Finset.sum_eq_zero fun k hk => ?_
  have := congrFun hz ⟨k, Finset.mem_range.mp hk⟩
  rw [Matrix.mulVec, dotProduct] at this
  rw [hatMoment_hatSum, Finset.sum_range]
  simp only [hc]
  simp only [hatGram, Matrix.of_apply, Pi.zero_apply] at this
  rw [this, mul_zero]

/-- The inverse Gram matrix, with natural number indices and value zero outside the range. -/
def hatInv (J i j : ℕ) : ℝ :=
  if h : i < J+1 ∧ j < J+1 then (hatGram J)⁻¹ ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem hatInv_symm (J i j : ℕ) : hatInv J i j = hatInv J j i := by
  unfold hatInv
  by_cases h : i < J+1 ∧ j < J+1
  · rw [dite_eq_left h, dite_eq_left h.symm]
    conv_lhs => rw [← hatGram_symm, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
  · rw [dite_eq_right h, dite_eq_right fun h' => h h'.symm]

theorem hatInv_mul (hJ : 0 < J) {i k : ℕ} (hi : i ∈ Finset.range (J+1))
    (hk : k ∈ Finset.range (J+1)) :
    ∑ j ∈ Finset.range (J+1), hatInv J i j * hatMoment J (hat J k) j =
      if i = k then 1 else 0 := by
  rw [Finset.mem_range] at hi hk
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul (hatGram J) (hatGram_det hJ))
    ⟨i, hi⟩) ⟨k, hk⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Fin.mk.injEq] at h
  rw [Finset.sum_range, ← h]
  exact Finset.sum_congr rfl fun j _ => by
    rw [hatInv, dite_eq_left ⟨hi, j.isLt⟩]; rfl

/-! ### The kernel -/

/-- The reproducing kernel of the linear splines on J equal intervals. -/
def hatKernel (J : ℕ) (x t : ℝ) : ℝ := hatSum J (fun i => hatSum J (hatInv J i) t) x

/-- The coefficients of the projection of q. -/
def hatCoef (J : ℕ) (q : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (J+1), hatInv J i j * hatMoment J q j

/-- The projection of q onto linear splines, as a continuous function. -/
def hatProj (J : ℕ) (q : ℝ → ℝ) (x : ℝ) : ℝ := kerOp (hatKernel J) q x

theorem hatKernel_symm (J : ℕ) (x t : ℝ) : hatKernel J x t = hatKernel J t x := by
  simp only [hatKernel, hatSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hatInv_symm]; ring

@[fun_prop]
theorem hatKernel_cont (J : ℕ) : Continuous (Function.uncurry (hatKernel J)) := by
  unfold hatKernel hatSum Function.uncurry; fun_prop

/-- The kernel is a spline in its first argument. Its coefficients are continuous in t. -/
theorem hatKernel_coef (J : ℕ) (x t : ℝ) :
    hatKernel J x t = hatSum J (fun i => hatSum J (hatInv J i) t) x := rfl

/-- The projection is the spline with coefficients `hatCoef J q`, at every x. -/
theorem hatProj_eq' (hu : IntervalIntegrable q volume 0 1) :
    hatProj J q = hatSum J (hatCoef J q) := by
  funext x
  rw [hatProj, kerOp]
  simp only [hatKernel_symm J x]
  simp only [hatKernel_coef]
  rw [hatSum_integral _ hu]
  simp only [hatSum, hatCoef, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hatInv_symm]; ring

theorem hatProj_eq (hq : MemLp q 2 unitVol) : hatProj J q = hatSum J (hatCoef J q) :=
  hatProj_eq' (memLp_ii hq)

/-- The kernel reproduces splines, at every x. -/
theorem kerOp_hatSum (hJ : 0 < J) (c : ℕ → ℝ) (x : ℝ) :
    kerOp (hatKernel J) (hatSum J c) x = hatSum J c x := by
  change hatProj J (hatSum J c) x = _
  rw [hatProj_eq (hatSum_memLp J c)]
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  simp only [hatCoef, hatMoment_hatSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k hk => by rw [hatInv_mul hJ hi hk]]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left hi]

/-! ### Orthogonality and the projection inequality -/

/-- The moments of q and of its projection agree. -/
theorem hatMoment_hatProj (hJ : 0 < J) (hq : MemLp q 2 unitVol) {i : ℕ}
    (hi : i ∈ Finset.range (J+1)) : hatMoment J (hatProj J q) i = hatMoment J q i := by
  rw [hatProj_eq hq, hatMoment_hatSum]
  simp only [hatCoef, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ j ∈ Finset.range (J+1), ∑ k ∈ Finset.range (J+1),
      hatMoment J (hat J k) i * (hatInv J k j * hatMoment J q j) =
        if j = i then hatMoment J q j else 0 := by
    intro j hj
    have := hatInv_mul hJ hj hi
    rw [← one_mul (hatMoment J q j), ← zero_mul (hatMoment J q j), ← ite_mul, ← this,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hatInv_symm J k j, hatMoment_comm]; ring
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq', ite_eq_left hi]

/-- The residual is orthogonal to every spline. -/
theorem hatProj_orth (hJ : 0 < J) (hq : MemLp q 2 unitVol) (c : ℕ → ℝ) :
    (∫ x in (0:ℝ)..1, (q x - hatProj J q x) * hatSum J c x) = 0 := by
  have hp : IntervalIntegrable (hatProj J q) volume 0 1 := by
    rw [hatProj_eq hq]; exact (hatSum_cont J _).intervalIntegrable 0 1
  have hi := memLp_ii hq
  have e : ∀ x, (q x - hatProj J q x) * hatSum J c x =
      hatSum J c x * q x - hatSum J c x * hatProj J q x := fun x => by ring
  simp only [e]
  rw [intervalIntegral.integral_sub (hi.continuousOn_mul (hatSum_cont J c).continuousOn)
    (hp.continuousOn_mul (hatSum_cont J c).continuousOn), hatSum_integral c hi,
    hatSum_integral c hp, sub_eq_zero]
  exact Finset.sum_congr rfl fun i h => by rw [hatMoment_hatProj hJ hq h]

theorem hatProj_memLp (hq : MemLp q 2 unitVol) : MemLp (hatProj J q) 2 unitVol := by
  rw [hatProj_eq hq]; exact hatSum_memLp J _

theorem hatSum_sub (J : ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    hatSum J (fun i => a i - b i) x = hatSum J a x - hatSum J b x := by
  simp only [hatSum, sub_mul, Finset.sum_sub_distrib]

/-- **Projection inequality.** Only the distance from f to the spline space is added. -/
theorem hatProj_sqDist_le (hJ : 0 < J) (hq : MemLp q 2 unitVol) (hf : MemLp f 2 unitVol)
    (c : ℕ → ℝ) : sqDist (hatProj J q) f ≤ sqDist q f + sqDist (hatSum J c) f := by
  have hp := hatProj_memLp (J := J) hq
  have ha := hatSum_memLp J c
  have h0 := hatProj_orth hJ hq fun i => hatCoef J q i - c i
  simp only [hatSum_sub, ← hatProj_eq hq] at h0
  rw [unitVol_int] at h0
  have h1 := (hq.sub hf).integrable_sq
  have h2 := (ha.sub hf).integrable_sq
  have h3 := (hp.sub hf).integrable_sq
  have h4 : Integrable (fun x => 2 * ((q x - hatProj J q x) * (hatProj J q x - hatSum J c x)))
    unitVol := ((hq.sub hp).integrable_mul (hp.sub ha)).const_mul 2
  simp only [Pi.sub_apply] at h1 h2 h3
  have h12 : Integrable (fun x => (q x - f x)^2 + (hatSum J c x - f x)^2) unitVol := h1.add h2
  have h123 : Integrable (fun x => (q x - f x)^2 + (hatSum J c x - f x)^2
    - (hatProj J q x - f x)^2) unitVol := h12.sub h3
  have h5 : 0 ≤ ∫ x, ((q x - f x)^2 + (hatSum J c x - f x)^2 - (hatProj J q x - f x)^2
      - 2 * ((q x - hatProj J q x) * (hatProj J q x - hatSum J c x))) ∂unitVol := by
    refine integral_nonneg fun x => ?_
    have : (q x - f x)^2 + (hatSum J c x - f x)^2 - (hatProj J q x - f x)^2
      - 2 * ((q x - hatProj J q x) * (hatProj J q x - hatSum J c x)) =
        (q x - hatProj J q x + (hatSum J c x - f x))^2 := by ring
    simp only [this, Pi.zero_apply]; positivity
  rw [integral_sub h123 h4, integral_sub h12 h3,
    integral_add h1 h2, integral_const_mul, h0] at h5
  rw [sqDist_eq, sqDist_eq, sqDist_eq]
  linarith

theorem hatSum_zero (J : ℕ) : hatSum J (fun _ => 0) = 0 := by
  funext x; simp [hatSum]

/-- The projection is a contraction on L²[0,1]. -/
theorem hatProj_sq_le (hJ : 0 < J) (hq : MemLp q 2 unitVol) :
    (∫ x in (0:ℝ)..1, hatProj J q x ^ 2) ≤ ∫ x in (0:ℝ)..1, q x ^ 2 := by
  have h := hatProj_sqDist_le hJ hq (f := 0) MemLp.zero fun _ => 0
  simpa [sqDist, hatSum_zero] using h

/-! ### Refinement -/

/-- The points of [0,1] are covered by the cells. -/
theorem cell_exists (hJ : 0 < J) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i < J, (i:ℝ) ≤ J * x ∧ J * x ≤ (i:ℝ) + 1 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have h0 : 0 ≤ (J:ℝ) * x := mul_nonneg hJ'.le hx.1
  rcases hx.2.lt_or_eq with h | rfl
  · refine ⟨⌊(J:ℝ) * x⌋₊, ?_, Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
    rw [Nat.floor_lt h0]; nlinarith
  · refine ⟨J - 1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub hJ] <;> push_cast <;> linarith

/-- A spline on J intervals is a spline on m J intervals. -/
theorem hatSum_refine {m : ℕ} (hJ : 0 < J) (hm : 0 < m) (c : ℕ → ℝ) :
    ∃ c', ∀ x ∈ Icc (0:ℝ) 1, hatSum J c x = hatSum (m * J) c' x := by
  refine ⟨fun k => hatSum J c (k / (m * J : ℕ)), fun x hx => ?_⟩
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨k, hk, h1, h2⟩ := cell_exists (Nat.mul_pos hm hJ) hx
  have hi : k / m < J := Nat.div_lt_of_lt_mul hk
  have hlo : ((k / m : ℕ):ℝ) * m ≤ k := by exact_mod_cast Nat.div_mul_le_self k m
  have hhi : (k:ℝ) + 1 ≤ ((k / m : ℕ) + 1) * m := by
    exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self (k / m)) hm
  rw [hatSum_cell hk _ h1 h2]
  push_cast at h1 h2 ⊢
  have e (y : ℝ) : (J:ℝ) * (y / (m * J)) = y / m := by field_simp
  have e' : (J:ℝ) * x = (m * J * x) / m := by field_simp
  rw [hatSum_cell hi c (x := x) (by rw [e', le_div_iff₀ hm']; linarith)
      (by rw [e', div_le_iff₀ hm']; linarith),
    hatSum_cell hi c (x := k / (m * J)) (by rw [e, le_div_iff₀ hm']; linarith)
      (by rw [e, div_le_iff₀ hm']; linarith),
    hatSum_cell hi c (x := (k + 1) / (m * J)) (by rw [e, le_div_iff₀ hm']; linarith)
      (by rw [e, div_le_iff₀ hm']; linarith), e, e]
  field_simp
  ring

end OracleCount.GeneralPilot
