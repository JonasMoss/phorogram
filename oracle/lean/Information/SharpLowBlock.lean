module

public import Information.SharpLowLaplace
import Mathlib.Tactic

@[expose] public section

/-! # The exponential moment of one block

A block has short bins, good bins and an average over p grids of the noise of κ windows. The
result has the mean, half the variance times the tilt, and remainders of higher order. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.Information
open OracleCount.CLT

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n p κ : ℕ} {F M : ℝ}

/-- Bins with at least one expected observation and density at most F. -/
structure Reg (μ : Measure ℝ) (n : ℕ) (F : ℝ) (e : ℝ × ℝ) : Prop where
  lt : e.1 < e.2
  one : 1 ≤ n*μ.real (Ico e.1 e.2)
  le : dn μ e ≤ F

/-- Disjoint half-open intervals. -/
def Dsj (e g : ℝ × ℝ) : Prop := Disjoint (Ico e.1 e.2) (Ico g.1 g.2)

/-- The noise of the good bins. -/
def qn (μ : Measure ℝ) (n : ℕ) (G : Finset (ℝ × ℝ)) (w : Batch) : ℝ := ∑ e ∈ G, nz μ n e w

/-- The average over the grids of the noise of the windows. -/
def gn (μ : Measure ℝ) (n : ℕ) (W : Fin p → Fin κ → ℝ × ℝ) (w : Batch) : ℝ :=
  (∑ φ, ∑ k, nz μ n (W φ k) w)/p

/-- The same with the noise of each window capped at M. -/
def gc (μ : Measure ℝ) (n : ℕ) (M : ℝ) (W : Fin p → Fin κ → ℝ × ℝ) (w : Batch) : ℝ :=
  (∑ φ, ∑ k, min (nz μ n (W φ k) w) M)/p

omit [IsProbabilityMeasure μ] in
theorem dn_nonneg {e : ℝ × ℝ} (h : e.1 < e.2) : 0 ≤ dn μ e :=
  div_nonneg measureReal_nonneg (sub_pos.mpr h).le

theorem Reg.two {e : ℝ × ℝ} (h : Reg μ n F e) (hn : 0 < n) :
    ∫ w, nz μ n e w^2 ∂poissonSample μ n ≤ 5*F^2 := by
  refine ((nz_moments hn h.lt).2.2.2 (by linarith [h.one])).trans ?_
  have := dn_nonneg (μ := μ) h.lt
  gcongr; exact h.le

theorem Reg.four {e : ℝ × ℝ} (h : Reg μ n F e) (hn : 0 < n) :
    ∫ w, nz μ n e w^4 ∂poissonSample μ n ≤ momC*F^4 := by
  refine (nz_four hn h.lt h.one).2.trans ?_
  have := dn_nonneg (μ := μ) h.lt
  have := momC_pos
  gcongr; exact h.le

omit [IsProbabilityMeasure μ] in
theorem min_bd {e : ℝ × ℝ} (h : e.1 < e.2) (hM : 0 ≤ M) (w : Batch) :
    0 ≤ min (nz μ n e w) M ∧ min (nz μ n e w) M ≤ M := ⟨le_min (nz_nonneg h w) hM, min_le_right _ _⟩

theorem min_int {e : ℝ × ℝ} (h : e.1 < e.2) (hM : 0 ≤ M) :
    Integrable (fun w => min (nz μ n e w) M) (poissonSample μ n) :=
  Integrable.of_mem_Icc 0 M ((nz_meas e).min measurable_const).aemeasurable
    (ae_of_all _ fun w => min_bd h hM w)

theorem min_sq (hn : 0 < n) {e : ℝ × ℝ} (h : Reg μ n F e) (hM : 0 ≤ M) :
    ∫ w, min (nz μ n e w) M^2 ∂poissonSample μ n ≤ 5*F^2 := by
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) (nz_moments hn h.lt).2.1
    (ae_of_all _ fun w => ?_)).trans (h.two hn)
  exact pow_le_pow_left₀ (min_bd h.lt hM w).1 (min_le_left _ _) 2

/-- The cap changes the mean by the fourth moment over M³. -/
theorem cap_mean (hn : 0 < n) {e : ℝ × ℝ} (h : Reg μ n F e) (hM : 0 < M) :
    dn μ e - momC*F^4/M^3 ≤ ∫ w, min (nz μ n e w) M ∂poissonSample μ n := by
  obtain ⟨i1,-,m1,-⟩ := nz_moments (μ := μ) hn h.lt
  obtain ⟨i4,-⟩ := nz_four (μ := μ) hn h.lt h.one
  have pt (w : Batch) : nz μ n e w - nz μ n e w^4/M^3 ≤ min (nz μ n e w) M := by
    have h0 := nz_nonneg (μ := μ) (n := n) h.lt w
    set x := nz μ n e w
    rcases le_total x M with hx | hx
    · rw [min_eq_left hx]; exact sub_le_self _ (by positivity)
    · rw [min_eq_right hx, sub_le_iff_le_add]
      have : x ≤ x^4/M^3 := by
        rw [le_div_iff₀ (by positivity)]
        calc x*M^3 ≤ x*x^3 := by gcongr
          _ = x^4 := by ring
      linarith
  have h1 := integral_mono (i1.sub (i4.div_const _)) (min_int h.lt hM.le) pt
  rw [integral_sub' i1 (i4.div_const _), m1, integral_div] at h1
  have h2 : (∫ w, nz μ n e w^4 ∂poissonSample μ n)/M^3 ≤ momC*F^4/M^3 := by
    gcongr; exact h.four hn
  linarith

theorem cap_var (hn : 0 < n) {e : ℝ × ℝ} (h : Reg μ n F e) (hM : 0 < M) :
    Integrable (fun w => (nz μ n e w - min (nz μ n e w) M)^2) (poissonSample μ n) ∧
    ∫ w, (nz μ n e w - min (nz μ n e w) M)^2 ∂poissonSample μ n ≤ momC*F^4/M^2 := by
  obtain ⟨i4,-⟩ := nz_four (μ := μ) hn h.lt h.one
  have pt (w : Batch) : (nz μ n e w - min (nz μ n e w) M)^2 ≤ nz μ n e w^4/M^2 := by
    have h0 := nz_nonneg (μ := μ) (n := n) h.lt w
    set x := nz μ n e w
    rcases le_total x M with hx | hx
    · rw [min_eq_left hx]; simp; positivity
    · rw [min_eq_right hx, le_div_iff₀ (by positivity)]
      calc (x-M)^2*M^2 ≤ x^2*x^2 := by gcongr; linarith
        _ = x^4 := by ring
  have hi := (i4.div_const (M^2)).mono' (f := fun w => (nz μ n e w - min (nz μ n e w) M)^2)
    (((nz_meas e).sub ((nz_meas e).min measurable_const)).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pt w)
  refine ⟨hi, (integral_mono hi (i4.div_const _) pt).trans ?_⟩
  rw [integral_div]; gcongr; exact h.four hn

/-- Lower side of the noise of disjoint good bins. -/
theorem qn_lower (hn : 0 < n) {G : Finset (ℝ × ℝ)} (hG : ∀ e ∈ G, Reg μ n F e)
    (hd : ∀ e ∈ G, ∀ g ∈ G, e ≠ g → Dsj e g) {t : ℝ} (ht : 0 ≤ t) :
    ∫ w, exp (-(t*(qn μ n G w - ∑ e ∈ G, dn μ e))) ∂poissonSample μ n ≤
      exp (t^2/2*(5*F^2)*G.card) := by
  have h := nz_prod (μ := μ) (n := n) (fun e : ↥G => e.val)
    (fun i j hij => hd i i.2 j j.2 (fun h => hij (Subtype.ext h)))
    (φ := fun e x => exp (-(t*(x - dn μ e.val)))) (fun e => by fun_prop)
  have e1 (w : Batch) : exp (-(t*(qn μ n G w - ∑ e ∈ G, dn μ e))) =
      ∏ e : ↥G, exp (-(t*(nz μ n e.val w - dn μ e.val))) := by
    rw [← Real.exp_sum, qn, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib,
      Finset.sum_coe_sort G (fun e => -(t*(nz μ n e w - dn μ e)))]
  simp only [e1]
  rw [h]
  refine (Finset.prod_le_prod₀ (g := fun _ : ↥G => exp (t^2/2*(5*F^2)))
    (fun e _ => integral_nonneg fun w => (exp_pos _).le) fun e _ => ?_).trans_eq ?_
  · have r := hG e.val e.2
    obtain ⟨i1,i2,m1,-⟩ := nz_moments (μ := μ) hn r.lt
    have := laplace_lower i1 i2 (nz_nonneg r.lt) ht (r.two hn)
    have q (w : Batch) : exp (-(t*(nz μ n e.val w - dn μ e.val))) =
        exp (t*dn μ e.val)*exp (-(t*nz μ n e.val w)) := by rw [← exp_add]; ring_nf
    simp only [q]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left this (exp_pos _).le).trans_eq ?_
    rw [← exp_add, m1]; ring_nf
  · rw [Finset.prod_const, ← Real.exp_natCast_mul]; simp; ring

omit [IsProbabilityMeasure μ] in
theorem qn_meas (G : Finset (ℝ × ℝ)) : Measurable (qn μ n G) :=
  Finset.measurable_sum _ fun e _ => nz_meas e

omit [IsProbabilityMeasure μ] in
theorem gc_meas (W : Fin p → Fin κ → ℝ × ℝ) : Measurable (gc μ n M W) :=
  (Finset.measurable_sum _ fun φ _ => Finset.measurable_sum _ fun k _ =>
    (nz_meas (W φ k)).min measurable_const).div_const _

omit [IsProbabilityMeasure μ] in
theorem gc_bd {W : Fin p → Fin κ → ℝ × ℝ} (hW : ∀ φ k, (W φ k).1 < (W φ k).2) (hM : 0 ≤ M)
    (w : Batch) : 0 ≤ gc μ n M W w ∧ gc μ n M W w ≤ κ*M := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun φ _ => Finset.sum_nonneg fun k _ =>
    (min_bd (hW φ k) hM w).1) (Nat.cast_nonneg _), ?_⟩
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) ?_
  refine (Finset.sum_le_sum fun φ _ => Finset.sum_le_sum fun k _ =>
    (min_bd (μ := μ) (n := n) (hW φ k) hM w).2).trans_eq ?_
  simp; ring

/-- Mean of the capped average. -/
def gm (μ : Measure ℝ) (n : ℕ) (M : ℝ) (W : Fin p → Fin κ → ℝ × ℝ) : ℝ :=
  ∫ w, gc μ n M W w ∂poissonSample μ n

theorem gm_eq {W : Fin p → Fin κ → ℝ × ℝ} (hW : ∀ φ k, (W φ k).1 < (W φ k).2) (hM : 0 ≤ M) :
    gm μ n M W = (∑ φ, ∑ k, ∫ w, min (nz μ n (W φ k) w) M ∂poissonSample μ n)/p := by
  unfold gm gc
  rw [integral_div, integral_finsetSum _ fun φ _ => integrable_finsetSum _ fun k _ =>
    min_int (hW φ k) hM]
  congr 1
  exact Finset.sum_congr rfl fun φ _ => integral_finsetSum _ fun k _ => min_int (hW φ k) hM

/-- Upper side of the capped average, by convexity in the shift. -/
theorem gc_upper (hn : 0 < n) (hp : 0 < p) {W : Fin p → Fin κ → ℝ × ℝ}
    (hW : ∀ φ k, Reg μ n F (W φ k)) (hd : ∀ φ, Pairwise fun i j => Dsj (W φ i) (W φ j))
    (hM : 0 ≤ M) {t : ℝ} (ht : 0 ≤ t) (htM : t*M ≤ 1) :
    ∫ w, exp (t*(gc μ n M W w - gm μ n M W)) ∂poissonSample μ n ≤ exp (t^2*(5*F^2)*κ) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  let a (φ : Fin p) (k : Fin κ) : ℝ := ∫ w, min (nz μ n (W φ k) w) M ∂poissonSample μ n
  let Z (φ : Fin p) (w : Batch) : ℝ := ∑ k, t*(min (nz μ n (W φ k) w) M - a φ k)
  have hZm (φ) : Measurable (Z φ) := Finset.measurable_sum _ fun k _ =>
    (((nz_meas (W φ k)).min measurable_const).sub measurable_const).const_mul t
  have hZb (φ) (w) : Z φ w ≤ κ*(t*(M-0)) := by
    refine (Finset.sum_le_sum (g := fun _ => t*(M-0)) fun k _ => ?_).trans_eq (by simp)
    have h1 := (min_bd (μ := μ) (n := n) (hW φ k).lt hM w).2
    have h2 : 0 ≤ a φ k := integral_nonneg fun w => (min_bd (hW φ k).lt hM w).1
    exact mul_le_mul_of_nonneg_left (by linarith) ht
  have one (φ) : ∫ w, exp (Z φ w) ∂poissonSample μ n ≤ exp (t^2*(5*F^2)*κ) := by
    have h := nz_prod (μ := μ) (n := n) (W φ) (hd φ)
      (φ := fun k x => exp (t*(min x M - a φ k))) (fun k => by fun_prop)
    have e1 (w : Batch) : exp (Z φ w) = ∏ k, exp (t*(min (nz μ n (W φ k) w) M - a φ k)) := by
      rw [← Real.exp_sum]
    simp only [e1]
    rw [h]
    refine (Finset.prod_le_prod₀ (g := fun _ : Fin κ => exp (t^2*(5*F^2)))
      (fun e _ => integral_nonneg fun w => (exp_pos _).le) fun k _ => ?_).trans_eq ?_
    · have r := hW φ k
      have := laplace_upper (P := poissonSample μ n) ((nz_meas (W φ k)).min measurable_const)
        (fun w => (min_bd r.lt hM w).1) (fun w => (min_bd r.lt hM w).2) ht htM (min_sq hn r hM)
      have q (w : Batch) : exp (t*(min (nz μ n (W φ k) w) M - a φ k)) =
          exp (-(t*a φ k))*exp (t*min (nz μ n (W φ k) w) M) := by rw [← exp_add]; ring_nf
      simp only [q]
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left this (exp_pos _).le).trans_eq ?_
      rw [← exp_add]; unfold a; ring_nf
    · rw [Finset.prod_const, ← Real.exp_natCast_mul]; simp; ring
  have e2 (w : Batch) : t*(gc μ n M W w - gm μ n M W) = ∑ φ : Fin p, (1/(p:ℝ))*Z φ w := by
    rw [gm_eq (fun φ k => (hW φ k).lt) hM, gc, ← sub_div, ← Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    have : ∑ φ, Z φ w = t*∑ φ, ((∑ k, min (nz μ n (W φ k) w) M) - ∑ k, a φ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [this]; ring
  have pt (w : Batch) : exp (t*(gc μ n M W w - gm μ n M W)) ≤ ∑ φ : Fin p, (1/(p:ℝ))*exp (Z φ w) := by
    rw [e2]
    have := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin p => 1/(p:ℝ))
      (p := fun φ => Z φ w) (fun _ _ => by positivity) (by simp [hp'.ne']) (fun _ _ => mem_univ _)
    simpa only [smul_eq_mul] using this
  have hi (φ : Fin p) : Integrable (fun w => (1/(p:ℝ))*exp (Z φ w)) (poissonSample μ n) :=
    (exp_int_of_bdd (hZm φ) (hZb φ)).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => (exp_pos _).le)
    (integrable_finsetSum _ fun φ _ => hi φ) (ae_of_all _ pt)).trans ?_
  rw [integral_finsetSum _ fun φ _ => hi φ]
  simp only [integral_const_mul]
  refine (Finset.sum_le_sum fun φ _ => mul_le_mul_of_nonneg_left (one φ) (by positivity)).trans_eq ?_
  simp; field_simp

/-- Second moment of the uncapped centred difference. -/
def vq (μ : Measure ℝ) (n : ℕ) (G : Finset (ℝ × ℝ)) (W : Fin p → Fin κ → ℝ × ℝ) : ℝ :=
  ∫ w, ((qn μ n G w - ∑ e ∈ G, dn μ e) - (gn μ n W w - (∑ φ, ∑ k, dn μ (W φ k))/p))^2
    ∂poissonSample μ n

theorem nz_L2 (hn : 0 < n) {e : ℝ × ℝ} (h : e.1 < e.2) : MemLp (nz μ n e) 2 (poissonSample μ n) :=
  (memLp_two_iff_integrable_sq (nz_meas e).aestronglyMeasurable).mpr (nz_moments hn h).2.1

theorem min_L2 {e : ℝ × ℝ} (h : e.1 < e.2) (hM : 0 ≤ M) :
    MemLp (fun w => min (nz μ n e w) M) 2 (poissonSample μ n) :=
  MemLp.of_bound ((nz_meas e).min measurable_const).aestronglyMeasurable M (ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg (min_bd h hM w).1]; exact (min_bd h hM w).2)

/-- The cap changes the average little in mean square: the windows of one grid are independent. -/
theorem cap_gap (hn : 0 < n) (hp : 0 < p) {W : Fin p → Fin κ → ℝ × ℝ}
    (hW : ∀ φ k, Reg μ n F (W φ k)) (hd : ∀ φ, Pairwise fun i j => Dsj (W φ i) (W φ j))
    (hM : 0 < M) :
    ∫ w, ((gn μ n W w - (∑ φ, ∑ k, dn μ (W φ k))/p) - (gc μ n M W w - gm μ n M W))^2
      ∂poissonSample μ n ≤ κ*(momC*F^4/M^2) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  set P := poissonSample μ (n:ℝ≥0)
  let a (φ : Fin p) (k : Fin κ) : ℝ := ∫ w, min (nz μ n (W φ k) w) M ∂P
  let T (φ : Fin p) (k : Fin κ) (w : Batch) : ℝ :=
    (nz μ n (W φ k) w - min (nz μ n (W φ k) w) M) - (dn μ (W φ k) - a φ k)
  have L (φ k) : MemLp (T φ k) 2 P :=
    ((nz_L2 hn (hW φ k).lt).sub (min_L2 (hW φ k).lt hM.le)).sub (memLp_const _)
  have mz (φ k) : ∫ w, T φ k w ∂P = 0 := by
    have i1 := (nz_moments (μ := μ) hn (hW φ k).lt).1
    have i2 := min_int (μ := μ) (n := n) (hW φ k).lt hM.le
    change ∫ w, (nz μ n (W φ k) w - min (nz μ n (W φ k) w) M) - (dn μ (W φ k) - a φ k) ∂P = 0
    have i3 : Integrable (fun w => nz μ n (W φ k) w - min (nz μ n (W φ k) w) M) P := i1.sub i2
    rw [integral_sub i3 (integrable_const _), integral_sub i1 i2,
      (nz_moments (μ := μ) hn (hW φ k).lt).2.2.1]
    simp only [integral_const, probReal_univ, one_smul]
    exact sub_self _
  have sqb (φ k) : ∫ w, T φ k w^2 ∂P ≤ momC*F^4/M^2 := by
    refine le_trans ?_ (cap_var hn (hW φ k) hM).2
    have hX : MemLp (fun w => nz μ n (W φ k) w - min (nz μ n (W φ k) w) M) 2 P :=
      (nz_L2 hn (hW φ k).lt).sub (min_L2 (hW φ k).lt hM.le)
    have e : dn μ (W φ k) - a φ k = ∫ w, (nz μ n (W φ k) w - min (nz μ n (W φ k) w) M) ∂P := by
      rw [integral_sub (nz_moments (μ := μ) hn (hW φ k).lt).1 (min_int (hW φ k).lt hM.le),
        (nz_moments (μ := μ) hn (hW φ k).lt).2.2.1]
    have h1 := variance_eq_sub hX
    have h2 := variance_eq_integral hX.aemeasurable
    rw [h2] at h1
    unfold T
    rw [e]
    refine h1.le.trans ?_
    simp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ w, (nz μ n (W φ k) w - min (nz μ n (W φ k) w) M) ∂P)]
  have ind (φ : Fin p) : iIndepFun (T φ) P := by
    have := (countIn_independent μ n (S := fun k => Ico (W φ k).1 (W φ k).2)
      (fun i => measurableSet_Ico) (hd φ)).comp
      (fun k (j:ℕ) => ((fun x : ℝ => (x - min x M) - (dn μ (W φ k) - a φ k))
        (((j:ℝ) - n*μ.real (Ico (W φ k).1 (W φ k).2))^2/(n*((W φ k).2-(W φ k).1)))))
      (fun i => measurable_of_countable _)
    exact this
  have row (φ : Fin p) : ∫ w, (∑ k, T φ k w)^2 ∂P ≤ κ*(momC*F^4/M^2) := by
    have hv := IndepFun.variance_sum (s := Finset.univ) (X := T φ) (fun k _ => L φ k)
      (fun i _ j _ hij => (ind φ).indepFun hij)
    have e1 (k) : Var[T φ k; P] = ∫ w, T φ k w^2 ∂P := by
      rw [variance_eq_integral (L φ k).aemeasurable, mz]; simp
    have e2 : Var[∑ k, T φ k; P] = ∫ w, (∑ k, T φ k w)^2 ∂P := by
      rw [variance_eq_integral (Finset.aemeasurable_sum _ fun k _ => (L φ k).aemeasurable)]
      have : ∫ w, (∑ k, T φ k) w ∂P = 0 := by
        simp only [Finset.sum_apply]
        rw [integral_finsetSum _ fun k _ => (L φ k).integrable one_le_two]
        exact Finset.sum_eq_zero fun k _ => mz φ k
      rw [this]; simp
    rw [← e2, hv]
    refine (Finset.sum_le_sum fun k _ => (e1 k).trans_le (sqb φ k)).trans_eq (by simp)
  have e3 (w : Batch) : (gn μ n W w - (∑ φ, ∑ k, dn μ (W φ k))/p) - (gc μ n M W w - gm μ n M W) =
      ∑ φ : Fin p, (1/(p:ℝ))*∑ k, T φ k w := by
    rw [gm_eq (fun φ k => (hW φ k).lt) hM.le, gn, gc, ← Finset.mul_sum]
    simp only [T, Finset.sum_sub_distrib]
    ring
  have pt (w : Batch) : ((gn μ n W w - (∑ φ, ∑ k, dn μ (W φ k))/p) - (gc μ n M W w - gm μ n M W))^2 ≤
      ∑ φ : Fin p, (1/(p:ℝ))*(∑ k, T φ k w)^2 := by
    rw [e3]
    have := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) (by decide)).map_sum_le (t := Finset.univ)
      (w := fun _ : Fin p => 1/(p:ℝ)) (p := fun φ => ∑ k, T φ k w)
      (fun _ _ => by positivity) (by simp [hp'.ne']) (fun _ _ => mem_univ _)
    simpa only [smul_eq_mul] using this
  have hi (φ : Fin p) : Integrable (fun w => (1/(p:ℝ))*(∑ k, T φ k w)^2) P :=
    ((memLp_finsetSum (s := Finset.univ) (f := T φ) fun k _ => L φ k).integrable_sq).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _)
    (integrable_finsetSum _ fun φ _ => hi φ) (ae_of_all _ pt)).trans ?_
  rw [integral_finsetSum _ fun φ _ => hi φ]
  simp only [integral_const_mul]
  refine (Finset.sum_le_sum fun φ _ => mul_le_mul_of_nonneg_left (row φ) (by positivity)).trans_eq ?_
  simp; field_simp

/-- **Exponential moment of a block.** The short bins `Sh` cost at least t each. For the good
bins and the windows, the exponent is the mean plus half the variance, with remainders. -/
theorem block_laplace (hn : 0 < n) (hp : 0 < p) {Sh G : Finset (ℝ × ℝ)} {W : Fin p → Fin κ → ℝ × ℝ}
    (hSl : ∀ e ∈ Sh, e.1 < e.2) (hSF : ∀ e ∈ Sh, dn μ e ≤ F)
    (hSd : ∀ e ∈ Sh, ∀ g ∈ Sh, e ≠ g → Dsj e g) {t : ℝ × ℝ → ℝ}
    (ht1 : ∀ e ∈ Sh, t e ≤ dn μ e/2) (ht2 : ∀ e ∈ Sh, t e ≤ n*(e.2-e.1)*dn μ e^2)
    (hG : ∀ e ∈ G, Reg μ n F e) (hGd : ∀ e ∈ G, ∀ g ∈ G, e ≠ g → Dsj e g)
    (hW : ∀ φ k, Reg μ n F (W φ k)) (hWd : ∀ φ, Pairwise fun i j => Dsj (W φ i) (W φ j))
    (hM : 0 < M) {s θ θ₁ η v : ℝ} (hs : 0 < s) (hsM : 2*s*M ≤ 1) (hθ : 0 < θ) (hθ₁ : θ < θ₁)
    (hF : 5*θ₁*F ≤ 1) (hθs : θ*(θ₁/(θ₁-θ)) ≤ s/2) (hη : 0 < η) (hv : vq μ n G W ≤ v) :
    ∫ w, exp (-(θ*(qn μ n Sh w + (qn μ n G w - gc μ n M W w)))) ∂poissonSample μ n ≤
      exp (-(θ*(∑ e ∈ Sh, t e + (∑ e ∈ G, dn μ e - gm μ n M W))) +
        θ*(θ*(θ₁/(θ₁-θ)))/2*((1+η)*v + (1+1/η)*(κ*(momC*F^4/M^2))) +
        48*(θ*(θ₁/(θ₁-θ))/s)^3*exp (20*s^2*F^2*(G.card+κ))) := by
  set P := poissonSample μ (n:ℝ≥0)
  have hθ₁0 : 0 < θ₁ := hθ.trans hθ₁
  have hd0 : 0 < θ₁-θ := sub_pos.mpr hθ₁
  set θ' := θ*(θ₁/(θ₁-θ))
  have hθ' : 0 < θ' := by positivity
  -- short bins
  have hU : ∫ w, exp (-(θ₁*qn μ n Sh w)) ∂P ≤ exp (-(θ₁*∑ e ∈ Sh, t e)) := by
    have h := nz_prod (μ := μ) (n := n) (fun e : ↥Sh => e.val)
      (fun i j hij => hSd i i.2 j j.2 (fun h => hij (Subtype.ext h)))
      (φ := fun e x => exp (-(θ₁*x))) (fun e => by fun_prop)
    have e1 (w : Batch) : exp (-(θ₁*qn μ n Sh w)) = ∏ e : ↥Sh, exp (-(θ₁*nz μ n e.val w)) := by
      rw [← Real.exp_sum, qn, Finset.mul_sum, ← Finset.sum_neg_distrib,
        Finset.sum_coe_sort Sh (fun e => -(θ₁*nz μ n e w))]
    simp only [e1]
    rw [h]
    refine (Finset.prod_le_prod₀ (fun e _ => integral_nonneg fun w => (exp_pos _).le)
      fun (e : ↥Sh) _ => short_laplace hn (hSl e e.2) hθ₁0.le
        (le_trans (by gcongr; exact hSF e e.2) hF) (ht1 e e.2) (ht2 e e.2)).trans_eq ?_
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      Finset.sum_coe_sort Sh (fun e => -(θ₁*t e))]
  -- the rest
  let H := fun w => qn μ n G w - gc μ n M W w
  let h := ∑ e ∈ G, dn μ e - gm μ n M W
  have hWl (φ k) := (hW φ k).lt
  have LQ : MemLp (qn μ n G) 2 P := memLp_finsetSum _ fun e he => nz_L2 hn (hG e he).lt
  have Lg : MemLp (gc μ n M W) 2 P := MemLp.of_bound (gc_meas W).aestronglyMeasurable (κ*M)
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (gc_bd hWl hM.le w).1]; exact (gc_bd hWl hM.le w).2)
  have Lu : MemLp (gn μ n W) 2 P := by
    have h1 : MemLp (fun w => ∑ φ, ∑ k, nz μ n (W φ k) w) 2 P :=
      memLp_finsetSum _ fun φ _ => memLp_finsetSum _ fun k _ => nz_L2 hn (hWl φ k)
    have := h1.mul_const (1/(p:ℝ))
    refine this.congr_norm ?_ (ae_of_all _ fun w => ?_)
    · exact ((Finset.measurable_sum _ fun φ _ => Finset.measurable_sum _ fun k _ =>
        nz_meas (W φ k)).div_const _).aestronglyMeasurable
    · unfold gn; rw [mul_one_div]
  have LH : MemLp H 2 P := LQ.sub Lg
  have hHm : Measurable H := (qn_meas G).sub (gc_meas W)
  have eH : ∫ w, H w ∂P = h := by
    change ∫ w, qn μ n G w - gc μ n M W w ∂P = _
    rw [integral_sub (LQ.integrable one_le_two) (Lg.integrable one_le_two)]
    unfold qn
    rw [integral_finsetSum _ fun e he => (nz_moments (μ := μ) hn (hG e he).lt).1]
    congr 1
    exact Finset.sum_congr rfl fun e he => (nz_moments (μ := μ) hn (hG e he).lt).2.2.1
  have vH : ∫ w, (H w - h)^2 ∂P ≤ (1+η)*v + (1+1/η)*(κ*(momC*F^4/M^2)) := by
    let X := fun w => (qn μ n G w - ∑ e ∈ G, dn μ e) - (gn μ n W w - (∑ φ, ∑ k, dn μ (W φ k))/p)
    let Y := fun w => (gn μ n W w - (∑ φ, ∑ k, dn μ (W φ k))/p) - (gc μ n M W w - gm μ n M W)
    have iX : Integrable (fun w => X w^2) P :=
      ((LQ.sub (memLp_const _)).sub (Lu.sub (memLp_const _))).integrable_sq
    have iY : Integrable (fun w => Y w^2) P :=
      ((Lu.sub (memLp_const _)).sub (Lg.sub (memLp_const _))).integrable_sq
    have pt (w : Batch) : (H w - h)^2 ≤ (1+η)*X w^2 + (1+1/η)*Y w^2 := by
      have e : H w - h = X w + Y w := by unfold H h X Y; ring
      rw [e]
      have : 0 ≤ (η*X w - Y w)^2/η := by positivity
      have e2 : (η*X w - Y w)^2/η = η*X w^2 - 2*(X w*Y w) + 1/η*Y w^2 := by field_simp; ring
      linarith [show (X w + Y w)^2 = X w^2 + 2*(X w*Y w) + Y w^2 by ring]
    refine (integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _)
      ((iX.const_mul (1+η)).add (iY.const_mul (1+1/η))) (ae_of_all _ pt)).trans ?_
    rw [integral_add' (iX.const_mul _) (iY.const_mul _), integral_const_mul, integral_const_mul]
    have h1 : ∫ w, X w^2 ∂P ≤ v := hv
    have h2 : ∫ w, Y w^2 ∂P ≤ κ*(momC*F^4/M^2) := cap_gap hn hp hW hWd hM
    gcongr
  -- exponential bound on the lower side
  have hq0 (w : Batch) : 0 ≤ qn μ n G w :=
    Finset.sum_nonneg fun e he => nz_nonneg (hG e he).lt w
  have pt (w : Batch) : exp (-(s*(H w - h))) ≤
      (1/2)*exp (-(2*s*(qn μ n G w - ∑ e ∈ G, dn μ e))) +
      (1/2)*exp (2*s*(gc μ n M W w - gm μ n M W)) := by
    set a := exp (-(s*(qn μ n G w - ∑ e ∈ G, dn μ e)))
    set b := exp (s*(gc μ n M W w - gm μ n M W))
    have e1 : exp (-(s*(H w - h))) = a*b := by
      unfold a b H h; rw [← exp_add]; ring_nf
    have e2 : exp (-(2*s*(qn μ n G w - ∑ e ∈ G, dn μ e))) = a^2 := by
      unfold a; rw [sq, ← exp_add]; ring_nf
    have e3 : exp (2*s*(gc μ n M W w - gm μ n M W)) = b^2 := by
      unfold b; rw [sq, ← exp_add]; ring_nf
    rw [e1, e2, e3]; nlinarith [sq_nonneg (a-b)]
  have j1 : Integrable (fun w => (1/2)*exp (-(2*s*(qn μ n G w - ∑ e ∈ G, dn μ e)))) P := by
    refine (exp_int_of_bdd (b := 2*s*∑ e ∈ G, dn μ e)
      ((((qn_meas G).sub measurable_const).const_mul (2*s)).neg) fun w => ?_).const_mul _
    have := mul_nonneg (mul_nonneg zero_le_two hs.le) (hq0 w)
    change -(2*s*(qn μ n G w - ∑ e ∈ G, dn μ e)) ≤ 2*s*∑ e ∈ G, dn μ e
    rw [mul_sub]; linarith
  have j2 : Integrable (fun w => (1/2)*exp (2*s*(gc μ n M W w - gm μ n M W))) P := by
    refine (exp_int_of_bdd (b := 2*s*(κ*M - gm μ n M W))
      (((gc_meas W).sub measurable_const).const_mul (2*s)) fun w => ?_).const_mul _
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (gc_bd hWl hM.le w).2 _) (by positivity)
  have iE : Integrable (fun w => exp (-(s*(H w - h)))) P :=
    (j1.add j2).mono' (by fun_prop) (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact pt w)
  have cE : ∫ w, exp (-(s*(H w - h))) ∂P ≤ exp (20*s^2*F^2*(G.card+κ)) := by
    refine (integral_mono iE (j1.add j2) pt).trans ?_
    rw [integral_add' j1 j2, integral_const_mul, integral_const_mul]
    have h1 := qn_lower (μ := μ) hn hG hGd (t := 2*s) (by positivity)
    have h2 := gc_upper hn hp hW hWd hM.le (t := 2*s) (by positivity) hsM
    have h3 : exp ((2*s)^2/2*(5*F^2)*G.card) ≤ exp (20*s^2*F^2*(G.card+κ)) := by
      apply exp_le_exp.mpr
      have : 0 ≤ s^2*F^2*G.card := by positivity
      have : 0 ≤ s^2*F^2*κ := by positivity
      linarith
    have h4 : exp ((2*s)^2*(5*F^2)*κ) ≤ exp (20*s^2*F^2*(G.card+κ)) := by
      apply exp_le_exp.mpr
      have : 0 ≤ s^2*F^2*G.card := by positivity
      linarith
    linarith
  have main := laplace_center (LH.integrable one_le_two)
    ((LH.sub (memLp_const h)).integrable_sq) eH vH hs iE cE hθ'.le hθs
  have fin := holder_split (P := P) hHm (qn_meas Sh) (b := -(κ*M))
    (fun w => by
      have := (gc_bd (μ := μ) (n := n) hWl hM.le w).2
      change _ ≤ qn μ n G w - gc μ n M W w
      linarith [hq0 w])
    (fun w => Finset.sum_nonneg fun e he => nz_nonneg (hSl e he) w) hθ hθ₁ hU main
  refine fin.trans (exp_le_exp.mpr ?_)
  have q1 : (1-θ/θ₁)*θ' = θ := by unfold θ'; field_simp
  have q2 : 0 ≤ 1-θ/θ₁ := sub_nonneg.mpr ((div_le_one hθ₁0).mpr hθ₁.le)
  have q3 : 1-θ/θ₁ ≤ 1 := sub_le_self _ (by positivity)
  set V := (1+η)*v + (1+1/η)*(κ*(momC*F^4/M^2))
  set R := 48*(θ'/s)^3*exp (20*s^2*F^2*(G.card+κ))
  have hR : 0 ≤ R := by positivity
  have q4 : (1-θ/θ₁)*(-(θ'*h) + θ'^2/2*V + R) = -(((1-θ/θ₁)*θ')*h) + ((1-θ/θ₁)*θ')*θ'/2*V +
      (1-θ/θ₁)*R := by ring
  rw [q4, q1]
  have q5 : (1-θ/θ₁)*R ≤ 1*R := by gcongr
  change -(θ*∑ e ∈ Sh, t e) + (-(θ*h) + θ*θ'/2*V + (1-θ/θ₁)*R) ≤
    -(θ*(∑ e ∈ Sh, t e + h)) + θ*θ'/2*V + R
  linarith

end OracleCount.Information
