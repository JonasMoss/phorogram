import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-! # The sum of squared count errors is nearly deterministic

Let S i be the number of observations in the set A i minus its mean, for disjoint sets A i of
probability at most p. Then ∑ S i² minus its diagonal part has a fourth moment of order (p n²)². -/

open MeasureTheory Set
set_option linter.unusedSectionVars false
noncomputable section
namespace OracleCount.CountCurve

variable {l n : ℕ} {P : Measure ℝ} [IsProbabilityMeasure P] {A : Fin l → Set ℝ} {p : ℝ}

/-- Whether x is in A i, minus the probability. -/
def tick (P : Measure ℝ) (A : Fin l → Set ℝ) (i : Fin l) (x : ℝ) : ℝ :=
  (A i).indicator (fun _ => 1) x - P.real (A i)

def tickSum (P : Measure ℝ) (A : Fin l → Set ℝ) (X : Fin n → ℝ) (i : Fin l) : ℝ :=
  ∑ a, tick P A i (X a)

/-- The sum of squares without its diagonal part. -/
def offDiag (P : Measure ℝ) (A : Fin l → Set ℝ) (X : Fin n → ℝ) : ℝ :=
  ∑ i, tickSum P A X i^2 - ∑ a, ∑ i, tick P A i (X a)^2

/-- The product of the sums with the next term. -/
def nextTerm (P : Measure ℝ) (A : Fin l → Set ℝ) (S : Fin l → ℝ) (x : ℝ) : ℝ :=
  ∑ i, S i * tick P A i x

theorem tick_meas (hA : ∀ i, MeasurableSet (A i)) (i : Fin l) : Measurable (tick P A i) :=
  (measurable_const.indicator (hA i)).sub_const _

theorem mass_sum (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    ∑ i, P.real (A i) ≤ 1 := by
  rw [← measureReal_iUnion_fintype hd hA]
  exact measureReal_le_one

theorem hit (hd : Pairwise (Function.onFun Disjoint A)) (x : ℝ) :
    (∀ i, x ∉ A i) ∨ ∃ i, x ∈ A i ∧ ∀ j, j ≠ i → x ∉ A j := by
  by_cases h : ∃ i, x ∈ A i
  · obtain ⟨i, hi⟩ := h
    exact .inr ⟨i, hi, fun j hj hx => (disjoint_left.mp (hd hj) hx) hi⟩
  · exact .inl (not_exists.mp h)

/-- A function of the hit set. -/
theorem hit_sum (hd : Pairwise (Function.onFun Disjoint A)) (S : Fin l → ℝ) (x : ℝ) {k : ℕ}
    (hk : k ≠ 0) : (∑ i, S i * (A i).indicator (fun _ => (1:ℝ)) x)^k =
      ∑ i, S i^k * (A i).indicator (fun _ => (1:ℝ)) x := by
  rcases hit hd x with h | ⟨i, hi, h⟩
  · simp [h, hk]
  · have e : ∀ T : Fin l → ℝ, ∑ j, T j * (A j).indicator (fun _ => (1:ℝ)) x = T i := fun T => by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [h j hj]) (by simp)]
      simp [hi]
    rw [e, e fun j => S j^k]

theorem tick_sq (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (x : ℝ) :
    ∑ i, tick P A i x^2 ≤ 2 := by
  have h1 : ∑ i, (A i).indicator (fun _ => (1:ℝ)) x ≤ 1 := by
    rcases hit hd x with h | ⟨i, hi, h⟩
    · simp [h]
    · rw [Finset.sum_eq_single i (fun j _ hj => by simp [h j hj]) (by simp)]; simp [hi]
  have h2 : ∀ i, tick P A i x^2 ≤ (A i).indicator (fun _ => (1:ℝ)) x + P.real (A i) := fun i => by
    have a := measureReal_nonneg (μ := P) (s := A i)
    have b := measureReal_le_one (μ := P) (s := A i)
    unfold tick
    by_cases hx : x ∈ A i <;> simp [hx] <;> nlinarith
  refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
  rw [Finset.sum_add_distrib]
  linarith [mass_sum (P := P) hA hd]

theorem next_eq (S : Fin l → ℝ) (x : ℝ) : nextTerm P A S x =
    (∑ i, S i * (A i).indicator (fun _ => (1:ℝ)) x) - ∑ i, S i * P.real (A i) := by
  unfold nextTerm tick
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem centred_moments {H : ℝ → ℝ} (j1 : Integrable H P) (j2 : Integrable (fun x => H x^2) P)
    (j4 : Integrable (fun x => H x^4) P) {b : ℝ} (hb : ∫ x, H x ∂P = b) :
    ∫ x, (H x - b) ∂P = 0 ∧ ∫ x, (H x - b)^2 ∂P = ∫ x, H x^2 ∂P - b^2 ∧
      ∫ x, (H x - b)^4 ∂P ≤ 8*∫ x, H x^4 ∂P + 8*b^4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_sub j1 (integrable_const _), hb]; simp
  · have e : ∀ x, (H x - b)^2 = H x^2 - 2*b*H x + b^2 := fun x => by ring
    simp only [e]
    have := integral_add (j2.sub (j1.const_mul (2*b))) (integrable_const (b^2))
    simp only [Pi.sub_apply] at this
    rw [this, integral_sub j2 (j1.const_mul _), integral_const_mul, hb]
    simp only [integral_const, probReal_univ, one_smul]; ring
  · have hle : ∀ x, (H x - b)^4 ≤ 8*H x^4 + 8*b^4 := fun x => by
      nlinarith [mul_nonneg (sq_nonneg (H x + b)) (sq_nonneg (H x - b)),
        mul_nonneg (sq_nonneg (H x + b)) (sq_nonneg (H x + b)), sq_nonneg (H x^2 - b^2),
        sq_nonneg ((H x + b)^2)]
    have h1 := integral_mono_of_nonneg (μ := P) (f := fun x => (H x - b)^4)
      (g := fun x => 8*H x^4 + 8*b^4) (ae_of_all _ fun x => by positivity)
      ((j4.const_mul 8).add (integrable_const (8*b^4))) (ae_of_all P hle)
    refine h1.trans_eq ?_
    rw [integral_add (j4.const_mul 8) (integrable_const _), integral_const_mul]
    simp

theorem next_moments (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hp : ∀ i, P.real (A i) ≤ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Fin l → ℝ) :
    ∫ x, nextTerm P A S x ∂P = 0 ∧ ∫ x, nextTerm P A S x^2 ∂P ≤ p*∑ i, S i^2 ∧
      ∫ x, nextTerm P A S x^4 ∂P ≤ 16*p*(∑ i, S i^2)^2 := by
  have i0 : ∀ i, Integrable ((A i).indicator fun _ => (1:ℝ)) P := fun i =>
    (integrable_const _).indicator (hA i)
  have iT : ∀ T : Fin l → ℝ, Integrable (fun x => ∑ i, T i * (A i).indicator (fun _ => (1:ℝ)) x) P :=
    fun T => integrable_finsetSum _ fun i _ => (i0 i).const_mul _
  have eT : ∀ T : Fin l → ℝ, ∫ x, ∑ i, T i * (A i).indicator (fun _ => (1:ℝ)) x ∂P =
      ∑ i, T i * P.real (A i) := fun T => by
    rw [integral_finsetSum _ fun i _ => (i0 i).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_indicator_const _ (hA i), smul_eq_mul, mul_one]
  have q0 := fun i => measureReal_nonneg (μ := P) (s := A i)
  set b := ∑ i, S i * P.real (A i) with hb
  have s0 : 0 ≤ ∑ i, S i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have b1 : ∑ i, S i^2 * P.real (A i) ≤ p*∑ i, S i^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hp i) (sq_nonneg _)
  have b2 : b^2 ≤ ∑ i, S i^2 * P.real (A i) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => S i * √(P.real (A i)))
      fun i => √(P.real (A i))
    simp only [mul_pow, Real.sq_sqrt (q0 _), mul_assoc, Real.mul_self_sqrt (q0 _)] at this
    refine this.trans (mul_le_of_le_one_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (q0 i)) (mass_sum hA hd))
  have b3 : ∑ i, S i^4 * P.real (A i) ≤ p*(∑ i, S i^2)^2 := by
    have h1 : ∑ i, S i^4 ≤ (∑ i, S i^2)^2 := by
      rw [sq (∑ i, S i^2), Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => by
        rw [show S i^4 = S i^2*S i^2 by ring]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => S i^2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i)
      (by positivity : 0 ≤ S i^4)).trans ?_
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 hp0
  have hn : ∀ x, nextTerm P A S x = (∑ i, S i * (A i).indicator (fun _ => (1:ℝ)) x) - b :=
    next_eq S
  have e2 := fun x => hit_sum hd S x two_ne_zero
  have e4 := fun x => hit_sum hd S x four_ne_zero
  have m1 := eT S
  have m2 := eT fun i => S i^2
  have m4 := eT fun i => S i^4
  have j1 := iT S
  have j2 := iT fun i => S i^2
  have j4 := iT fun i => S i^4
  simp only [← e2] at m2 j2
  simp only [← e4] at m4 j4
  obtain ⟨c1, c2, c4⟩ := centred_moments j1 j2 j4 m1
  simp only [hn]
  refine ⟨c1, ?_, c4.trans ?_⟩
  · rw [c2, m2]; linarith [sq_nonneg b]
  · rw [m4]
    have h1 : b^4 ≤ p*(∑ i, S i^2)^2 := by
      calc b^4 = (b^2)^2 := by ring
        _ ≤ (p*∑ i, S i^2)^2 := pow_le_pow_left₀ (sq_nonneg _) (b2.trans b1) 2
        _ = p*(p*(∑ i, S i^2)^2) := by ring
        _ ≤ 1*(p*(∑ i, S i^2)^2) := mul_le_mul_of_nonneg_right hp1 (by positivity)
        _ = _ := one_mul _
    linarith

theorem next_int (hA : ∀ i, MeasurableSet (A i)) (S : Fin l → ℝ) (k : ℕ) :
    Integrable (fun x => nextTerm P A S x^k) P := by
  have hm : Measurable (nextTerm P A S) :=
    Finset.measurable_sum _ fun i _ => (tick_meas hA i).const_mul _
  refine Integrable.of_bound (hm.pow_const k).aestronglyMeasurable ((∑ i, |S i|)^k)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  have a := measureReal_nonneg (μ := P) (s := A i)
  have b := measureReal_le_one (μ := P) (s := A i)
  unfold tick
  by_cases hx : x ∈ A i <;> simp only [hx, indicator_of_mem, indicator_of_notMem,
    not_false_eq_true] <;> rw [abs_le] <;> constructor <;> linarith

theorem next_fourth (hA : ∀ i, MeasurableSet (A i)) (S : Fin l → ℝ)
    (h0 : ∫ x, nextTerm P A S x ∂P = 0) (W : ℝ) : ∫ x, (W + 2*nextTerm P A S x)^4 ∂P ≤
      W^4 + 40*W^2*∫ x, nextTerm P A S x^2 ∂P + 32*∫ x, nextTerm P A S x^4 ∂P := by
  have i1 : Integrable (nextTerm P A S) P := by simpa using next_int hA S 1
  have i2 := next_int (P := P) hA S 2
  have i4 := next_int (P := P) hA S 4
  generalize nextTerm P A S = D at *
  have hle : ∀ x, (W + 2*D x)^4 ≤ ((W^4 + 8*W^3*D x) + 40*W^2*D x^2) + 32*D x^4 := fun x => by
    nlinarith [mul_nonneg (sq_nonneg (D x)) (sq_nonneg (W - D x))]
  have h1 := integral_mono_of_nonneg (μ := P) (ae_of_all _ fun x => by positivity)
    ((((integrable_const (W^4)).add (i1.const_mul (8*W^3))).add (i2.const_mul (40*W^2))).add
      (i4.const_mul 32)) (ae_of_all P hle)
  refine h1.trans_eq ?_
  have a1 := integral_add (((integrable_const (W^4)).add (i1.const_mul (8*W^3))).add
    (i2.const_mul (40*W^2))) (i4.const_mul 32)
  have a2 := integral_add ((integrable_const (μ := P) (W^4)).add (i1.const_mul (8*W^3)))
    (i2.const_mul (40*W^2))
  have a3 := integral_add (integrable_const (μ := P) (W^4)) (i1.const_mul (8*W^3))
  simp only [Pi.add_apply] at a1 a2 a3 ⊢
  rw [a1, a2, a3, integral_const_mul, integral_const_mul, integral_const_mul, h0]
  simp

/-- One more observation. -/
theorem offDiag_snoc (X : Fin (n+1) → ℝ) : offDiag P A X =
    offDiag P A (fun i : Fin n => X i.castSucc) +
      2*nextTerm P A (tickSum P A fun i : Fin n => X i.castSucc) (X (Fin.last n)) := by
  unfold offDiag nextTerm tickSum
  rw [Finset.mul_sum]
  simp only [Fin.sum_univ_castSucc, add_sq, Finset.sum_add_distrib]
  have : ∀ i, 2*((∑ a : Fin n, tick P A i (X a.castSucc)) * tick P A i (X (Fin.last n))) =
      2*(∑ a : Fin n, tick P A i (X a.castSucc)) * tick P A i (X (Fin.last n)) := fun i => by ring
  simp only [this]; ring

theorem tickSum_sq_le (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (X : Fin n → ℝ) : ∑ i, tickSum P A X i^2 ≤ |offDiag P A X| + 2*n := by
  have h1 : ∑ a, ∑ i, tick P A i (X a)^2 ≤ 2*n := by
    refine (Finset.sum_le_sum fun a _ => tick_sq hA hd (X a)).trans_eq ?_
    simp [mul_comm]
  have := le_abs_self (offDiag P A X)
  have e : offDiag P A X = ∑ i, tickSum P A X i^2 - ∑ a, ∑ i, tick P A i (X a)^2 := rfl
  linarith

theorem tickSum_meas (hA : ∀ i, MeasurableSet (A i)) (i : Fin l) :
    Measurable fun X : Fin n → ℝ => tickSum P A X i :=
  Finset.measurable_sum _ fun a _ => (tick_meas hA i).comp (measurable_pi_apply a)

theorem offDiag_meas (hA : ∀ i, MeasurableSet (A i)) :
    Measurable fun X : Fin n → ℝ => offDiag P A X :=
  (Finset.measurable_sum _ fun i _ => (tickSum_meas hA i).pow_const 2).sub
    (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun i _ =>
      ((tick_meas hA i).comp (measurable_pi_apply a)).pow_const 2)

theorem tick_bound (i : Fin l) (x : ℝ) : |tick P A i x| ≤ 1 := by
  have a := measureReal_nonneg (μ := P) (s := A i)
  have b := measureReal_le_one (μ := P) (s := A i)
  unfold tick
  by_cases hx : x ∈ A i <;> simp only [hx, indicator_of_mem, indicator_of_notMem,
    not_false_eq_true] <;> rw [abs_le] <;> constructor <;> linarith

theorem offDiag_bound (X : Fin n → ℝ) : |offDiag P A X| ≤ l*n^2 + l*n := by
  have h1 : ∀ i, |tickSum P A X i| ≤ n := fun i =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ =>
      tick_bound i (X a)).trans_eq (by simp))
  have h2 : ∑ i, tickSum P A X i^2 ≤ l*n^2 :=
    (Finset.sum_le_sum fun i _ => sq_le_sq' (abs_le.mp (h1 i)).1 (abs_le.mp (h1 i)).2).trans_eq
      (by simp)
  have h3 : ∑ a, ∑ i, tick P A i (X a)^2 ≤ l*n :=
    (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ =>
      (sq_le_one_iff_abs_le_one _).mpr (tick_bound i (X a))).trans_eq (by simp [mul_comm])
  have h4 : 0 ≤ ∑ i, tickSum P A X i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h5 : 0 ≤ ∑ a, ∑ i, tick P A i (X a)^2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold offDiag
  rw [abs_le]; constructor <;> linarith

/-- The fourth moment of a step of the recursion. -/
theorem step_ineq {W d2 d4 V N : ℝ} (hN : 1 ≤ N) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpN : 1 ≤ N*p)
    (hV0 : 0 ≤ V) (hV : V ≤ |W| + 2*N) (h2 : d2 ≤ p*V) (h4 : d4 ≤ 16*p*V^2) :
    W^4 + 40*W^2*d2 + 32*d4 ≤ W^4 + 6000*(W^4/N + p^2*N^3) := by
  have hN0 : 0 < N := by linarith
  set w := |W|
  have w0 : 0 ≤ w := abs_nonneg W
  have e2 : W^2 = w^2 := (sq_abs W).symm
  have e4 : W^4 = w^4 := by rw [show W^4 = (W^2)^2 by ring, e2]; ring
  have k1 : W^2*d2 ≤ p*w^3 + 2*(p*N*w^2) := by
    calc _ ≤ w^2*(p*(w+2*N)) := by
          rw [e2]; exact mul_le_mul_of_nonneg_left (h2.trans (by gcongr)) (by positivity)
      _ = _ := by ring
  have k2 : d4 ≤ 32*(p*w^2) + 128*(p*N^2) := by
    have : V^2 ≤ 2*w^2 + 8*N^2 := by nlinarith [sq_nonneg (w - 2*N), pow_le_pow_left₀ hV0 hV 2]
    calc _ ≤ 16*p*(2*w^2 + 8*N^2) := h4.trans (by gcongr)
      _ = _ := by ring
  have q : ∀ x : ℝ, 0 ≤ x → w^2*x ≤ w^4/N + x^2*N := fun x _ => by
    have : 0 ≤ (w^2 - x*N)^2/N := by positivity
    have e : (w^2 - x*N)^2/N = w^4/N - 2*(w^2*x) + x^2*N := by field_simp; ring
    have := mul_nonneg (sq_nonneg w) (by assumption : 0 ≤ x)
    linarith
  have r1 : p*N*w^2 ≤ w^4/N + p^2*N^3 := by
    have := q (p*N) (by positivity)
    calc _ = w^2*(p*N) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have r2 : p*w^3 ≤ w^4/N + p*N*w^2 := by
    have : 0 ≤ (w^2 - p*N*w)^2/N := by positivity
    have e : (w^2 - p*N*w)^2/N = w^4/N - 2*(p*w^3) + p*(p*N*w^2) := by field_simp; ring
    have h3 : p*(p*N*w^2) ≤ 1*(p*N*w^2) := by gcongr
    have : 0 ≤ p*w^3 := by positivity
    linarith
  have r3 : p*w^2 ≤ p*N*w^2 := by
    have := mul_le_mul_of_nonneg_left hN (show 0 ≤ p*w^2 by positivity)
    linarith
  have r4 : p*N^2 ≤ p^2*N^3 := by
    have := mul_le_mul_of_nonneg_left hpN (show 0 ≤ p*N^2 by positivity)
    linarith
  have z1 : 0 ≤ w^4/N := by positivity
  have z2 : 0 ≤ p^2*N^3 := by positivity
  rw [e4]
  linarith

theorem offDiag_step (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hp : ∀ i, P.real (A i) ≤ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {N : ℝ} (hN : 1 ≤ N) (hn : n ≤ N)
    (hpN : 1 ≤ N*p) :
    ∫ X : Fin (n+1) → ℝ, offDiag P A X^4 ∂(Measure.pi fun _ => P) ≤
      (1 + 6000/N)*(∫ X : Fin n → ℝ, offDiag P A X^4 ∂(Measure.pi fun _ => P)) +
        6000*(p^2*N^3) := by
  have hN0 : 0 < N := by linarith
  let Q := Measure.pi fun _ : Fin n => P
  let G : ℝ → (Fin n → ℝ) → ℝ := fun x Y => offDiag P A Y + 2*nextTerm P A (tickSum P A Y) x
  have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) (Fin.last n))
  have e1 : ∀ X : Fin (n+1) → ℝ, offDiag P A X =
      Function.uncurry G (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n) X) := fun X => by
    rw [offDiag_snoc]
    simp [G, MeasurableEquiv.piFinSuccAbove]
    rfl
  have hGm : Measurable (Function.uncurry G) := by
    refine ((offDiag_meas hA).comp measurable_snd).add (Measurable.const_mul ?_ 2)
    exact Finset.measurable_sum _ fun i _ => ((tickSum_meas hA i).comp measurable_snd).mul
      ((tick_meas hA i).comp measurable_fst)
  have hGb : ∀ z, |Function.uncurry G z| ≤ l*(n+1:ℕ)^2 + l*(n+1:ℕ) := fun z => by
    obtain ⟨X, rfl⟩ := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).surjective z
    rw [← e1]; exact offDiag_bound X
  have hGi : Integrable (fun z => Function.uncurry G z^4) (P.prod Q) :=
    Integrable.of_bound (hGm.pow_const 4).aestronglyMeasurable ((l*(n+1:ℕ)^2 + l*(n+1:ℕ))^4)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hGb z) 4)
  simp only [e1]
  rw [hE.integral_comp' (g := fun z => Function.uncurry G z^4)]
  have hWi : Integrable (fun Y => offDiag P A Y^4) Q :=
    Integrable.of_bound ((offDiag_meas hA).pow_const 4).aestronglyMeasurable ((l*n^2 + l*n)^4)
      (ae_of_all _ fun Y => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (offDiag_bound Y) 4)
  have inner : ∀ Y, ∫ x, Function.uncurry G (x, Y)^4 ∂P ≤
      (1 + 6000/N)*offDiag P A Y^4 + 6000*(p^2*N^3) := fun Y => by
    obtain ⟨m1, m2, m4⟩ := next_moments (P := P) hA hd hp hp0 hp1 (tickSum P A Y)
    refine (next_fourth hA (tickSum P A Y) m1 (offDiag P A Y)).trans ?_
    refine (step_ineq hN hp0 hp1 hpN (Finset.sum_nonneg fun i _ => sq_nonneg _)
      ((tickSum_sq_le hA hd Y).trans (by linarith)) m2 m4).trans_eq (by ring)
  have h1 : ∫ z, Function.uncurry G z^4 ∂(P.prod Q) =
      ∫ Y, ∫ x, Function.uncurry G (x, Y)^4 ∂P ∂Q := integral_prod_symm _ hGi
  refine h1.le.trans ((integral_mono hGi.integral_prod_right
    ((hWi.const_mul (1 + 6000/N)).add (integrable_const (6000*(p^2*N^3)))) inner).trans_eq ?_)
  have h2 := integral_add (hWi.const_mul (1 + 6000/N)) (integrable_const (μ := Q) (6000*(p^2*N^3)))
  simp only [Pi.add_apply] at h2 ⊢
  rw [h2, integral_const_mul]
  simp [Q]

/-- **The sum of squared count errors without its diagonal part** has a fourth moment of order
(p n²)². -/
theorem offDiag_fourth (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hp : ∀ i, P.real (A i) ≤ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n) (hpn : 1 ≤ n*p) :
    ∫ X : Fin n → ℝ, offDiag P A X^4 ∂(Measure.pi fun _ => P) ≤ Real.exp 6000*(p^2*n^4) := by
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0:ℝ) < n := by linarith
  have key : ∀ m ≤ n, ∫ X : Fin m → ℝ, offDiag P A X^4 ∂(Measure.pi fun _ => P) + p^2*n^4 ≤
      (1 + 6000/n)^m*(p^2*n^4) := by
    intro m
    induction m with
    | zero => intro _; simp [offDiag, tickSum]
    | succ m ih =>
      intro hm
      have h1 := offDiag_step (n := m) hA hd hp hp0 hp1 hN
        (by exact_mod_cast (Nat.le_succ m).trans hm) hpn
      have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ 1 + 6000/(n:ℝ) by positivity)
      have e : (1 + 6000/(n:ℝ))*(p^2*n^4) = p^2*n^4 + 6000*(p^2*n^3) := by field_simp
      rw [pow_succ' (1 + 6000/(n:ℝ)) m, mul_assoc]
      rw [mul_add, e] at h2
      generalize (1 + 6000/(n:ℝ))*_ = u at *
      linarith
  have h1 := key n le_rfl
  have h2 : (1 + 6000/(n:ℝ))^n ≤ Real.exp 6000 := by
    have := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (6000/(n:ℝ))) n
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hN0.ne'] at this
    linarith [add_comm (1:ℝ) (6000/n), this, congrArg (·^n) (add_comm (1:ℝ) (6000/n))]
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ p^2*(n:ℝ)^4 by positivity)
  linarith [show 0 ≤ p^2*(n:ℝ)^4 by positivity]

end OracleCount.CountCurve
