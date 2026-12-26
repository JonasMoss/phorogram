module

public import Mathlib

/-! # Fourth moments of sums and of degenerate pair sums

One observation is added at a time. If D has mean 0 given the past, then
$\mathbb E(A+D)^4\le(\sqrt{\mathbb EA^4}+4\sqrt{\mathbb ED^4})^2$. This replaces the inequality of
Giné, Latała and Zinn. -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure α} [IsProbabilityMeasure P]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}

theorem bdd_int {g : Ω → ℝ} (hg : Measurable g) {b : ℝ} (hb : ∀ x, |g x| ≤ b) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable b (.of_forall hb)

theorem step_two {A : Ω → ℝ} {D : α × Ω → ℝ} (hA : Measurable A) (hD : Measurable D) {a d : ℝ}
    (ha : ∀ ω, |A ω| ≤ a) (hd : ∀ p, |D p| ≤ d) (h0 : ∀ ω, ∫ x, D (x, ω) ∂P = 0) :
    ∫ p, (A p.2 + D p) ^ 2 ∂(P.prod μ) = ∫ ω, A ω ^ 2 ∂μ + ∫ p, D p ^ 2 ∂(P.prod μ) := by
  have i1 : Integrable (fun p : α × Ω => A p.2 ^ 2) (P.prod μ) :=
    bdd_int (b := a ^ 2) (by fun_prop) fun p => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ha _) 2
  have i2 : Integrable (fun p => D p ^ 2) (P.prod μ) :=
    bdd_int (b := d ^ 2) (by fun_prop) fun p => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hd _) 2
  have i3 : Integrable (fun p : α × Ω => A p.2 * D p) (P.prod μ) :=
    bdd_int (b := a * d) (by fun_prop) fun p => by
      rw [abs_mul]; exact mul_le_mul (ha _) (hd _) (abs_nonneg _) ((abs_nonneg _).trans (ha p.2))
  have e3 : ∫ p : α × Ω, A p.2 * D p ∂(P.prod μ) = 0 := by
    rw [integral_prod_symm _ i3]
    simp only [integral_const_mul, h0, mul_zero, integral_zero]
  have i4 : Integrable (fun p : α × Ω => A p.2 ^ 2 + 2 * (A p.2 * D p)) (P.prod μ) :=
    i1.add (i3.const_mul 2)
  calc _ = ∫ p : α × Ω, (A p.2 ^ 2 + 2 * (A p.2 * D p) + D p ^ 2) ∂(P.prod μ) := by
        congr 1; ext p; ring
    _ = _ := by
      rw [integral_add i4 i2, integral_add i1 (i3.const_mul 2), integral_const_mul, e3,
        integral_fun_snd fun ω => A ω ^ 2]
      simp

theorem step_four {A : Ω → ℝ} {D : α × Ω → ℝ} (hA : Measurable A) (hD : Measurable D) {a d : ℝ}
    (ha : ∀ ω, |A ω| ≤ a) (hd : ∀ p, |D p| ≤ d) (h0 : ∀ ω, ∫ x, D (x, ω) ∂P = 0) :
    ∫ p, (A p.2 + D p) ^ 4 ∂(P.prod μ) ≤ ∫ ω, A ω ^ 4 ∂μ +
      8 * ∫ p, A p.2 ^ 2 * D p ^ 2 ∂(P.prod μ) + 3 * ∫ p, D p ^ 4 ∂(P.prod μ) := by
  have pa (ω : Ω) (k : ℕ) : |A ω ^ k| ≤ a ^ k := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ha _) k
  have pd (p : α × Ω) (k : ℕ) : |D p ^ k| ≤ d ^ k := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hd _) k
  have im (k l : ℕ) : Integrable (fun p : α × Ω => A p.2 ^ k * D p ^ l) (P.prod μ) :=
    bdd_int (b := a ^ k * d ^ l) (by fun_prop) fun p => by
      rw [abs_mul]; exact mul_le_mul (pa _ _) (pd _ _) (abs_nonneg _) ((abs_nonneg _).trans (pa p.2 k))
  have e3 : ∫ p : α × Ω, A p.2 ^ 3 * D p ^ 1 ∂(P.prod μ) = 0 := by
    rw [integral_prod_symm _ (im 3 1)]
    simp only [pow_one, integral_const_mul, h0, mul_zero, integral_zero]
  have i1 := im 4 0
  have i2 := im 2 2
  have i3 := im 0 4
  simp only [pow_zero, mul_one, one_mul] at i1 i3
  have i5 : Integrable (fun p : α × Ω => A p.2 ^ 4 + 4 * (A p.2 ^ 3 * D p ^ 1)) (P.prod μ) :=
    i1.add ((im 3 1).const_mul 4)
  have i6 : Integrable (fun p : α × Ω => A p.2 ^ 4 + 4 * (A p.2 ^ 3 * D p ^ 1) +
      8 * (A p.2 ^ 2 * D p ^ 2)) (P.prod μ) := i5.add (i2.const_mul 8)
  have i0 : Integrable (fun p : α × Ω => (A p.2 + D p) ^ 4) (P.prod μ) :=
    bdd_int (b := (a + d) ^ 4) (by fun_prop) fun p => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add (ha _) (hd _))) 4
  calc _ ≤ ∫ p : α × Ω, (A p.2 ^ 4 + 4 * (A p.2 ^ 3 * D p ^ 1) + 8 * (A p.2 ^ 2 * D p ^ 2) +
        3 * D p ^ 4) ∂(P.prod μ) := by
        refine integral_mono i0 (i6.add (i3.const_mul 3)) fun p => ?_
        dsimp only
        nlinarith [mul_nonneg (sq_nonneg (D p)) (sq_nonneg (A p.2 - D p))]
    _ = _ := by
      rw [integral_add i6 (i3.const_mul 3), integral_add i5 (i2.const_mul 8),
        integral_add i1 ((im 3 1).const_mul 4), integral_const_mul, integral_const_mul,
        integral_const_mul, e3, integral_fun_snd fun ω => A ω ^ 4]
      simp

/-- Splitting off the first observation. -/
theorem int_succ (F : (Fin (n + 1) → α) → ℝ) : ∫ X, F X ∂(Measure.pi fun _ => P) =
    ∫ p : α × (Fin n → α), F (Fin.cons p.1 p.2) ∂(P.prod (Measure.pi fun _ => P)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) 0
  rw [← h.symm.integral_comp' (g := F)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

section
variable {φ : α → ℝ} {b : ℝ}

omit [MeasurableSpace α] in
theorem sum_abs_le (hb : ∀ x, |φ x| ≤ b) (X : Fin n → α) : |∑ i, φ (X i)| ≤ n * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun i _ => hb _).trans ?_)
  simp

theorem sum_two (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ b) (h0 : ∫ x, φ x ∂P = 0) (n : ℕ) :
    ∫ X : Fin n → α, (∑ i, φ (X i)) ^ 2 ∂(Measure.pi fun _ => P) = n * ∫ x, φ x ^ 2 ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [int_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have := step_two (P := P) (μ := Measure.pi fun _ : Fin n => P) (A := fun Y => ∑ i, φ (Y i))
      (D := fun p => φ p.1) (by fun_prop) (by fun_prop) (sum_abs_le hb) (fun p => hb _) fun _ => h0
    simp only [add_comm (φ _)]
    rw [this, ih, integral_fun_fst fun x => φ x ^ 2]
    simp; ring

theorem sum_four (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ b) (h0 : ∫ x, φ x ∂P = 0) (n : ℕ) :
    ∫ X : Fin n → α, (∑ i, φ (X i)) ^ 4 ∂(Measure.pi fun _ => P) ≤
      4 * n ^ 2 * (∫ x, φ x ^ 2 ∂P) ^ 2 + 3 * n * ∫ x, φ x ^ 4 ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [int_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have := step_four (P := P) (μ := Measure.pi fun _ : Fin n => P) (A := fun Y => ∑ i, φ (Y i))
      (D := fun p => φ p.1) (by fun_prop) (by fun_prop) (sum_abs_le hb) (fun p => hb _) fun _ => h0
    simp only [add_comm (φ _)]
    refine this.trans ?_
    have e : ∫ p : α × (Fin n → α), (∑ i, φ (p.2 i)) ^ 2 * φ p.1 ^ 2 ∂(P.prod (Measure.pi fun _ => P)) =
        n * (∫ x, φ x ^ 2 ∂P) ^ 2 := by
      have := integral_prod_mul (μ := P) (ν := Measure.pi fun _ : Fin n => P) (fun x => φ x ^ 2)
        fun Y : Fin n → α => (∑ i, φ (Y i)) ^ 2
      simp only [mul_comm (_ ^ 2) (φ _ ^ 2)]
      rw [this, sum_two hφ hb h0]; ring
    rw [e, integral_fun_fst fun x => φ x ^ 4]
    simp only [probReal_univ, one_smul]
    push_cast
    nlinarith [sq_nonneg (∫ x, φ x ^ 2 ∂P)]

end

/-- The sum over ordered pairs of different observations. -/
def pairSum (κ : α → α → ℝ) (X : Fin n → α) : ℝ := ∑ i, ∑ j, if i = j then 0 else κ (X i) (X j)

omit [MeasurableSpace α] in
theorem pairSum_cons (κ : α → α → ℝ) (x : α) (Y : Fin n → α) :
    pairSum κ (Fin.cons x Y : Fin (n + 1) → α) = pairSum κ Y + ∑ i, (κ x (Y i) + κ (Y i) x) := by
  simp only [pairSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ite_true, zero_add,
    Fin.succ_inj, (Fin.succ_ne_zero _), (Fin.succ_ne_zero _).symm, ite_false, Finset.sum_add_distrib]
  ring

omit [MeasurableSpace α] in
theorem pairSum_abs {κ : α → α → ℝ} {b : ℝ} (hb : ∀ x y, |κ x y| ≤ b) (X : Fin n → α) :
    |pairSum κ X| ≤ n * (n * b) := by
  have h0 (i : Fin n) : 0 ≤ b := (abs_nonneg _).trans (hb (X i) (X i))
  have h1 (i : Fin n) : |∑ j, if i = j then 0 else κ (X i) (X j)| ≤ n * b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ b fun j _ => ?_).trans (by simp))
    split_ifs
    · simpa using h0 i
    · exact hb _ _
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (n * b) fun i _ => h1 i).trans (by simp))

/-- **Fourth moment of a degenerate pair sum.** -/
theorem pair_four {κ : α → α → ℝ} (hκ : Measurable (Function.uncurry κ)) {b R M : ℝ}
    (hb : ∀ x y, |κ x y| ≤ b) (h1 : ∀ y, ∫ x, κ x y ∂P = 0) (h2 : ∀ x, ∫ y, κ x y ∂P = 0)
    (hR : ∀ x, ∫ y, (κ x y + κ y x) ^ 2 ∂P ≤ R) (hM : ∀ x, ∫ y, (κ x y + κ y x) ^ 4 ∂P ≤ M) (N : ℕ) :
    ∫ X : Fin N → α, pairSum κ X ^ 4 ∂(Measure.pi fun _ => P) ≤
      16 * N ^ 2 * (4 * N ^ 2 * R ^ 2 + 3 * N * M) := by
  have hms (x : α) : Measurable fun y => κ x y + κ y x :=
    (hκ.comp measurable_prodMk_left).add (hκ.comp measurable_prodMk_right)
  have hiL (y : α) : Integrable (fun x => κ x y) P :=
    bdd_int (hκ.comp measurable_prodMk_right) fun x => hb x y
  have hiR (x : α) : Integrable (fun y => κ x y) P :=
    bdd_int (hκ.comp measurable_prodMk_left) fun y => hb x y
  have hs0 (x : α) : ∫ y, (κ x y + κ y x) ∂P = 0 := by
    rw [integral_add (hiR x) (hiL x), h1, h2, add_zero]
  obtain ⟨x₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure P
  have hR0 : 0 ≤ R := (integral_nonneg fun _ => sq_nonneg _).trans (hR x₀)
  have hM0 : 0 ≤ M := (integral_nonneg fun _ => by positivity).trans (hM x₀)
  set B := 4 * (N:ℝ) ^ 2 * R ^ 2 + 3 * N * M with hB
  have hB0 : 0 ≤ B := by positivity
  have hpm (n : ℕ) : Measurable fun Y : Fin n → α => pairSum κ Y := by
    unfold pairSum
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const
    · have h3 : Measurable fun Y : Fin n → α => (Y i, Y j) := by fun_prop
      exact hκ.comp h3
  have key (n : ℕ) (hn : n ≤ N) :
      √(∫ X : Fin n → α, pairSum κ X ^ 4 ∂(Measure.pi fun _ => P)) ≤ 4 * n * √B := by
    induction n with
    | zero => simp [pairSum]
    | succ n ih =>
      have ih := ih (by omega)
      set μ : Measure (Fin n → α) := Measure.pi fun _ => P
      set a := ∫ X, pairSum κ X ^ 4 ∂μ
      have ha : 0 ≤ a := integral_nonneg fun _ => by positivity
      set D : α × (Fin n → α) → ℝ := fun p => ∑ i, (κ p.1 (p.2 i) + κ (p.2 i) p.1) with hD
      have hDm : Measurable D := by
        refine Finset.measurable_fun_sum _ fun i _ => ?_
        have h3 : Measurable fun p : α × (Fin n → α) => p.2 i := by fun_prop
        exact (hκ.comp (measurable_fst.prodMk h3)).add (hκ.comp (h3.prodMk measurable_fst))
      have hbs (x y : α) : |κ x y + κ y x| ≤ 2 * b :=
        (abs_add_le _ _).trans (by linarith [hb x y, hb y x])
      have hDb (p : α × (Fin n → α)) : |D p| ≤ n * (2 * b) := sum_abs_le (hbs p.1) p.2

      have hD0 (Y : Fin n → α) : ∫ x, D (x, Y) ∂P = 0 := by
        simp only [D]
        have h4 (y : α) : Integrable (fun x => κ x y + κ y x) P := (hiL y).add (hiR y)
        rw [integral_finsetSum _ fun i _ => h4 (Y i)]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_add (hiL _) (hiR _), h1, h2, add_zero]
      have hDi : Integrable (fun p => D p ^ 4) (P.prod μ) :=
        bdd_int (b := (n * (2 * b)) ^ 4) (hDm.pow_const 4) fun p => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hDb _) 4
      have hD4 : ∫ p, D p ^ 4 ∂(P.prod μ) ≤ B := by
        rw [integral_prod _ hDi]
        have h3 (x : α) : ∫ Y, D (x, Y) ^ 4 ∂μ ≤ B := by
          refine (sum_four (hms x) (hbs x) (hs0 x) n).trans ?_
          have hnN : (n:ℝ) ≤ N := by exact_mod_cast (by omega : n ≤ N)
          have h4 : (∫ y, (κ x y + κ y x) ^ 2 ∂P) ^ 2 ≤ R ^ 2 :=
            pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) (hR x) 2
          rw [hB]
          gcongr
          exact hM x
        calc _ ≤ ∫ _, B ∂P := integral_mono hDi.integral_prod_left (integrable_const _) h3
          _ = B := by simp
      set c := ∫ p, D p ^ 4 ∂(P.prod μ)
      have hc : 0 ≤ c := integral_nonneg fun _ => by positivity
      have hcs : ∫ p : α × (Fin n → α), pairSum κ p.2 ^ 2 * D p ^ 2 ∂(P.prod μ) ≤ √a * √c := by
        have hA2 : ∀ p : α × (Fin n → α), |pairSum κ p.2 ^ 2| ≤ (n * (n * b)) ^ 2 := fun p => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (pairSum_abs hb _) 2
        have hD2 : ∀ p, |D p ^ 2| ≤ (n * (2 * b)) ^ 2 := fun p => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hDb _) 2
        have m1 : MemLp (fun p : α × (Fin n → α) => pairSum κ p.2 ^ 2) (ENNReal.ofReal 2) (P.prod μ) :=
          MemLp.of_bound (((hpm n).comp measurable_snd).pow_const 2).aestronglyMeasurable _
            (.of_forall hA2)
        have m2 : MemLp (fun p => D p ^ 2) (ENNReal.ofReal 2) (P.prod μ) :=
          MemLp.of_bound (hDm.pow_const 2).aestronglyMeasurable _ (.of_forall hD2)
        have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
          (by constructor <;> norm_num) (.of_forall fun _ => sq_nonneg _)
          (.of_forall fun _ => sq_nonneg _) m1 m2
        refine h.trans_eq ?_
        rw [sqrt_eq_rpow, sqrt_eq_rpow]
        congr 2
        · have := integral_fun_snd (μ := P) (ν := μ) fun Y => pairSum κ Y ^ 4
          simp only [probReal_univ, one_smul] at this
          refine Eq.trans ?_ this
          congr 1; ext p; simp only [rpow_two]; ring
        · congr 1; ext p; simp only [rpow_two]; ring
      have h5 := step_four (P := P) (μ := μ) (A := fun Y => pairSum κ Y) (hpm n) hDm (pairSum_abs hb)
        hDb hD0
      have h6 : ∫ X : Fin (n + 1) → α, pairSum κ X ^ 4 ∂(Measure.pi fun _ => P) ≤ (√a + 4 * √c) ^ 2 := by
        rw [int_succ]
        simp only [pairSum_cons]
        refine h5.trans ?_
        have q1 : √a ^ 2 = a := sq_sqrt ha
        have q2 : √c ^ 2 = c := sq_sqrt hc
        nlinarith
      have h7 := sqrt_le_sqrt h6
      rw [sqrt_sq (by positivity)] at h7
      have h8 := sqrt_le_sqrt hD4
      push_cast
      linarith
  have h := key N le_rfl
  have h0 : 0 ≤ ∫ X : Fin N → α, pairSum κ X ^ 4 ∂(Measure.pi fun _ => P) :=
    integral_nonneg fun _ => by positivity
  have := pow_le_pow_left₀ (sqrt_nonneg _) h 2
  rw [sq_sqrt h0, mul_pow, sq_sqrt hB0] at this
  linarith

end OracleCount.RegularSecond.Spline
