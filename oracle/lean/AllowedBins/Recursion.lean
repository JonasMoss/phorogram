module
public import AllowedBins.Tail
public import AllowedBins.Cells
import Mathlib.Tactic

/-! One bound for the noise of all partitions made by halving. Let S be the scaled squared noise of
a cell. The recursion Z = exp(S/2-K) + Z' Z'' dominates the product of exp(S/2-K) over the cells of
every such partition, and its Poisson mean is at most 1/2 when K is large. -/
open Set MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open PseudoRegular

/-- The largest squared count error over prefixes of [a,b), divided by 16Mn(b-a). -/
def cellNoise (μ : Measure ℝ) (M : ℝ) (n : ℕ) (a b : ℝ) (w : Batch) : ℝ :=
  swing μ n a b w^2/(16*(M*n*(b-a)))

def gain (μ : Measure ℝ) (M : ℝ) (n N : ℕ) (K a b : ℝ) (w : Batch) : ℝ :=
  exp (min (cellNoise μ M n a b w) N/2 - K)

def Z (μ : Measure ℝ) (M : ℝ) (n N : ℕ) (K : ℝ) : ℕ → ℝ → ℝ → Batch → ℝ
  | 0, l, h => gain μ M n N K l (l+h)
  | d+1, l, h => fun w => gain μ M n N K l (l+h) w +
      Z μ M n N K d l (h/2) w * Z μ M n N K d (l+h/2) (h/2) w

/-- Some cell of the first d halvings has noise at least N. -/
def Rough (μ : Measure ℝ) (M : ℝ) (n N : ℕ) : ℕ → ℝ → ℝ → Set Batch
  | 0, l, h => {w | (N:ℝ) ≤ cellNoise μ M n l (l+h) w}
  | d+1, l, h => {w | (N:ℝ) ≤ cellNoise μ M n l (l+h) w} ∪
      (Rough μ M n N d l (h/2) ∪ Rough μ M n N d (l+h/2) (h/2))

variable {μ : Measure ℝ} {M K a b l h : ℝ} {n N d : ℕ} {p : ℝ → ℝ → Prop}

theorem Z_pos (w : Batch) : 0 < Z μ M n N K d l h w := by
  induction d generalizing l h with
  | zero => exact exp_pos _
  | succ d ih => exact add_pos (exp_pos _) (mul_pos ih ih)

theorem prod_le (hh : 0 < h) (w : Batch) :
    ∏ e ∈ build p d l h, gain μ M n N K e.1 e.2 w ≤ Z μ M n N K d l h w := by
  induction d generalizing l h with
  | zero => simp [build, Z]
  | succ d ih =>
    have h2 := half_pos hh
    by_cases hp : p l h
    · rw [build, ite_eq_left hp, Finset.prod_union (build_disjoint hh)]
      refine (mul_le_mul (ih h2) (ih h2) (Finset.prod_nonneg fun _ _ => (exp_pos _).le)
        (Z_pos w).le).trans (le_add_of_nonneg_left (exp_pos _).le)
    · rw [build_stop hp, Finset.prod_singleton]
      exact le_add_of_nonneg_right (mul_pos (Z_pos w) (Z_pos w)).le

theorem not_rough {w : Batch} (hw : w ∉ Rough μ M n N d l h) :
    ∀ e ∈ build p d l h, cellNoise μ M n e.1 e.2 w < N := by
  induction d generalizing l h with
  | zero =>
    intro e he
    rw [build, Finset.mem_singleton] at he
    subst he
    exact not_le.1 hw
  | succ d ih =>
    simp only [Rough, mem_union, not_or] at hw
    unfold build
    split_ifs
    · intro e he
      rcases Finset.mem_union.1 he with he | he
      · exact ih hw.2.1 e he
      · exact ih hw.2.2 e he
    · intro e he
      rw [Finset.mem_singleton] at he
      subst he
      exact not_le.1 hw.1

theorem Z_zone (hh : 0 < h) (hl : a ≤ l) (hr : l+h ≤ b) :
    Measurable[zone a b] (Z μ M n N K d l h) := by
  have m (l h : ℝ) (hh : 0 < h) (hl : a ≤ l) (hr : l+h ≤ b) :
      Measurable[zone a b] (gain μ M n N K l (l+h)) := by
    have h1 := zone_swing (μ := μ) (n := n) hl (by linarith) hr
    exact (show Measurable fun s : ℝ => exp (min (s^2/(16*(M*n*(l+h-l)))) (N:ℝ)/2-K) by
      fun_prop).comp h1
  induction d generalizing l h with
  | zero => exact m l h hh hl hr
  | succ d ih =>
    have h2 := half_pos hh
    exact Measurable.add (m l h hh hl hr) (Measurable.mul
      (ih h2 hl (by linarith)) (ih h2 (by linarith) (by linarith)))

/-- μ has at most mass M(r-l) on [l,r) inside [0,1]. -/
def MassBound (μ : Measure ℝ) (M : ℝ) : Prop :=
  ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → μ.real (Ico l r) ≤ M*(r-l)

variable [IsProbabilityMeasure μ]

theorem cell_tail (hμ : MassBound μ M) (hl : 0 ≤ l) (hh : 0 < h) (hr : l+h ≤ 1)
    (hN : (N:ℝ) ≤ M*n*h) {x : ℝ} (hx : 0 < x) (hxN : x ≤ N) :
    (poissonSample μ n).real {w | x ≤ cellNoise μ M n l (l+h) w} ≤ 2*exp (-x) := by
  have h1 := swing_tail (n := n) (v := M*n*h) (x := x) (M := M) (μ := μ) (a := l) (b := l+h)
    (by linarith) (fun s t hs hst ht => hμ s t (hl.trans hs) hst (ht.trans hr)) hx (hxN.trans hN)
    (by
      have := mul_le_mul_of_nonneg_left (hμ l (l+h) hl (by linarith) hr) (Nat.cast_nonneg (α := ℝ) n)
      linarith)
  simpa only [cellNoise, add_sub_cancel_left] using h1

omit [IsProbabilityMeasure μ] in
theorem cellNoise_meas : Measurable (cellNoise μ M n a b) := by
  have := swing_meas μ n a b
  unfold cellNoise
  fun_prop

omit [IsProbabilityMeasure μ] in
theorem cellNoise_nonneg (hM : 0 ≤ M) (hab : a ≤ b) (w : Batch) : 0 ≤ cellNoise μ M n a b w := by
  have := sub_nonneg.2 hab
  unfold cellNoise
  positivity

/-- The price per cell that makes the recursion converge. -/
def Enough (K : ℝ) : Prop := 2*exp (1/2)/(1-exp (-(1/2)))*exp (-K) ≤ 1/4

theorem enough_exists : ∃ K, 0 ≤ K ∧ Enough K := by
  have h1 := (tendsto_exp_neg_atTop_nhds_zero.const_mul (2*exp (1/2)/(1-exp (-(1/2)))))
  rw [mul_zero] at h1
  obtain ⟨K, h2, h3⟩ := ((h1.eventually_le_const (show (0:ℝ) < 1/4 by norm_num)).and
    (Filter.eventually_ge_atTop 0)).exists
  exact ⟨K, h3, h2⟩

theorem Z_mean (hμ : MassBound μ M) (hM : 0 ≤ M) (hK : Enough K) (hl : 0 ≤ l) (hh : 0 < h)
    (hr : l+h ≤ 1) (hN : (N:ℝ) ≤ M*n*(h/2^d)) :
    Integrable (Z μ M n N K d l h) (poissonSample μ n) ∧
      ∫ w, Z μ M n N K d l h w ∂poissonSample μ n ≤ 1/2 := by
  have g1 {l h : ℝ} (hl : 0 ≤ l) (hh : 0 < h) (hr : l+h ≤ 1) (hN : (N:ℝ) ≤ M*n*h) :
      Integrable (gain μ M n N K l (l+h)) (poissonSample μ n) ∧
      ∫ w, gain μ M n N K l (l+h) w ∂poissonSample μ n ≤ 1/4 := by
    have hm := cellNoise_meas (μ := μ) (M := M) (n := n) (a := l) (b := l+h)
    have h0 := cellNoise_nonneg (μ := μ) (n := n) hM (show l ≤ l+h by linarith)
    constructor
    · refine Integrable.of_bound (C := exp (N/2-K)) ?_ (ae_of_all _ fun w => ?_)
      · unfold gain; exact Measurable.aestronglyMeasurable (by fun_prop)
      · rw [gain, Real.norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.2 (by linarith [min_le_right (cellNoise μ M n l (l+h) w) (N:ℝ)])
    · have h1 := trunc_moment (P := poissonSample μ n) hm h0 N
        fun x hx hxN => cell_tail hμ hl hh hr hN hx hxN
      simp only [gain, sub_eq_add_neg _ K, exp_add]
      rw [integral_mul_const]
      exact (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans hK
  induction d generalizing l h with
  | zero =>
    obtain ⟨h1, h2⟩ := g1 hl hh hr (by simpa using hN)
    exact ⟨h1, h2.trans (by norm_num)⟩
  | succ d ih =>
    have h2 := half_pos hh
    have hN' : (N:ℝ) ≤ M*n*(h/2/2^d) := by rwa [div_div, ← pow_succ']
    have hN2 : (N:ℝ) ≤ M*n*h := hN.trans (by
      refine mul_le_mul_of_nonneg_left (div_le_self hh.le (one_le_pow₀ one_le_two)) (by positivity))
    obtain ⟨a1, a2⟩ := g1 hl hh hr hN2
    obtain ⟨b1, b2⟩ := ih hl h2 (by linarith) hN'
    obtain ⟨c1, c2⟩ := ih (l := l+h/2) (by linarith) h2 (by linarith) hN'
    have hi : IndepFun (Z μ M n N K d l (h/2)) (Z μ M n N K d (l+h/2) (h/2)) (poissonSample μ n) := by
      rw [IndepFun_iff_Indep]
      refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (zone_indep l (l+h/2) (l+h) n) ?_) ?_
      · exact (Z_zone h2 le_rfl (by linarith)).comap_le
      · exact (Z_zone h2 le_rfl le_rfl).comap_le
    refine ⟨a1.add (hi.integrable_mul b1 c1), ?_⟩
    have h3 := hi.integral_mul_eq_mul_integral b1.aestronglyMeasurable c1.aestronglyMeasurable
    change ∫ w, gain μ M n N K l (l+h) w +
      (Z μ M n N K d l (h/2) * Z μ M n N K d (l+h/2) (h/2)) w ∂_ ≤ _
    rw [integral_add a1 (hi.integrable_mul b1 c1), h3]
    have h4 := mul_le_mul b2 c2 (integral_nonneg fun w => (Z_pos w).le) (by norm_num)
    linarith

omit [IsProbabilityMeasure μ] in
theorem rough_meas : MeasurableSet (Rough μ M n N d l h) := by
  have h1 (l h) : MeasurableSet {w | (N:ℝ) ≤ cellNoise μ M n l (l+h) w} :=
    measurableSet_le measurable_const cellNoise_meas
  induction d generalizing l h with
  | zero => exact h1 _ _
  | succ d ih => exact (h1 _ _).union (ih.union ih)

theorem rough_prob (hμ : MassBound μ M) (hM : 0 ≤ M) (hl : 0 ≤ l) (hh : 0 < h)
    (hr : l+h ≤ 1) (hN0 : 0 < N) (hN : (N:ℝ) ≤ M*n*(h/2^d)) :
    (poissonSample μ n).real (Rough μ M n N d l h) ≤ (2^(d+1)-1)*(2*exp (-N)) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN0
  induction d generalizing l h with
  | zero =>
    have := cell_tail hμ hl hh hr (by simpa using hN) hp le_rfl
    norm_num
    exact this
  | succ d ih =>
    have h2 := half_pos hh
    have hN' : (N:ℝ) ≤ M*n*(h/2/2^d) := by rwa [div_div, ← pow_succ']
    have hN2 : (N:ℝ) ≤ M*n*h := hN.trans (by
      refine mul_le_mul_of_nonneg_left (div_le_self hh.le (one_le_pow₀ one_le_two)) (by positivity))
    have a := cell_tail hμ hl hh hr hN2 hp le_rfl
    have b := ih hl h2 (by linarith) hN'
    have c := ih (l := l+h/2) (by linarith) h2 (by linarith) hN'
    refine (measureReal_union_le _ _).trans ((add_le_add a
      ((measureReal_union_le _ _).trans (add_le_add b c))).trans_eq ?_)
    ring

end OracleCount.AllowedBins
