import PricedTree.Square
import Mathlib.Analysis.Real.Pi.Bounds

/-! Integer tests for the lower bounds on the law of Z². -/
open MeasureTheory ProbabilityTheory Set Real
noncomputable section
namespace OracleCount.PricedTree.Grid
attribute [local irreducible] N B

theorem square_below {P : (ℝ → ℝ) → Prop} (hP : ∀ f, P f → Mono f) {h a : ℝ} (hh : 0 < h) (ha : a < h)
    {l : List ℕ} (hl : l.sum ≤ N) (hc : ∀ f, P f → ∀ i < l.length,
      IntegrableOn (fun x => (f x - f 0) * dens x) (Ioi 0) →
      (l.getD i 0 : ℝ) * (f ((i+1)*h) - f 0) ≤
        N * ∫ x in ((i+1)*h-a)..((i+1)*h-a+h), (f x - f 0) * dens x) :
    SquareBelow P h (l.length+1) fun i => ((N - l.sum) :: l).getD i 0 := by
  intro f hf
  obtain ⟨hm, hL⟩ := hP f hf
  have i1 : Integrable (fun x : ℝ => f (x^2)) (gaussianReal 0 1) := lip_int hL sq_int
  have i2 : Integrable (fun x : ℝ => f (x^2) - f 0) (gaussianReal 0 1) := i1.sub (integrable_const _)
  have i3 := square_int (g := fun y => f y - f 0) i2
  have e1 : ∫ x, f (x^2) ∂gaussianReal 0 1 = f 0 + ∫ y in Ioi 0, (f y - f 0) * dens y := by
    rw [← square_law fun y => f y - f 0, integral_sub i1 (integrable_const _)]; simp
  have pos : ∀ y ∈ Ioi (0:ℝ), 0 ≤ (f y - f 0) * dens y := fun y hy =>
    mul_nonneg (sub_nonneg.mpr (hm (le_of_lt hy))) (dens_nonneg y)
  let m (i : ℕ) : ℝ := (i+1)*h - a
  have m0 (i : ℕ) : 0 < m i := by
    have : 0 ≤ (i:ℝ)*h := by positivity
    simp only [m]; linarith
  have ms (i : ℕ) : m (i+1) = (i+1)*h - a + h := by simp only [m]; push_cast; ring
  have mi (i : ℕ) : m i ≤ m (i+1) := by rw [ms]; simp only [m]; linarith
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := l.length) (a := m) (μ := volume)
    (f := fun y => (f y - f 0) * dens y) fun k _ =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (mi k)).mpr (i3.mono_set fun x hx => (m0 k).trans hx.1)
  have mm : m 0 ≤ m l.length := monotone_nat_of_le_succ mi (Nat.zero_le _)
  have htot : ∑ i ∈ Finset.range l.length, ∫ x in (m i)..(m (i+1)), (f x - f 0) * dens x ≤
      ∫ y in Ioi 0, (f y - f 0) * dens y := by
    rw [hsum, intervalIntegral.integral_of_le mm]
    exact setIntegral_mono_set i3 (ae_restrict_of_forall_mem measurableSet_Ioi pos)
      (Filter.Eventually.of_forall fun x hx => (m0 0).trans hx.1)
  have h2 : ∑ i ∈ Finset.range l.length, (l.getD i 0:ℝ) * (f ((i+1)*h) - f 0) ≤
      N * ∫ y in Ioi 0, (f y - f 0) * dens y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [ms]; exact hc f hf i (Finset.mem_range.mp hi) i3
  have h3 : ∑ i ∈ Finset.range l.length, (l.getD i 0:ℝ) = l.sum := by rw [← sum_getD l]; push_cast; rfl
  rw [Finset.sum_range_succ', e1]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one]
  rw [Nat.cast_sub hl]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h3] at h2
  linarith

theorem every_get {T : ℕ → ℕ → Bool} {l : List ℕ} {i : ℕ} (h : every T i l = true) :
    ∀ j < l.length, T (i+j) (l.getD j 0) = true := by
  induction l generalizing i with
  | nil => simp
  | cons q l ih =>
    rw [every, Bool.and_eq_true] at h
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := ih h.2 j (by simpa using hj)
      rwa [show i+(j+1) = i+1+j by ring, List.getD_cons_succ]

theorem e8_le : (e8:ℝ)/10^12 ≤ exp (-(1/8)) := by
  have h := exp_bound' (show (0:ℝ) ≤ 1/8 by norm_num) (by norm_num) (show 0 < 10 by norm_num)
  rw [exp_neg]
  refine le_trans ?_ (inv_anti₀ (exp_pos _) h)
  norm_num [e8, Finset.sum_range_succ, Nat.factorial]

theorem e80_le : (e80:ℝ)/10^12 ≤ exp (-(1/80)) := by
  have h := exp_bound' (show (0:ℝ) ≤ 1/80 by norm_num) (by norm_num) (show 0 < 7 by norm_num)
  rw [exp_neg]
  refine le_trans ?_ (inv_anti₀ (exp_pos _) h)
  norm_num [e80, Finset.sum_range_succ, Nat.factorial]

theorem mass_test {q a b r D E : ℝ} {k : ℕ} (hr : 0 ≤ r) (hE : r^k ≤ E) (ha : 0 ≤ a) (hb : 0 < b)
    (hD : 0 < D) (h : q^2 * (b^2 * D) ≤ (a * r^k)^2) : q ≤ a / b * (E / √D) := by
  have h1 : q * (b * √D) ≤ a * r^k := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, mul_pow, sq_sqrt hD.le]
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  exact h1.trans (by gcongr)

theorem low_test {i q : ℕ} (hi : 1 ≤ i) (h : lowTest i q = true) :
    (q:ℝ) ≤ N * (dens (i/4) * (7/64+9/64 - (1+1/((i:ℝ)/4))/2*((9/64)^2-(7/64)^2)/2)) := by
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h0 : (q:ℝ)^2 * ((10^12)^(2*i) * ((512*i)^2 * (31416*i))) ≤
      N^2 * (e8^(2*i) * ((127*i-4)^2 * 20000)) := by
    have := Nat.le_of_ble_eq_true h
    have : (q:ℝ)^2 * ((10^12)^(2*i) * ((512*i)^2 * (31416*i))) ≤
        N^2 * (e8^(2*i) * (((127*i-4 : ℕ):ℝ)^2 * 20000)) := by exact_mod_cast this
    rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at this
  have t := mass_test (q := q) (a := N*(127*i-4)) (b := 512*i) (r := (e8:ℝ)/10^12) (D := 31416*i/20000)
    (E := exp (-((i:ℝ)/4/2))) (k := i) (by positivity) ?_ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    (by positivity) (by positivity) ?_
  · refine t.trans ?_
    unfold dens
    have hs : √(2*π*(i/4)) ≤ √(31416*i/20000) := by
      refine sqrt_le_sqrt ?_
      have := pi_lt_d4
      nlinarith
    have h1 : 0 < √(2*π*(i/4)) := by positivity
    have h2 : exp (-((i:ℝ)/4/2)) / √(31416*i/20000) ≤ exp (-((i:ℝ)/4/2)) / √(2*π*(i/4)) := by gcongr
    refine (mul_le_mul_of_nonneg_left h2 (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      (by positivity))).trans (le_of_eq ?_)
    have : (i:ℝ) ≠ 0 := by positivity
    field_simp; ring
  · refine (pow_le_pow_left₀ (by positivity) e8_le i).trans (le_of_eq ?_)
    rw [← exp_natCast_mul]; congr 1; ring
  · rw [div_pow, mul_div_assoc', mul_div_assoc', mul_div_assoc', div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    have e : ((10^12:ℝ)^i)^2 = (10^12)^(2*i) := by rw [← pow_mul, mul_comm]
    have e' : ((e8:ℝ)^i)^2 = e8^(2*i) := by rw [← pow_mul, mul_comm]
    rw [e, mul_pow, mul_pow, e']
    linarith

theorem up_test {i q : ℕ} (h : upTest i q = true) :
    (q:ℝ) ≤ N * (dens ((2*i+1)/40) * (2*(1/40))) := by
  have h0 : (q:ℝ)^2 * ((10^12)^(2*(2*i+1)) * (400 * (31416*(2*i+1)))) ≤
      N^2 * (e80^(2*(2*i+1)) * 200000) := by exact_mod_cast Nat.le_of_ble_eq_true h
  have t := mass_test (q := q) (a := N) (b := 20) (r := (e80:ℝ)/10^12) (D := 31416*(2*i+1)/200000)
    (E := exp (-((2*(i:ℝ)+1)/40/2))) (k := 2*i+1) (by positivity) ?_ (Nat.cast_nonneg _)
    (by positivity) (by positivity) ?_
  · refine t.trans ?_
    unfold dens
    have hs : √(2*π*((2*i+1)/40)) ≤ √(31416*(2*i+1)/200000) := by
      refine sqrt_le_sqrt ?_
      have := pi_lt_d4
      have : (0:ℝ) < 2*i+1 := by positivity
      nlinarith
    have h1 : 0 < √(2*π*((2*i+1)/40)) := by positivity
    have h2 : exp (-((2*(i:ℝ)+1)/40/2)) / √(31416*(2*i+1)/200000) ≤
      exp (-((2*(i:ℝ)+1)/40/2)) / √(2*π*((2*i+1)/40)) := by gcongr
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    ring
  · refine (pow_le_pow_left₀ (by positivity) e80_le _).trans (le_of_eq ?_)
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  · rw [div_pow, mul_div_assoc', mul_div_assoc', mul_div_assoc', div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    have e : ((10^12:ℝ)^(2*i+1))^2 = (10^12)^(2*(2*i+1)) := by rw [← pow_mul, mul_comm]
    have e' : ((e80:ℝ)^(2*i+1))^2 = e80^(2*(2*i+1)) := by rw [← pow_mul, mul_comm]
    rw [e, mul_pow, e']
    linarith

theorem low_below {l : List ℕ} (hl : l.sum ≤ N) (h : every lowTest 1 l = true) :
    SquareBelow Convex (1/4) (l.length+1) fun i => ((N - l.sum) :: l).getD i 0 := by
  refine square_below (a := 7/64) (fun f hf => ⟨hf.1, hf.2.1⟩) (by norm_num) (by norm_num) hl
    fun f hf i hi hint => ?_
  have t := low_test (Nat.le_add_right 1 i) (every_get h i hi)
  have hy : ((1+i:ℕ):ℝ)/4 = (i+1)*(1/4) := by push_cast; ring
  rw [hy] at t
  set y : ℝ := (i+1)*(1/4)
  have hy1 : 1/4 ≤ y := by have : (0:ℝ) ≤ i := Nat.cast_nonneg _; simp only [y]; linarith
  have hk : 1/y ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have g0 : ∀ x, 0 ≤ x → 0 ≤ f x - f 0 := fun x hx => sub_nonneg.mpr (hf.1 hx)
  have c := cell_convex (g := fun x => f x - f 0) (y := y) (α := 7/64) (β := 9/64)
    (fun a b hab => sub_le_sub_right (hf.1 hab) _) ((hf.2.2.add_const (-(f 0))).congr fun x _ => (sub_eq_add_neg _ _).symm) g0 (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by nlinarith) hint
  rw [show y - 7/64 + 1/4 = y + 9/64 by ring]
  refine (mul_le_mul_of_nonneg_right t (g0 y (by linarith))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left c (Nat.cast_nonneg _)

theorem up_below {l : List ℕ} (hl : l.sum ≤ N) (h : every upTest 1 l = true) :
    SquareBelow Mono (1/20) (l.length+1) fun i => ((N - l.sum) :: l).getD i 0 := by
  refine square_below (a := 0) (fun f hf => hf) (by norm_num) (by norm_num) hl
    fun f hf i hi hint => ?_
  have t := up_test (every_get h i hi)
  have hy : (2*((1+i:ℕ):ℝ)+1)/40 = (i+1)*(1/20) + 1/40 := by push_cast; ring
  rw [hy] at t
  set y : ℝ := (i+1)*(1/20) + 1/40 with hyd
  have hy1 : 3/40 ≤ y := by have : (0:ℝ) ≤ i := Nat.cast_nonneg _; simp only [y]; linarith
  have hk : 1/y ≤ 14 := by rw [div_le_iff₀ (by linarith)]; linarith
  have g0 : ∀ x, 0 ≤ x → 0 ≤ f x - f 0 := fun x hx => sub_nonneg.mpr (hf.1 hx)
  have c := cell_mono (g := fun x => f x - f 0) (y := y) (δ := 1/40)
    (fun a b hab => sub_le_sub_right (hf.1 hab) _) g0 (by norm_num) (by linarith) (by linarith) hint
  rw [show ((i:ℝ)+1)*(1/20) = y - 1/40 by rw [hyd]; ring, show y - 1/40 - 0 + 1/20 = y + 1/40 by ring, sub_zero]
  refine (mul_le_mul_of_nonneg_right t (g0 (y-1/40) (by linarith))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left c (Nat.cast_nonneg _)

end OracleCount.PricedTree.Grid
