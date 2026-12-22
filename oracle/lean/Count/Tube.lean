module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

open Filter MeasureTheory Set
open scoped Topology

/-!
Deterministic lemmas for the Poisson tube estimate.  The path here is an arbitrary
finite sequence of linear drifts, jumps, and changes of the approximating curve.
No independence or predictability of the chosen path is required for these identities.
-/

@[expose] public section
namespace OracleCount.Tube

noncomputable section

variable {a ε x y : ℝ}

/-- The clipped slope of the smoothed positive part. -/
def grad (a x : ℝ) : ℝ := min 1 (max 0 ((x + 4*a) / (8*a)))

/-- Maximizing the tangent over slopes in [0,1] gives a convex smoothing. -/
def phi (a x : ℝ) : ℝ := grad a x * (x + 4*a) - 4*a * (grad a x)^2

lemma grad_mem (a x : ℝ) : grad a x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma grad_core (ha : 0 < a) (hx : |x| ≤ 4*a) :
    grad a x = (x + 4*a) / (8*a) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  have h : 0 < 8*a := by positivity
  have h₃ : 0 ≤ (x + 4*a) / (8*a) := div_nonneg (by linarith) h.le
  rw [grad, max_eq_right h₃, min_eq_right ((div_le_iff₀ h).mpr (by linarith))]

lemma continuous_grad (a : ℝ) : Continuous (grad a) := by
  unfold grad
  simp_rw [div_eq_mul_inv]
  fun_prop

private lemma grad_optimality (ha : 0 < a) (x : ℝ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    (p - grad a x) * (x + 4*a - 8*a * grad a x) ≤ 0 := by
  have hp8 : 0 < 8*a := by positivity
  by_cases hl : x ≤ -(4*a)
  · have h : grad a x = 0 := by
      rw [grad, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hp8.le),
        min_eq_right zero_le_one]
    rw [h]
    exact mul_nonpos_of_nonneg_of_nonpos (by simpa using hp.1) (by linarith)
  by_cases hr : 4*a ≤ x
  · have h : grad a x = 1 := by
      exact min_eq_left (le_trans ((le_div_iff₀ hp8).mpr (by linarith)) (le_max_right _ _))
    rw [h]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp.2) (by linarith)
  rw [grad_core ha (abs_le.mpr ⟨by linarith, by linarith⟩), mul_div_cancel₀ _ hp8.ne']
  simp

lemma phi_support (ha : 0 < a) (x y : ℝ) :
    grad a x * (y - x) ≤ phi a y - phi a x := by
  have h := grad_optimality ha y (grad_mem a x)
  have hn : 0 ≤ 4*a*(grad a x - grad a y)^2 := by positivity
  unfold phi
  linarith only [h, hn]

lemma phi_lip (ha : 0 < a) (x y : ℝ) : |phi a y - phi a x| ≤ |y-x| := by
  have aux (r s : ℝ) : phi a s - phi a r ≤ |s-r| := by
    have h := phi_support ha s r
    have hb := mul_le_mul_of_nonneg_left (le_abs_self (s-r)) (grad_mem a s).1
    have hc := mul_le_mul_of_nonneg_right (grad_mem a s).2 (abs_nonneg (s-r))
    linarith
  have hb := aux y x
  rw [abs_sub_comm x y] at hb
  exact abs_le.mpr ⟨by linarith, aux x y⟩

lemma phi_hasDerivAt (ha : 0 < a) (x : ℝ) : HasDerivAt (phi a) (grad a x) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have ht : Tendsto (grad a) (𝓝[≠] x) (𝓝 (grad a x)) :=
    (continuous_grad a).continuousAt.continuousWithinAt
  have hs : ∀ᶠ y in 𝓝[≠] x, min (grad a x) (grad a y) ≤ slope (phi a) x y ∧
      slope (phi a) x y ≤ max (grad a x) (grad a y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h₁ := phi_support ha x y
    have h₂ := phi_support ha y x
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show y ≠ x from hy) with h|h
    · have hneg := sub_neg.mpr h
      exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg hneg).mpr (by linarith)),
        ((div_le_iff_of_neg hneg).mpr h₁).trans (le_max_left _ _)⟩
    · have hpos := sub_pos.mpr h
      exact ⟨(min_le_left _ _).trans ((le_div_iff₀ hpos).mpr h₁),
        ((div_le_iff₀ hpos).mpr (by linarith)).trans (le_max_right _ _)⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun y => min (grad a x) (grad a y)) (h := fun y => max (grad a x) (grad a y))
  · simpa using (tendsto_const_nhds (x := grad a x)).min ht
  · simpa using (tendsto_const_nhds (x := grad a x)).max ht
  · exact hs.mono fun _ h => h.1
  · exact hs.mono fun _ h => h.2

/-- Excess of the jump over its tangent prediction. -/
def remainder (a ε x : ℝ) : ℝ := phi a (x+ε) - phi a x - ε * grad a x

/-- The compensated test uses the average of the tangent and secant slopes. -/
def test (a ε x : ℝ) : ℝ := grad a x + remainder a ε x / (2*ε)

lemma remainder_nonneg (ha : 0 < a) (ε x : ℝ) : 0 ≤ remainder a ε x := by
  unfold remainder
  linarith [phi_support ha x (x+ε)]

lemma remainder_core (he : 0 < ε) (hea : ε ≤ a) (hx : |x| ≤ 2*a) :
    remainder a ε x = ε^2 / (16*a) := by
  have ha := he.trans_le hea
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  unfold remainder phi
  rw [grad_core ha (x := x + ε) (abs_le.mpr ⟨by linarith, by linarith⟩),
    grad_core ha (x := x) (abs_le.mpr ⟨by linarith, by linarith⟩)]
  field_simp
  ring

lemma test_mem (he : 0 < ε) (hea : ε ≤ a) (x : ℝ) : test a ε x ∈ Icc (0 : ℝ) 1 := by
  have ha := he.trans_le hea
  have h := le_trans (le_abs_self _) (phi_lip ha x (x+ε))
  rw [add_sub_cancel_left, abs_of_pos he] at h
  refine ⟨add_nonneg (grad_mem a x).1 (div_nonneg (remainder_nonneg ha _ _) (by positivity)), ?_⟩
  rw [test, ← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 2*ε)]
  unfold remainder
  linarith [mul_le_mul_of_nonneg_left (grad_mem a x).2 he.le]

lemma continuous_remainder (a ε : ℝ) : Continuous (remainder a ε) := by
  have hp : Continuous (phi a) := by
    unfold phi
    have := continuous_grad a
    fun_prop
  unfold remainder
  have := continuous_grad a
  fun_prop

lemma continuous_test (a ε : ℝ) : Continuous (test a ε) := by
  unfold test
  simp_rw [div_eq_mul_inv]
  exact (continuous_grad a).add ((continuous_remainder a ε).mul continuous_const)

/-- The half-secant test agrees with the positive half-line indicator
away from the smoothing interval enlarged by one jump. -/
lemma test_outside (he : 0 < ε) (hea : ε ≤ a) (hx : 5*a ≤ |x|) :
    test a ε x = if 0 < x then 1 else 0 := by
  have ha := he.trans_le hea
  have h₈ : 0 < 8*a := by positivity
  unfold test remainder phi
  rcases le_abs.mp hx with h|h
  · have g (s : ℝ) (hs : 4*a ≤ s) : grad a s = 1 :=
      min_eq_left (le_trans ((le_div_iff₀ h₈).mpr (by linarith)) (le_max_right _ _))
    rw [g x (by linarith), g (x+ε) (by linarith), ite_eq_left (by linarith)]
    ring
  · have g (s : ℝ) (hs : s ≤ -(4*a)) : grad a s = 0 := by
      rw [grad, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h₈.le),
        min_eq_right zero_le_one]
    rw [g x (by linarith), g (x+ε) (by linarith), ite_eq_right (by linarith)]
    ring

/-- A drift of duration `d` has speed `-1/ε`. A step records the change in
`X = Z - v` due to a discontinuity of the approximant alone. -/
inductive Move
  | jump
  | drift (d : ℝ) (hd : 0 ≤ d)
  | step (δ : ℝ)

def advance (ε x : ℝ) : Move → ℝ
  | .jump => x + ε
  | .drift d _ => x - d/ε
  | .step δ => x + δ

/-- One contribution to the compensated sum against `dZ`. -/
def comp (a ε x : ℝ) : Move → ℝ
  | .jump => ε * test a ε x
  | .drift d _ => ∫ t in (0:ℝ)..d, test a ε (x - t/ε) * (-(1/ε))
  | .step _ => 0

/-- Half of the jump remainder integrated against the **sum** of the
counting measure and its compensator. -/
def payment (a ε x : ℝ) : Move → ℝ
  | .jump => remainder a ε x / 2
  | .drift d _ => ∫ t in (0:ℝ)..d, remainder a ε (x - t/ε) / (2*ε^2)
  | .step _ => 0

def correction (a x : ℝ) : Move → ℝ
  | .step δ => phi a (x+δ) - phi a x
  | _ => 0

def variation : Move → ℝ
  | .step δ => |δ|
  | _ => 0

lemma correction_le (ha : 0 < a) (x : ℝ) (m : Move) : |correction a x m| ≤ variation m := by
  cases m with
  | step δ => simpa [correction, variation] using phi_lip ha x (x+δ)
  | _ => simp [correction, variation]

private lemma drift_integrable (a ε x d : ℝ) :
    IntervalIntegrable (fun t => remainder a ε (x - t/ε) / (2*ε^2)) volume 0 d := by
  exact ((continuous_remainder a ε).comp
    (continuous_const.sub (continuous_id'.div_const ε)) |>.div_const _).intervalIntegrable _ _

lemma move_identity (ha : 0 < a) (he : 0 < ε) (x : ℝ) (m : Move) :
    phi a (advance ε x m) - phi a x =
      comp a ε x m + payment a ε x m + correction a x m := by
  cases m with
  | step δ => simp [advance, comp, payment, correction]
  | jump =>
    simp only [advance, comp, payment, correction, test, remainder]
    field_simp
    ring
  | drift d _ =>
    have hc : Continuous (fun t : ℝ => x - t/ε) :=
      continuous_const.sub (continuous_id'.div_const ε)
    have hd (t : ℝ) : HasDerivAt (fun u => x - u/ε) (-(1/ε)) t :=
      ((hasDerivAt_id' t).div_const ε).const_sub x
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := d) (f := fun t => phi a (x - t/ε))
      (f' := fun t => grad a (x - t/ε) * (-(1/ε)))
      (fun t _ => (phi_hasDerivAt ha _).comp t (hd t))
      (((continuous_grad a).comp hc).mul continuous_const |>.intervalIntegrable _ _)
    simp only [zero_div, sub_zero] at hFTC
    simp only [advance, comp, payment, correction, add_zero]
    have hi : IntervalIntegrable (fun t => test a ε (x - t/ε) * (-(1/ε))) volume 0 d :=
      (((continuous_test a ε).comp hc).mul continuous_const |>.intervalIntegrable _ _)
    rw [← hFTC, ← intervalIntegral.integral_add hi (drift_integrable a ε x d)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [test]
    field_simp
    ring

/-- The target discrepancy `z` is evaluated at the left limit at a jump
and in local time coordinates on each drift segment. -/
def mass (a ε : ℝ) (z : ℝ → ℝ) : Move → ℝ
  | .jump => if |z 0| ≤ a then ε^2 else 0
  | .drift d _ => ∫ t in (0:ℝ)..d, if |z t| ≤ a then (1:ℝ) else 0
  | .step _ => 0

def close (a ε x : ℝ) (z : ℝ → ℝ) : Move → Prop
  | .jump => |x - z 0| ≤ a
  | .drift d _ => Measurable z ∧ ∀ t ∈ Icc 0 d, |x - t/ε - z t| ≤ a
  | .step _ => True

private lemma covered {z : ℝ} (hx : |x - z| ≤ a) (hz : |z| ≤ a) : |x| ≤ 2*a := by
  have h : |x| ≤ |x-z| + |z| := by simpa using abs_sub_le x z 0
  linarith

private lemma indicator_integrable (a : ℝ) {z : ℝ → ℝ} {d : ℝ}
    (hm : Measurable z) (hd : 0 ≤ d) :
    IntervalIntegrable (fun t => if |z t| ≤ a then (1:ℝ) else 0) volume 0 d := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
  have hs : MeasurableSet {t | |z t| ≤ a} :=
    measurableSet_le (continuous_abs.measurable.comp hm) measurable_const
  have heq : (fun t => if |z t| ≤ a then (1:ℝ) else 0) =
      {t | |z t| ≤ a}.indicator (fun _ => (1:ℝ)) := by
    ext t
    simp [Set.indicator]
  rw [heq]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mp
    (intervalIntegrable_const (μ := volume) (c := (1:ℝ)))).indicator hs

lemma mass_le_payment (he : 0 < ε) (hea : ε ≤ a) (x : ℝ) (z : ℝ → ℝ) (m : Move)
    (h : close a ε x z m) : mass a ε z m ≤ 32*a * payment a ε x m := by
  have ha := he.trans_le hea
  cases m with
  | step δ => simp [mass, payment]
  | jump =>
    simp only [mass, payment]
    split
    · next hz =>
        rw [remainder_core he hea (covered h hz)]
        field_simp
        linarith
    · have := remainder_nonneg ha ε x
      positivity
  | drift d hd =>
    obtain ⟨hm, hx⟩ := (show Measurable z ∧ ∀ t ∈ Icc 0 d, |x - t/ε - z t| ≤ a from h)
    have hi := indicator_integrable a hm hd
    simp only [mass, payment]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hd hi ((drift_integrable a ε x d).const_mul _)
    intro t ht
    split
    · next hz =>
        rw [remainder_core he hea (covered (hx t ht) hz)]
        field_simp
        linarith
    · have := remainder_nonneg ha ε (x - t/ε)
      positivity

open Finset

variable {n : ℕ} {X : ℕ → ℝ} {m : ℕ → Move}

/-- Exact telescoping formula for a finite path with separated jumps and steps. -/
theorem path_identity (ha : 0 < a) (he : 0 < ε)
    (hpath : ∀ i < n, X (i+1) = advance ε (X i) (m i)) :
    phi a (X n) - phi a (X 0) =
      (∑ i ∈ range n, comp a ε (X i) (m i)) +
      (∑ i ∈ range n, payment a ε (X i) (m i)) +
      (∑ i ∈ range n, correction a (X i) (m i)) := by
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_range_sub (fun i => phi a (X i)) n]
  apply sum_congr rfl
  intro i hi
  rw [hpath i (mem_range.mp hi)]
  exact move_identity ha he _ _

/-- The target tube simultaneously charges time and squared jump mass.
`X` is the discrepancy against a step approximation. The true discrepancy
`z i` can vary throughout drift interval `i`. -/
theorem path_mass_bound (he : 0 < ε) (hea : ε ≤ a)
    (hpath : ∀ i < n, X (i+1) = advance ε (X i) (m i))
    (z : ℕ → ℝ → ℝ) (hz : ∀ i < n, close a ε (X i) (z i) (m i)) :
    (∑ i ∈ range n, mass a ε (z i) (m i)) ≤
      32*a * (|X n - X 0| + |∑ i ∈ range n, comp a ε (X i) (m i)| +
        ∑ i ∈ range n, variation (m i)) := by
  have ha := he.trans_le hea
  have hc : |∑ i ∈ range n, correction a (X i) (m i)| ≤
      ∑ i ∈ range n, variation (m i) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => correction_le ha _ _)
  have hend := (le_abs_self _).trans (phi_lip ha (X 0) (X n))
  have hm := neg_le_abs (∑ i ∈ range n, comp a ε (X i) (m i))
  calc
    _ ≤ ∑ i ∈ range n, 32*a * payment a ε (X i) (m i) :=
      sum_le_sum fun i hi => mass_le_payment he hea _ _ _ (hz i (mem_range.mp hi))
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hend, path_identity ha he hpath, hm, (neg_le_abs _).trans hc]

/-- Cubic entropy factors times the geometric decay at scale `2⁻ʲ`. -/
def chainWeight (j : ℕ) : ℝ := (j : ℝ)^3 * ((1/2 : ℝ) ^ (1/6 : ℝ))^j

lemma chainWeight_summable : Summable chainWeight := by
  apply summable_pow_mul_geometric_of_norm_lt_one
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- A deterministic bound valid at every terminal resolution. -/
theorem chain_bound (M : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j < n, |M (j+1) - M j| ≤ B * (1 + ((j+1 : ℕ) : ℝ))^3 *
      ((1/2 : ℝ) ^ (1/6 : ℝ))^(j+1)) :
    |M n| ≤ |M 0| + 8*B * ∑' j : ℕ, chainWeight j := by
  have hterm (j : ℕ) (hj : j < n) :
      |M (j+1) - M j| ≤ 8*B * chainWeight (j+1) := by
    apply (h j hj).trans
    have hp : (1 + ((j+1 : ℕ) : ℝ))^3 ≤ (2 * ((j+1 : ℕ) : ℝ))^3 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith [(Nat.cast_nonneg (α := ℝ) j)]
    unfold chainWeight
    rw [← mul_assoc (8*B)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_left hp hB).trans_eq (by ring)
  have hsum : ∑ j ∈ range n, chainWeight (j+1) ≤ ∑' j : ℕ, chainWeight j := by
    have hs := chainWeight_summable.sum_le_tsum (range (n+1))
      (fun j _ => show 0 ≤ chainWeight j by unfold chainWeight; positivity)
    rw [sum_range_succ' chainWeight n] at hs
    simpa [show chainWeight 0 = 0 by simp [chainWeight]] using hs
  have ht := (abs_sum_le_sum_abs (fun j => M (j+1) - M j) (range n)).trans
    (sum_le_sum fun j hj => hterm j (mem_range.mp hj))
  rw [sum_range_sub, ← mul_sum] at ht
  have hb := ht.trans (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 8*B))
  have hm : |M n| ≤ |M n-M 0| + |M 0| := by simpa using abs_sub_le (M n) (M 0) 0
  linarith

/-- Absorb the power of the unknown maximal normalized tube mass. -/
theorem bootstrap {Q C y : ℝ} (hQ : 1 ≤ Q)
    (h : Q ≤ C*y^2*(1 + Q^(5/6:ℝ))) : Q ≤ (2*C)^6*y^12 := by
  have hQ0 : 0 < Q := by linarith
  have h5 : 1 ≤ Q^(5/6:ℝ) := Real.one_le_rpow hQ (by norm_num)
  have hC : 0 ≤ C*y^2 := nonneg_of_mul_nonneg_left (hQ0.le.trans h) (by linarith)
  have h6 : Q^(1/6:ℝ) * Q^(5/6:ℝ) = Q := by
    rw [← Real.rpow_add hQ0]
    norm_num
  have hl : Q^(1/6:ℝ) ≤ 2*C*y^2 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < Q^(5/6:ℝ))
    rw [h6]
    linarith only [h, mul_le_mul_of_nonneg_left h5 hC]
  have hp := pow_le_pow_left₀ (by positivity) hl 6
  rw [← Real.rpow_mul_natCast hQ0.le] at hp
  norm_num at hp
  exact hp.trans_eq (by ring)

/-- Time plus squared jump mass, without restricting to a tube. -/
def budget (ε : ℝ) : Move → ℝ
  | .jump => ε^2
  | .drift d _ => d
  | .step _ => 0

lemma mass_le_budget {z : ℝ → ℝ} {m₀ : Move} (h : close a ε x z m₀) :
    mass a ε z m₀ ≤ budget ε m₀ := by
  cases m₀ with
  | jump =>
    simp only [mass, budget]
    split
    · exact le_rfl
    · positivity
  | step δ => exact le_rfl
  | drift d hd =>
    have hz : Measurable z := (show Measurable z ∧ _ from h).1
    have hi := intervalIntegral.integral_mono_on hd (indicator_integrable a hz hd)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      (fun t _ => by split <;> norm_num)
    simpa [mass, budget, intervalIntegral.integral_const] using hi

/-- One path decomposition at one radius. Different decompositions can
encode the same counting path with different approximating curves. -/
structure Path (ε : ℝ) where
  a : ℝ
  n : ℕ
  m : ℕ → Move
  X : ℕ → ℝ
  z : ℕ → ℝ → ℝ
  scale : ε ≤ a
  steps : ∀ i < n, X (i+1) = advance ε (X i) (m i)
  approx : ∀ i < n, close a ε (X i) (z i) (m i)

def Path.ratio (p : Path ε) : ℝ :=
  (∑ i ∈ range p.n, mass p.a ε (p.z i) (p.m i)) / p.a

def Path.total (p : Path ε) : ℝ :=
  ∑ i ∈ range p.n, budget ε (p.m i)

def Path.integral (p : Path ε) : ℝ :=
  ∑ i ∈ range p.n, comp p.a ε (p.X i) (p.m i)

def Path.cost (p : Path ε) : ℝ :=
  |p.X p.n - p.X 0| + ∑ i ∈ range p.n, variation (p.m i)

lemma Path.ratio_le (p : Path ε) (he : 0 < ε) :
    p.ratio ≤ 32 * (p.cost + |p.integral|) := by
  rw [Path.ratio, div_le_iff₀ (he.trans_le p.scale)]
  exact (path_mass_bound he p.scale p.steps p.z p.approx).trans_eq (by
    unfold Path.cost Path.integral
    ring)

variable {ι : Type*} (P : ι → Path ε) {H : ℝ}

/-- The normalized pathwise supremum, with a baseline of one. No
measurability or countability of the set of paths is assumed. -/
def peak : ℝ := sSup (insert (1:ℝ) (Set.range fun i => (P i).ratio))

private lemma peak_upper (B : ℝ) (hB : 1 ≤ B) (h : ∀ i, (P i).ratio ≤ B) :
    peak P ≤ B := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro x (rfl | ⟨i, rfl⟩)
  · exact hB
  · exact h i

private lemma peak_bdd (he : 0 < ε) (hH : 0 ≤ H) (ht : ∀ i, (P i).total ≤ H) :
    1 + H/ε ∈ upperBounds (insert (1:ℝ) (Set.range fun i => (P i).ratio)) := by
  rintro r (rfl | ⟨i, rfl⟩)
  · exact le_add_of_nonneg_right (by positivity)
  have h := ht i
  have hs := (P i).scale
  refine le_trans ?_ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  apply le_trans _ (div_le_div_of_nonneg_left hH he hs)
  apply div_le_div_of_nonneg_right _ (he.trans_le hs).le
  exact (sum_le_sum fun j hj => mass_le_budget ((P i).approx j (mem_range.mp hj))).trans h

lemma peak_bounds (he : 0 < ε) (hH : 0 ≤ H) (ht : ∀ i, (P i).total ≤ H) :
    1 ≤ peak P ∧ peak P ≤ 1 + H/ε ∧ ∀ i, (P i).ratio ≤ peak P := by
  have hu := peak_bdd P he hH ht
  exact ⟨le_csSup ⟨_, hu⟩ (Set.mem_insert _ _),
    csSup_le (Set.insert_nonempty _ _) hu,
    fun i => le_csSup ⟨_, hu⟩ (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩

/-- The constant from the dyadic chain and the smoothing identity. -/
def chainFactor : ℝ := 32 * (1 + 8 * ∑' j : ℕ, chainWeight j)

lemma chainFactor_ge_one : 1 ≤ chainFactor := by
  have hs : 0 ≤ ∑' j : ℕ, chainWeight j :=
    tsum_nonneg (fun j => by unfold chainWeight; positivity)
  unfold chainFactor
  linarith

/-- Deterministic implication on a simultaneous good event. The assumptions
on the base and the increments are to hold on the same path for every index.
The family may include arbitrary curves and scales, even if selected after
seeing the path. In the unit-time application take `H = 1 + ε² N(1)`. -/
theorem uniform_tube_bound (he : 0 < ε) (hH : 0 ≤ H) (ht : ∀ i, (P i).total ≤ H)
    (M : ι → ℕ → ℝ) (level : ι → ℕ) (hM : ∀ i, M i (level i) = (P i).integral)
    {K y : ℝ} (hK : 1 ≤ K) (hy : 1 ≤ y)
    (hbase : ∀ i, (P i).cost + |M i 0| ≤ K*y^2)
    (hinc : ∀ i, ∀ j < level i, |M i (j+1) - M i j| ≤
      K*y^2 * (peak P)^(5/6:ℝ) * (1 + ((j+1 : ℕ) : ℝ))^3 *
      ((1/2 : ℝ) ^ (1/6 : ℝ))^(j+1)) :
    ∀ i, (P i).ratio ≤ (2 * (chainFactor*K))^6 * y^12 := by
  obtain ⟨hq, _, hratio⟩ := peak_bounds P he hH ht
  have hk0 : 0 < K := by linarith
  have hq0 : 0 < peak P := by linarith
  have hs : 0 ≤ ∑' j : ℕ, chainWeight j :=
    tsum_nonneg (fun j => by unfold chainWeight; positivity)
  intro i
  apply (hratio i).trans
  apply bootstrap hq
  apply peak_upper
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le chainFactor_ge_one hK) (one_le_pow₀ hy))
      (le_add_of_nonneg_right (by positivity))
  intro k
  have hm := chain_bound (M k) (by positivity : 0 ≤ K*y^2 * (peak P)^(5/6:ℝ)) (hinc k)
  rw [hM k] at hm
  apply ((P k).ratio_le he).trans
  have h₁ : 0 ≤ K*y^2 * (peak P)^(5/6:ℝ) := by positivity
  have h₂ : 0 ≤ K*y^2 * ∑' j : ℕ, chainWeight j :=
    mul_nonneg (by positivity) hs
  unfold chainFactor
  linarith only [hbase k, hm, h₁, h₂]

end
end OracleCount.Tube
