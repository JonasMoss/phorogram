module
public import Penalised.FastShort
import Mathlib.Tactic

/-! Joint exponential bound for two disjoint bin counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme
open MeasureTheory Real Set Filter
open scoped Classical

variable {Q : Measure ℝ} [IsProbabilityMeasure Q] {I J : Set ℝ} {n : ℕ}
  {a b c T : ℝ}

def ray (Q : Measure ℝ) (I J : Set ℝ) (a b T : ℝ) (X : Fin n → ℝ) :=
  exp (a*score Q I X + b*score Q J X - T)

private theorem charge {m a c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ha : a / √m ≤ c) :
    m*(exp (a/√m)-1) - (a/√m)*m ≤ (1+c)*a^2/2 := by
  have hs : m*(a/√m)^2 = a^2 := by
    rw [div_pow, Real.sq_sqrt hm.le, mul_div_cancel₀ _ hm.ne']
  have h := mul_le_mul_of_nonneg_left (exp_cost ha hc hc') hm.le
  linarith [congrArg (fun z : ℝ => (1+c)*z) hs]

theorem joint_tilt (hi : MeasurableSet I) (hj : MeasurableSet J) (hd : Disjoint I J)
    (hm : 0 < mean Q n I) (hk : 0 < mean Q n J)
    (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ha : a/√(mean Q n I) ≤ c) (hb : b/√(mean Q n J) ≤ c)
    (ht : a^2+b^2 = T) :
    Integrable (ray Q I J a b T) (law Q n) ∧
    (∫ X, ray Q I J a b T X ∂law Q n) ≤ exp (-(1-c)*T/2) := by
  let m := mean Q n I
  let k := mean Q n J
  let s := a/√m
  let t := b/√k
  let f := fun x => exp (s*I.indicator (1 : ℝ → ℝ) x + t*J.indicator (1 : ℝ → ℝ) x)
  have hf : f = fun x => 1 + I.indicator (fun _ => exp s - 1) x +
      J.indicator (fun _ => exp t - 1) x := by
    funext x
    by_cases h : x ∈ I
    · have h' : x ∉ J := fun he => Set.disjoint_left.mp hd h he
      simp [f,h,h']
    by_cases h' : x ∈ J <;> simp [f,h,h']
  have h1 : Integrable (I.indicator (fun _ => exp s - 1)) Q :=
    (integrable_const _).indicator hi
  have h2 : Integrable (J.indicator (fun _ => exp t - 1)) Q :=
    (integrable_const _).indicator hj
  have hfi : Integrable f Q := by
    rw [hf]
    exact ((integrable_const 1).add h1).add h2
  let u := Q.real I * (exp s - 1) + Q.real J * (exp t - 1)
  have he : (∫ x, f x ∂Q) ≤ exp u := by
    have h12 : Integrable (fun x => 1 + I.indicator (fun _ => exp s - 1) x) Q := (integrable_const 1).add h1
    rw [hf, integral_add h12 h2,
      integral_add (integrable_const 1) h1, integral_indicator_const _ hi,
      integral_indicator_const _ hj, integral_const, probReal_univ, one_smul,
      smul_eq_mul, smul_eq_mul]
    exact le_trans (by unfold u; ring_nf; exact le_rfl : _ ≤ u + 1) (add_one_le_exp _)
  have heq : (ray Q I J a b T : (Fin n → ℝ) → ℝ) =
      fun X => exp (-s*m-t*k-T) * ∏ i, f (X i) := by
    funext X
    unfold f
    rw [← exp_sum, ← exp_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold ray score count
    congr 1
    unfold s t m k
    ring
  rw [heq]
  refine ⟨(Integrable.fintype_prod (μ := fun _ : Fin n => Q)
    (f := fun _ => f) (fun _ => hfi)).const_mul _, ?_⟩
  rw [integral_const_mul, law, integral_fintype_prod_eq_pow f, Fintype.card_fin]
  have h0 : 0 ≤ ∫ x, f x ∂Q := integral_nonneg fun x => (exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 he n) (exp_pos _).le).trans ?_
  rw [← exp_natCast_mul, ← exp_add, Real.exp_le_exp]
  have hu : n*u = m*(exp s - 1)+k*(exp t - 1) := by unfold u m k mean; ring
  rw [hu, ← ht]
  have hA : m*(exp s-1)-s*m ≤ (1+c)*a^2/2 := charge hm hc hc' ha
  have hB : k*(exp t-1)-t*k ≤ (1+c)*b^2/2 := charge hk hc hc' hb
  linarith

private theorem part_bound {z a : ℝ} (ha : 1 ≤ a) (hz : a^2 ≤ z^2 + 2) :
    0 ≤ a*|z|-a^2+2 ∧ z^2-a^2 ≤ 2*exp (a*|z|-a^2+2) := by
  rcases le_total a |z| with h|h
  · have h1 : 0 ≤ a*|z|-a^2 := by nlinarith
    have h2 : |z|-a ≤ a*|z|-a^2 := by nlinarith
    have h3 : (|z|-a)^2 ≤ (a*|z|-a^2)^2 := by gcongr
    refine ⟨by linarith, ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith : a*|z|-a^2 ≤ a*|z|-a^2+2)) (by norm_num : (0:ℝ) ≤ 2))
    rw [← sq_abs z]
    linarith [Real.quadratic_le_exp_of_nonneg h1]
  · have h1 := mul_le_mul_of_nonneg_right h (abs_nonneg z)
    rw [← sq, sq_abs] at h1
    exact ⟨by linarith, le_trans (by nlinarith [sq_abs z, abs_nonneg z] : z^2-a^2 ≤ 0)
      (by positivity)⟩

private def signed (i : Bool) (x : ℝ) := if i then x else -x

private theorem signed_sq (i : Bool) (x : ℝ) : (signed i x)^2 = x^2 := by
  cases i <;> simp [signed]

private theorem signed_abs (x y : ℝ) :
    signed (decide (0 ≤ y)) x * y = x * |y| := by
  by_cases h : 0 ≤ y
  · simp [signed,h,abs_of_nonneg h]
  simp [signed,h,abs_of_neg (lt_of_not_ge h)]

/-- Split the squared radius in unit steps. Both allocated radii are at
least one. A constant slack of two per component covers mesh error. -/
theorem pair_envelope (hi : MeasurableSet I) (hj : MeasurableSet J) (hd : Disjoint I J)
    (hm : 0 < mean Q n I) (hk : 0 < mean Q n J)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (ht : 2 ≤ T)
    (ha : √T/√(mean Q n I) ≤ c) (hb : √T/√(mean Q n J) ≤ c) :
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (law Q n) ∧
      (∫ X, R X ∂law Q n) ≤ 16*exp 4*T*exp (-(1-c)*T/2) ∧
      ∀ X, score Q I X ^ 2 + score Q J X ^ 2 ≤ T + R X := by
  let D := Finset.range (⌊T-2⌋₊+1) ×ˢ (Finset.univ : Finset (Bool × Bool))
  let A (k : ℕ) := √((k:ℝ)+1)
  let B (k : ℕ) := √(T-((k:ℝ)+1))
  let F (v : ℕ × Bool × Bool) : (Fin n → ℝ) → ℝ :=
    ray Q I J (signed v.2.1 (A v.1)) (signed v.2.2 (B v.1)) T
  have ht' : 0 ≤ T-2 := by linarith
  have hs (k : ℕ) (h : k ≤ ⌊T-2⌋₊) :
      1 ≤ A k ∧ 1 ≤ B k ∧ A k ^ 2 = (k:ℝ)+1 ∧ B k ^ 2 = T-((k:ℝ)+1) := by
    have h1 := (Nat.cast_le.mpr h).trans (Nat.floor_le ht')
    have h2 : 1 ≤ T-((k:ℝ)+1) := by linarith
    exact ⟨one_le_sqrt.mpr (by simp),one_le_sqrt.mpr h2,
      sq_sqrt (by positivity),sq_sqrt (by linarith)⟩
  have hf (v : ℕ × Bool × Bool) (hv : v ∈ D) :
      Integrable (F v) (law Q n) ∧ (∫ X, F v X ∂law Q n) ≤ exp (-(1-c)*T/2) := by
    obtain ⟨_,_,hu,hw⟩ := hs v.1 (Nat.le_of_lt_succ
      (Finset.mem_range.mp (Finset.mem_product.mp hv).1))
    have he : (signed v.2.1 (A v.1))^2 + (signed v.2.2 (B v.1))^2 = T := by
      rw [signed_sq,signed_sq,hu,hw]; ring
    refine joint_tilt hi hj hd hm hk hc hc' ?_ ?_ he
    · exact (div_le_div_of_nonneg_right (le_sqrt_of_sq_le
        (by linarith [sq_nonneg (signed v.2.2 (B v.1))])) (by positivity)).trans ha
    · exact (div_le_div_of_nonneg_right (le_sqrt_of_sq_le
        (by linarith [sq_nonneg (signed v.2.1 (A v.1))])) (by positivity)).trans hb
  have hpos (v) (X) : 0 ≤ F v X := (exp_pos _).le
  have hint (v) (hv : v ∈ D) := (hf v hv).1
  refine ⟨fun X => (4*exp 4) * ∑ v ∈ D, F v X, fun X =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => hpos v X),
    (integrable_finsetSum _ hint).const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, integral_finsetSum _ hint]
    have hcard : (D.card : ℝ) ≤ T*4 := by
      unfold D
      rw [Finset.card_product,Finset.card_range,show (Finset.univ : Finset (Bool × Bool)).card = 4 by decide, Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      norm_num only [Nat.cast_ofNat]
      linarith [Nat.floor_le ht']
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => (hf v hv).2)
      (by positivity : 0 ≤ 4*exp 4)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard
      (exp_pos _).le) (by positivity : 0 ≤ 4*exp 4)).trans_eq ?_
    ring
  intro X
  let x := score Q I X
  let y := score Q J X
  have hp : 0 ≤ ∑ v ∈ D, F v X := Finset.sum_nonneg fun v _ => hpos v X
  by_cases h : x^2+y^2 ≤ T
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  let k := ⌊min (x^2) (T-2)⌋₊
  have hmin : (k:ℝ) ≤ min (x^2) (T-2) := Nat.floor_le (le_min (sq_nonneg _) ht')
  have hk' : k ≤ ⌊T-2⌋₊ := Nat.floor_mono (min_le_right _ _)
  obtain ⟨ha1,hb1,hA,hB⟩ := hs k hk'
  obtain ⟨ax,ux⟩ := part_bound (z := x) ha1 (by linarith [(le_min_iff.mp hmin).1])
  have hy : B k ^ 2 ≤ y^2+2 := by
    have hh : min (x^2) (T-2) < (k:ℝ)+1 := Nat.lt_floor_add_one _
    rcases min_lt_iff.mp hh with h'|h' <;> linarith [sq_nonneg y]
  obtain ⟨ay,uy⟩ := part_bound hb1 hy
  let v := (k,decide (0 ≤ x),decide (0 ≤ y))
  have hv : v ∈ D := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk'),Finset.mem_univ _⟩
  have hsum := Finset.single_le_sum (f := fun i => F i X) (fun i _ => hpos i X) hv
  refine le_trans ?_ (add_le_add (le_refl T) (mul_le_mul_of_nonneg_left hsum (by positivity)))
  let p := A k*|x|-A k^2+2
  let q := B k*|y|-B k^2+2
  have heq : exp 4 * F v X = exp (p+q) := by
    change exp 4 * exp (signed (decide (0 ≤ x)) (A k)*x +
      signed (decide (0 ≤ y)) (B k)*y - T) = _
    rw [signed_abs,signed_abs,← exp_add]
    unfold p q
    congr 1
    linarith
  rw [mul_assoc,heq]
  change x^2 + y^2 ≤ _
  have hpq : exp p ≤ exp (p+q) := exp_le_exp.mpr (le_add_of_nonneg_right ay)
  have hqp : exp q ≤ exp (p+q) := exp_le_exp.mpr (le_add_of_nonneg_left ax)
  change x^2-A k^2 ≤ 2*exp p at ux
  change y^2-B k^2 ≤ 2*exp q at uy
  linarith

end OracleCount.Penalised.Extreme
