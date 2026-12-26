module
public import Penalised.FastScanDamping
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! A single random upper bound controls every start in a unit interval.
Its expectation is summable away from both ends of the bridge. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanUnit
open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Penalised.Local
open ScanSplit ScanDamping ScanBessel ScanPin ScanRadial

def coord (T v t : ℝ) (W : Local.Path) := incr t W + t*(T⁻¹*(v-incr T W))

def scalar (k j D v : ℝ) (W : Local.Path) :=
  exp k * (both k (post j D W) * damp k (j/(j+D)*v) (height j D W))

def cost (k : ℝ) := exp k * (16*exp ((2*k)^2/2) * (4/k))

variable {j D k v : ℝ}

theorem scalar_pos (k j D v : ℝ) (W : Local.Path) : 0 < scalar k j D v W := by
  unfold scalar both peakExp damp
  positivity

theorem scalar_bound (hj : 0 < j) (hd : 2 ≤ D) (hk : 0 < k) (v : ℝ) :
    Integrable (scalar k j D v) wiener ∧
      (∫ W, scalar k j D v W ∂wiener) ≤ cost k / √(min j D) := by
  let m := j/(j+D)*v
  have hp : 0 < D := by linarith
  obtain ⟨i₁,h₁⟩ := post_bound hj.le (by linarith : 1 ≤ D) hk
  have hm : Measurable (damp k m) := by unfold damp; fun_prop
  have i₂ : Integrable (damp k m ∘ height j D) wiener := by
    refine Integrable.mono' (integrable_const (1:ℝ))
      (hm.comp (by unfold height; fun_prop)).aestronglyMeasurable ?_
    filter_upwards with W
    simp only [Function.comp_apply,damp,Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
  have hi := (independent hj.le hp).comp (both_meas k) hm
  refine ⟨(hi.integrable_mul i₁ i₂).const_mul _,?_⟩
  unfold scalar
  rw [integral_const_mul]
  erw [hi.integral_mul_eq_mul_integral i₁.aestronglyMeasurable i₂.aestronglyMeasurable]
  have he := mul_le_mul h₁ (damp_height hj hp hk m)
    (integral_nonneg fun _ => (exp_pos _).le) (by positivity)
  exact (mul_le_mul_of_nonneg_left he (exp_pos k).le).trans_eq (by unfold cost; ring)

theorem scalar_controls (hj : 0 < j) (hd : 2 ≤ D) (hk : 0 < k) (hv : |v| ≤ D) :
    ∀ᵐ W ∂wiener, ∀ t ∈ Icc (0:ℝ) 1,
      exp (-k * |coord (j+D) v (j+t) W|) ≤ scalar k j D v W := by
  have hp : 0 < D := by linarith
  filter_upwards [wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with W hW t ht
  let y := height j D W + j/(j+D)*v
  let u := post j D W t
  have h₁ : 0 ≤ t / D := div_nonneg ht.1 hp.le
  have h₂ : t/D ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith [ht.2])
  have h₃ : |t/D*v| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg h₁]
    exact (mul_le_mul_of_nonneg_left hv h₁).trans (by rw [div_mul_cancel₀ _ hp.ne'];exact ht.2)
  have h₄ : |y|/2 ≤ |(1-t/D)*y| := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-t/D)]
    nlinarith [abs_nonneg y]
  have h₅ : |y|/2 ≤ |(1-t/D)*y + t/D*v + u| + 1 + |u| := by
    have he := abs_sub ((1-t/D)*y+t/D*v+u) u
    have he' := abs_sub ((1-t/D)*y+t/D*v) (t/D*v)
    rw [add_sub_cancel_right] at he he'
    linarith
  unfold scalar coord
  rw [splitting hj hp t v ⟨ht.1,by linarith [ht.2]⟩ W hW]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (both_controls hk (post j D W) ht)
      (show 0 ≤ damp k (j/(j+D)*v) (height j D W) from (exp_pos _).le)) (exp_pos k).le)
  unfold damp
  rw [← exp_add,← exp_add,exp_le_exp]
  change -k*|(1-t/D)*y+t/D*v+u| ≤ k+(k*|u| + -(k/2)*|y|)
  nlinarith [mul_le_mul_of_nonneg_left h₅ hk.le]


def bound (k j D : ℝ) (v : Triple) (X : Paths) :=
  scalar k j D v.1 X.1 * (scalar k j D v.2.1 X.2.1 * scalar k j D v.2.2 X.2.2)

theorem bound_pos (k j D : ℝ) (v : Triple) (X : Paths) : 0 < bound k j D v X :=
  mul_pos (scalar_pos ..) (mul_pos (scalar_pos ..) (scalar_pos ..))

theorem bound_integral (hj : 0 < j) (hd : 2 ≤ D) (hk : 0 < k) (v : Triple) :
    Integrable (bound k j D v) law ∧
      (∫ X, bound k j D v X ∂law) ≤ (cost k / √(min j D))^3 := by
  obtain ⟨i₁,h₁⟩ := scalar_bound hj hd hk v.1
  obtain ⟨i₂,h₂⟩ := scalar_bound hj hd hk v.2.1
  obtain ⟨i₃,h₃⟩ := scalar_bound hj hd hk v.2.2
  refine ⟨i₁.mul_prod (i₂.mul_prod i₃),?_⟩
  unfold bound law
  rw [integral_prod_mul (scalar k j D v.1) (fun z : Local.Path × Local.Path =>
    scalar k j D v.2.1 z.1 * scalar k j D v.2.2 z.2),integral_prod_mul,
    pow_succ',pow_two]
  have hu : 0 ≤ cost k / √(min j D) := by unfold cost; positivity
  have h (v : ℝ) : 0 ≤ ∫ W, scalar k j D v W ∂wiener :=
    integral_nonneg fun W => (scalar_pos ..).le
  exact mul_le_mul h₁ (mul_le_mul h₂ h₃ (h _) hu) (mul_nonneg (h _) (h _)) hu

theorem ray_eq (T t : ℝ) (v : Triple) (X : Paths) :
    ray X (slope T v X) t =
      radius (coord T v.1 t X.1,coord T v.2.1 t X.2.1,coord T v.2.2 t X.2.2) := rfl

theorem radial_le (hk : 0 < k) (x y z : ℝ) :
    exp (-(3*k)*radius (x,y,z)) ≤ exp (-k*|x|)*(exp (-k*|y|)*exp (-k*|z|)) := by
  rw [← exp_add,← exp_add,exp_le_exp]
  have hx : |x| ≤ radius (x,y,z) := by
    unfold radius ScanRadial.sq
    simp only [← sqrt_sq_eq_abs x]
    apply sqrt_le_sqrt
    nlinarith [sq_nonneg y,sq_nonneg z]
  have hy : |y| ≤ radius (x,y,z) := by
    unfold radius ScanRadial.sq
    rw [← sqrt_sq_eq_abs y]
    apply sqrt_le_sqrt
    nlinarith [sq_nonneg x,sq_nonneg z]
  have hz : |z| ≤ radius (x,y,z) := by
    unfold radius ScanRadial.sq
    rw [← sqrt_sq_eq_abs z]
    apply sqrt_le_sqrt
    nlinarith [sq_nonneg x,sq_nonneg y]
  nlinarith

theorem controls (hj : 0 < j) (hd : 2 ≤ D) (hk : 0 < k) {v : Triple} (hv : ‖v‖ ≤ D) :
    ∀ᵐ X ∂law, ∀ t ∈ Icc (0:ℝ) 1,
      exp (-(3*k)*ray X (slope (j+D) v X) (j+t)) ≤ bound k j D v X := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hv
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (scalar_controls hj hd hk hv.1),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
      (scalar_controls hj hd hk hv.2.1)),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (scalar_controls hj hd hk hv.2.2))] with X hx hy hz t ht
  rw [ray_eq]
  refine (radial_le hk _ _ _).trans ?_
  exact mul_le_mul (hx t ht)
    (mul_le_mul (hy t ht) (hz t ht) (exp_pos _).le (scalar_pos ..).le)
    (mul_nonneg (exp_pos _).le (exp_pos _).le) (scalar_pos ..).le

end OracleCount.Penalised.Extreme.Fast.ScanUnit
