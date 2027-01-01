module
public import RegularSecond.AIC.LogVector

/-! # Passing from finite log coefficients to the continuum covariance
See oracle/notes/regular-ranking.md section 15.4. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}

def fineCross (f : ℝ → ℝ) (n M m k : ℕ) :=
  (m:ℝ)*k*n * ∑ i, vec f n M m i * vec f n M k i

private theorem residual_diff (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) (hM : 0 < M) (hd : m ∣ M) :
    ∀ᵐ x : ℝ, x ∈ Set.Ioc (0:ℝ) 1 →
      logResidual f m x - logResidual f M x =
      heightLog f M ⌊M*x⌋₊ - heightLog f m (block M m ⌊M*x⌋₊) := by
  have hn : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff,measure_singleton]
  filter_upwards [hn,avg_floor f hm,avg_floor f hM] with x y a b hx
  have pos (l : ℕ) (hl : 0 < l) : 0 < l*pr f l ⌊l*x⌋₊ := by
    have hj : ⌊l*x⌋₊ < l := (Nat.floor_lt (by have := hx.1; positivity)).mpr
      (mul_lt_of_lt_one_right (by positivity) (hx.2.lt_of_ne y))
    exact mul_pos (by positivity) (lt_of_lt_of_le (by positivity : 0 < c/l)
      (pr_lower hf hb hl (mem_range.mpr hj)))
  have p := (hc.trans_le (hb x hx)).ne'
  rw [logResidual,logResidual,a hx,b hx,log_div p (pos m hm).ne',log_div p (pos M hM).ne',
    heightLog,heightLog,block,← floor_coarse hm hM hd x]
  ring

theorem fine_integral (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) (hk : 0 < k)
    (hM : 0 < M) (hd : m ∣ M) (he : k ∣ M) (hn : 0 < n) :
    fineCross f n M m k = (m:ℝ)*k * ∫ x in (0:ℝ)..1,
      (logResidual f m x - logResidual f M x) *
      (logResidual f k x - logResidual f M x) * f x := by
  obtain ⟨F,_,h⟩ := flat hf
  let g := fun l i => heightLog f M i - heightLog f l (block M l i)
  have e : (∫ x in (0:ℝ)..1, (logResidual f m x - logResidual f M x) *
      (logResidual f k x - logResidual f M x) * f x) =
      ∑ i ∈ range M, (g m i * g k i) * pr f M i := by
    rw [← integral_steps h hM (fun i => g m i * g k i)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [residual_diff hf hc hb hm hM hd,residual_diff hf hc hb hk hM he]
      with x a b hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [a hx,b hx]
  rw [e,fineCross,mul_assoc ((m:ℝ)*k),← Fin.sum_univ_eq_sum_range
    (fun i => g m i * g k i * pr f M i),mul_sum (a := (n:ℝ))]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold vec g
  have a := sq_sqrt (hf.pr_nonneg M i)
  have b := sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  field_simp
  ring_nf
  rw [a,b]
  ring

def integrand (f : ℝ → ℝ) (m k : ℕ) (x : ℝ) :=
  logResidual f m x * logResidual f k x * f x

def good (f : ℝ → ℝ) (m : ℕ) :=
  IntervalIntegrable (integrand f m m) volume 0 1

theorem eventually_good (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∀ᶠ m : ℕ in atTop, good f m ∧ cross f m m ≤ fisher f f'/12+1 := by
  have h := cross_diag hf hc hb
  filter_upwards [h.eventually_const_lt (div_pos (fisher_pos hf hc hb) (by norm_num)),
    h.eventually_lt_const (lt_add_one _)] with m a b
  refine ⟨?_,b.le⟩
  by_contra e
  unfold good integrand at e
  rw [cross_eq,whiteCov,intervalIntegral.integral_undef e,mul_zero] at a
  exact a.false

private theorem dom (hf : UnitH1 f f') (m k : ℕ) (x : ℝ) :
    ‖integrand f m k x‖ ≤ integrand f m m x + integrand f k k x := by
  unfold integrand
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.nonneg x),← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hf.nonneg x)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (logResidual f m x + logResidual f k x),
    sq_nonneg (logResidual f m x - logResidual f k x)]

theorem mixed_int (hf : UnitH1 f f') (u : good f m) (w : good f k) :
    IntervalIntegrable (integrand f m k) volume 0 1 := by
  have h : Measurable (integrand f m k) :=
    ((measurable_residual hf m).mul (measurable_residual hf k)).mul hf.measurable
  unfold good at u w
  exact (u.add w).mono_fun h.aestronglyMeasurable
    (.of_forall fun x => (dom hf m k x).trans (le_abs_self _))

theorem cross_bound (hf : UnitH1 f f') (u : good f m) (w : good f k) :
    |cross f m k| ≤ cross f m m + cross f k k := by
  simp only [cross_eq,whiteCov,← intervalIntegral.integral_const_mul]
  unfold good integrand at u w
  rw [← intervalIntegral.integral_add (u.const_mul _) (w.const_mul _),← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (.of_forall fun x _ => ?_) ((u.const_mul _).add (w.const_mul _))
  generalize logResidual f m x = a
  generalize logResidual f k x = b
  have e : (0:ℝ) ≤ f x := hf.nonneg _
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [mul_nonneg (sq_nonneg (m*a+k*b)) e,
    mul_nonneg (sq_nonneg (m*a-k*b)) e,mul_nonneg (sq_nonneg (m*a)) e,
    mul_nonneg (sq_nonneg (k*b)) e]

theorem fine_eq (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) (hk : 0 < k)
    (hM : 0 < M) (hd : m ∣ M) (he : k ∣ M) (hn : 0 < n)
    (u : good f m) (w : good f k) (v : good f M) :
    fineCross f n M m k = cross f m k - (k:ℝ)/M * cross f m M -
      (m:ℝ)/M * cross f M k + ((m:ℝ)/M)*((k:ℝ)/M)*cross f M M := by
  have e (x : ℝ) : (logResidual f m x - logResidual f M x) *
      (logResidual f k x - logResidual f M x) * f x =
      integrand f m k x - integrand f m M x - integrand f M k x + integrand f M M x := by
    unfold integrand; ring
  rw [fine_integral hf hc hb hm hk hM hd he hn]
  simp_rw [e]
  have a := mixed_int hf u w
  have b := mixed_int hf u v
  have d := mixed_int hf v w
  rw [intervalIntegral.integral_add ((a.sub b).sub d) v,
    intervalIntegral.integral_sub (a.sub b) d, intervalIntegral.integral_sub a b]
  simp only [cross_eq,whiteCov,integrand]
  field_simp

variable {ι : Type*} {l : Filter ι} {p q r N : ι → ℕ}

private theorem small_cross (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {s : ι → ℝ}
    (hp : Tendsto p l atTop) (hq : Tendsto q l atTop) (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun i => s i * cross f (p i) (q i)) l (𝓝 0) := by
  let B := fisher f f'/12+1
  have z := hs.abs.mul_const (B+B)
  rw [abs_zero,zero_mul] at z
  refine squeeze_zero_norm' ?_ z
  have g := eventually_good hf hc hb
  filter_upwards [hp.eventually g,hq.eventually g] with i u w
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left ((cross_bound hf u.1 w.1).trans
    (add_le_add u.2 w.2)) (abs_nonneg _)

theorem fine_limit (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x)
    (hp : Tendsto p l atTop) (hq : Tendsto q l atTop)
    (hr : Tendsto r l atTop)
    (hd : ∀ᶠ i in l, 0 < N i ∧ p i ∣ r i ∧ q i ∣ r i)
    (u : Tendsto (fun i => (p i:ℝ)/r i) l (𝓝 0))
    (w : Tendsto (fun i => (q i:ℝ)/r i) l (𝓝 0))
    {L : ℝ} (h : Tendsto (fun i => cross f (p i) (q i)) l (𝓝 L)) :
    Tendsto (fun i => fineCross f (N i) (r i) (p i) (q i)) l (𝓝 L) := by
  have uw := u.mul w
  rw [mul_zero] at uw
  have z := ((h.sub (small_cross hf hc hb hp hr w)).sub
    (small_cross hf hc hb hr hq u)).add (small_cross hf hc hb hr hr uw)
  rw [sub_zero,sub_zero,add_zero] at z
  refine z.congr' ?_
  have g := eventually_good hf hc hb
  filter_upwards [hp.eventually_gt_atTop 0,hq.eventually_gt_atTop 0,hr.eventually_gt_atTop 0,
    hd,hp.eventually g,hq.eventually g,hr.eventually g] with i m k M e a b d
  exact (fine_eq hf hc hb m k M e.2.1 e.2.2 e.1 a.1 b.1 d.1).symm

end OracleCount.RegularSecond.AIC.LogScore
