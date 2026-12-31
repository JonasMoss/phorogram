module

public import WeakTrend.Sample
public import WeakTrend.Upper
public import WeakTrend.Spread
public import Mathlib.Analysis.Calculus.MeanValue
import SharpRisk.MassVar
import Mathlib.Tactic

/-! # The density 1 + b h for a general shape h

`Shape K h`: h is Lipschitz with constant K and has mean zero on [0,1]. `tilt h b` is the density
1 + b h, `tcdf h b` its distribution function and `qt h b` the inverse of that. The observations are
mapped to F(X), which is uniform, so the counts in n equal cells have the law of `Law`. -/

open MeasureTheory Set Finset OracleCount.GeneralPilot
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

/-- A Lipschitz function with mean zero on [0,1]. -/
structure Shape (K : ℝ) (h : ℝ → ℝ) : Prop where
  lip : ∀ x y, |h x - h y| ≤ K*|x-y|
  mean : ∫ x in (0:ℝ)..1, h x = 0

/-- The density 1 + b h. -/
def tilt (h : ℝ → ℝ) (b x : ℝ) : ℝ := 1 + b*h x

/-- Its distribution function on [0,1]. -/
def tcdf (h : ℝ → ℝ) (b x : ℝ) : ℝ := x + b*∫ t in (0:ℝ)..x, h t

variable {n i j : ℕ} {b K x y l r : ℝ} {h : ℝ → ℝ} {X : Fin n → ℝ}

theorem Shape.nonneg (hh : Shape K h) : 0 ≤ K := by
  have := (abs_nonneg _).trans (hh.lip 1 0); simpa using this

theorem Shape.cont (hh : Shape K h) : Continuous h := by
  have : LipschitzWith (Real.nnabs K) h := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hh.nonneg]; exact hh.lip x y
  exact this.continuous

theorem Shape.bound (hh : Shape K h) (hx : x ∈ Icc (0:ℝ) 1) : |h x| ≤ K := by
  have hc := hh.cont
  have e : h x = ∫ y in (0:ℝ)..1, (h x - h y) := by
    rw [intervalIntegral.integral_sub (by simp) (hc.intervalIntegrable _ _), hh.mean]; simp
  rw [e, ← Real.norm_eq_abs]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := K)
    (f := fun y => h x - h y) fun y hy => by
      rw [uIoc_of_le zero_le_one] at hy
      rw [Real.norm_eq_abs]
      refine (hh.lip x y).trans (mul_le_of_le_one_right hh.nonneg ?_)
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  simpa using h1

theorem Shape.neg (hh : Shape K h) : Shape K fun x => -h x :=
  ⟨fun x y => by
    have := hh.lip x y
    rwa [show -h x - -h y = -(h x - h y) by ring, abs_neg], by
    rw [intervalIntegral.integral_neg, hh.mean, neg_zero]⟩

theorem tilt_cont (hh : Shape K h) (b : ℝ) : Continuous (tilt h b) := by
  have := hh.cont; unfold tilt; fun_prop

theorem tilt_int (hh : Shape K h) (b l r : ℝ) : ∫ x in l..r, tilt h b x = tcdf h b r - tcdf h b l := by
  have hc := hh.cont
  unfold tilt tcdf
  rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, ← intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable 0 r) (hc.intervalIntegrable 0 l)]
  simp; ring

theorem tcdf_zero : tcdf h b 0 = 0 := by simp [tcdf]
theorem tcdf_one (hh : Shape K h) : tcdf h b 1 = 1 := by simp [tcdf, hh.mean]

theorem tprim (hh : Shape K h) (b x : ℝ) : prim (tilt h b) x = tcdf h b x := by
  rw [prim, tilt_int hh, tcdf_zero, sub_zero]

theorem tcdf_cont (hh : Shape K h) (b : ℝ) : Continuous (tcdf h b) := by
  have := intervalIntegral.continuous_primitive (μ := volume) (f := h)
    (fun a b => hh.cont.intervalIntegrable a b) 0
  unfold tcdf; fun_prop

theorem tilt_mem (hh : Shape K h) (hx : x ∈ Icc (0:ℝ) 1) :
    1-|b| * K ≤ tilt h b x ∧ tilt h b x ≤ 1+|b| * K := by
  have h1 : |b*h x| ≤ |b| * K := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh.bound hx) (abs_nonneg _)
  have := abs_le.mp h1
  unfold tilt; constructor <;> linarith

theorem tilt_h1 (hh : Shape K h) (hb : |b| * K < 1) : H1Density (tilt h b) := by
  have hl : LipschitzWith (Real.nnabs (b*K)) (tilt h b) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_mul, abs_of_nonneg hh.nonneg, tilt, tilt,
      show 1 + b*h x - (1 + b*h y) = b*(h x - h y) by ring, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh.lip x y) (abs_nonneg _)
  refine ⟨hl.lipschitzOnWith.absolutelyContinuousOnInterval, ?_, fun x hx => ?_, ?_⟩
  · refine (intervalIntegrable_const (c := ((Real.nnabs (b*K) : NNReal) : ℝ)^2)).mono_fun
      ((measurable_deriv _).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [norm_pow, NNReal.norm_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz hl) 2
  · linarith [(tilt_mem (b := b) hh hx).1]
  · rw [tilt_int hh, tcdf_one hh, tcdf_zero, sub_zero]

/-! ### Slopes and the inverse -/

theorem tcdf_le (hh : Shape K h) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    tcdf h b y - tcdf h b x ≤ (1+|b| * K)*(y-x) := by
  rw [← tilt_int hh]
  have h1 := intervalIntegral.integral_mono_on hxy ((tilt_cont hh b).intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume) (c := 1+|b| * K)) fun z hz =>
      (tilt_mem (b := b) hh ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩).2
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

theorem tcdf_ge (hh : Shape K h) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    (1-|b| * K)*(y-x) ≤ tcdf h b y - tcdf h b x := by
  rw [← tilt_int hh]
  have h1 := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (μ := volume) (c := 1-|b| * K))
    ((tilt_cont hh b).intervalIntegrable _ _) fun z hz =>
      (tilt_mem (b := b) hh ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩).1
  refine le_trans (le_of_eq ?_) h1
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

theorem tcdf_strict (hh : Shape K h) (hb : |b| * K < 1) : StrictMonoOn (tcdf h b) (Icc 0 1) :=
  fun x hx y hy hxy => by
    have := tcdf_ge (b := b) hh hx hy hxy.le
    nlinarith [mul_pos (show 0 < 1-|b| * K by linarith) (sub_pos.mpr hxy)]

theorem tcdf_mem (hh : Shape K h) (hb : |b| * K < 1) (hx : x ∈ Icc (0:ℝ) 1) :
    tcdf h b x ∈ Icc (0:ℝ) 1 := by
  have hm := (tcdf_strict hh hb).monotoneOn
  have h1 := hm ⟨le_rfl, zero_le_one⟩ hx hx.1
  have h2 := hm hx ⟨zero_le_one, le_rfl⟩ hx.2
  rw [tcdf_zero] at h1; rw [tcdf_one hh] at h2
  exact ⟨h1, h2⟩

theorem tcdf_mem' (hh : Shape K h) (hb : |b| * K < 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    tcdf h b x ∈ Ioo (0:ℝ) 1 := by
  have hm := tcdf_strict hh hb
  have h1 := hm ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hx) hx.1
  have h2 := hm (Ioo_subset_Icc_self hx) ⟨zero_le_one, le_rfl⟩ hx.2
  rw [tcdf_zero] at h1; rw [tcdf_one hh] at h2
  exact ⟨h1, h2⟩

/-- The quantile function. -/
def qt (h : ℝ → ℝ) (b y : ℝ) : ℝ := Function.invFunOn (tcdf h b) (Icc 0 1) y

theorem qt_ex (hh : Shape K h) (hy : y ∈ Icc (0:ℝ) 1) : ∃ x ∈ Icc (0:ℝ) 1, tcdf h b x = y := by
  have h1 := intermediate_value_Icc zero_le_one (tcdf_cont hh b).continuousOn
  rw [tcdf_zero, tcdf_one hh] at h1
  exact h1 hy

theorem qt_mem (hh : Shape K h) (hy : y ∈ Icc (0:ℝ) 1) : qt h b y ∈ Icc (0:ℝ) 1 :=
  Function.invFunOn_mem (qt_ex hh hy)

theorem qt_eq (hh : Shape K h) (hy : y ∈ Icc (0:ℝ) 1) : tcdf h b (qt h b y) = y :=
  Function.invFunOn_eq (qt_ex hh hy)

theorem lt_qt (hh : Shape K h) (hb : |b| * K < 1) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x < qt h b y ↔ tcdf h b x < y := by
  rw [← (tcdf_strict hh hb).lt_iff_lt hx (qt_mem hh hy), qt_eq hh hy]

theorem qt_strict (hh : Shape K h) (hb : |b| * K < 1) : StrictMonoOn (qt h b) (Icc 0 1) :=
  fun x hx y hy hxy => by rwa [lt_qt hh hb (qt_mem hh hx) hy, qt_eq hh hx]

theorem qt_zero (hh : Shape K h) (hb : |b| * K < 1) : qt h b 0 = 0 :=
  (tcdf_strict hh hb).injOn (qt_mem hh ⟨le_rfl, zero_le_one⟩) ⟨le_rfl, zero_le_one⟩ (by
    rw [qt_eq hh ⟨le_rfl, zero_le_one⟩, tcdf_zero])

theorem qt_one (hh : Shape K h) (hb : |b| * K < 1) : qt h b 1 = 1 :=
  (tcdf_strict hh hb).injOn (qt_mem hh ⟨zero_le_one, le_rfl⟩) ⟨zero_le_one, le_rfl⟩ (by
    rw [qt_eq hh ⟨zero_le_one, le_rfl⟩, tcdf_one hh])

/-- The quantile function is close to the identity. -/
theorem qt_near (hh : Shape K h) (hy : y ∈ Icc (0:ℝ) 1) :
    |qt h b y - y| ≤ |b| * K := by
  have hq := qt_mem (b := b) hh hy
  have a1 := tcdf_le (b := b) hh ⟨le_rfl, zero_le_one⟩ hq hq.1
  have a2 := tcdf_ge (b := b) hh ⟨le_rfl, zero_le_one⟩ hq hq.1
  rw [qt_eq hh hy, tcdf_zero, sub_zero, sub_zero] at a1 a2
  have hK := hh.nonneg
  have : |b| * K*qt h b y ≤ |b| * K := mul_le_of_le_one_right (by positivity) hq.2
  rw [abs_le]; constructor <;> linarith

theorem qt_len (hh : Shape K h) (hb : |b| * K < 1) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : x ≤ y) : (1-|b| * K)*(qt h b y - qt h b x) ≤ y - x := by
  have := tcdf_ge (b := b) hh (qt_mem hh hx) (qt_mem hh hy) ((qt_strict hh hb).monotoneOn hx hy hxy)
  rwa [qt_eq hh hx, qt_eq hh hy] at this

/-! ### The uniform observations F(X) -/

theorem leftCDF_tcdf (hh : Shape K h) (hb : |b| * K < 1) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) : leftCDF (fun i => tcdf h b (X i)) (tcdf h b x) = leftCDF X x := by
  unfold leftCDF
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [(tcdf_strict hh hb).lt_iff_lt (Ioo_subset_Icc_self (hX i)) hx]

theorem wcdf_id (x : ℝ) : wcdf 0 x = x := by simp [wcdf]

theorem two_pos' : |(0:ℝ)| < 2 := by norm_num

theorem frac_mem (hi : i ≤ n) : (i:ℝ)/n ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi) (Nat.cast_nonneg n)⟩

theorem tk_id (hn : 0 < n) (hi : i ≤ n) : tk 0 n i = (i:ℝ)/n := by
  rw [← tk_eq (b := 0) hn hi, wcdf_id]

theorem h1_inside {f : ℝ → ℝ} (hf : H1Density f) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∀ r, X r ∈ Ioo (0:ℝ) 1 := by
  have h := hf.dens.reg n
  rw [hf.law_ext] at h
  filter_upwards [h] with X hX using hX.mem

/-- The counts of the uniform observations F(X) in n equal cells. -/
def ulst (h : ℝ → ℝ) (b : ℝ) (hn : 0 < n) (X : Fin n → ℝ) : List ℕ :=
  lst 0 hn fun i => tcdf h b (X i)

theorem ucell_prob (hh : Shape K h) (hb : |b| * K < 1) (hn : 0 < n) (j : Fin n) :
    (densLaw (tilt h b)).real ((fun x => cellOf 0 hn (tcdf h b x)) ⁻¹' {j}) = 1/n := by
  have hf := tilt_h1 hh hb
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have m1 := frac_mem (n := n) (i := j) j.2.le
  have m2 := frac_mem (n := n) (i := j+1) j.2
  have hle : (j:ℝ)/n ≤ ((j+1:ℕ):ℝ)/n := by push_cast; gcongr; linarith
  have h1 : (fun x => cellOf 0 hn (tcdf h b x)) ⁻¹' {j} =ᵐ[densLaw (tilt h b)]
      Ico (qt h b ((j:ℝ)/n)) (qt h b (((j+1:ℕ):ℝ)/n)) := by
    have h2 : ∀ᵐ x ∂densLaw (tilt h b), x ∈ Ioo (0:ℝ) 1 := by
      have h3 : ∀ᵐ x ∂densLaw (tilt h b), x ∈ Ioc (0:ℝ) 1 :=
        (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
      have h4 : ∀ᵐ x ∂densLaw (tilt h b), x ≠ 1 := by
        have h5 : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), x ≠ 1 :=
          Measure.absolutelyContinuous_of_le Measure.restrict_le_self |>.ae_le
            (Measure.ae_ne volume (1:ℝ))
        exact (withDensity_absolutelyContinuous _ _).ae_le h5
      filter_upwards [h3, h4] with x h3 h4 using ⟨h3.1, lt_of_le_of_ne h3.2 h4⟩
    filter_upwards [h2] with x hx
    have hx' := Ioo_subset_Icc_self hx
    have a1 := cellOf_lt two_pos' hn (i := j) j.2.le (tcdf_mem' hh hb hx)
    have a2 := cellOf_lt two_pos' hn (i := j+1) j.2 (tcdf_mem' hh hb hx)
    rw [tk_id hn j.2.le] at a1
    rw [tk_id hn j.2] at a2
    change cellOf 0 hn (tcdf h b x) = j ↔ qt h b ((j:ℝ)/n) ≤ x ∧ x < qt h b (((j+1:ℕ):ℝ)/n)
    rw [lt_qt hh hb hx' m2, ← a2, ← not_lt, lt_qt hh hb hx' m1, ← a1, Fin.ext_iff]; omega
  rw [measureReal_congr h1, ← hf.law_ext, SharpRisk.densLaw_Ico hf.dens (qt_mem hh m1).1
    ((qt_strict hh hb).monotoneOn m1 m2 hle) (qt_mem hh m2).2,
    ext_prim (qt_mem hh m2), ext_prim (qt_mem hh m1), tprim hh, tprim hh, qt_eq hh m2, qt_eq hh m1]
  push_cast; ring

theorem ucell_meas (hh : Shape K h) (hn : 0 < n) : Measurable fun x => cellOf 0 hn (tcdf h b x) :=
  (cellOf_meas hn).comp (tcdf_cont hh b).measurable

/-- **The mean of a function of the counts.** -/
theorem mean_ulst (hh : Shape K h) (hb : |b| * K < 1) (hn : 0 < n) (φ : List ℕ → ℝ) :
    ∫ X, φ (ulst h b hn X) ∂sampleLaw (tilt h b) n = tot n n φ / W n := by
  have := (tilt_h1 hh hb).prob
  have h1 := law_counts (n := n) (ucell_meas hh hn) (ucell_prob hh hb hn) φ
  rw [show (∫ X, φ (ulst h b hn X) ∂sampleLaw (tilt h b) n) = _ from h1, W]
  have h1 : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : (0:ℝ) < (n:ℝ)^n := pow_pos (by exact_mod_cast hn) n
  field_simp

theorem integrable_ulst (hh : Shape K h) (hb : |b| * K < 1) (hn : 0 < n) (φ : List ℕ → ℝ) :
    Integrable (fun X => φ (ulst h b hn X)) (sampleLaw (tilt h b) n) := by
  have := (tilt_h1 hh hb).prob
  have hm : Measurable fun X : Fin n → ℝ => fun r => cellOf 0 hn (tcdf h b (X r)) :=
    Measurable.of_eval fun r => (ucell_meas hh hn).comp (measurable_pi_apply r)
  obtain ⟨C, hC⟩ := (Set.finite_range fun ω : Fin n → Fin n => |φ (cnt ω)|).bddAbove
  refine Integrable.of_bound ((Measurable.of_discrete (f := fun ω : Fin n → Fin n =>
    φ (cnt ω))).comp hm).aestronglyMeasurable C (ae_of_all _ fun X => ?_)
  rw [Real.norm_eq_abs]
  exact hC ⟨fun r => cellOf 0 hn (tcdf h b (X r)), rfl⟩

end OracleCount.WeakTrend
