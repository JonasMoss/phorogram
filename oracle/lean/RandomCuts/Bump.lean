import RandomCuts.Middle
import Penalised.FastWienerClock
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # The noise of one cut, and close candidates

`bump w a c u` is the rise of the noise term when (a,c) is cut at u. Its mean is 1. The bias falls
by (c-a)³ p(1-p)/4 for a cut at the fraction p. Two uniform fractions seldom have nearly the same
value of p(1-p): the power -3/4 of the difference has a finite mean. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
variable {w : ℝ → ℝ} {a c u l p : ℝ}

/-- The rise of the noise term. -/
def bump (w : ℝ → ℝ) (a c u : ℝ) : ℝ :=
  (w u - w a)^2/(u-a) + (w c - w u)^2/(c-u) - (w c - w a)^2/(c-a)

theorem bump_nonneg (h1 : a < u) (h2 : u < c) : 0 ≤ bump w a c u := by
  have p1 := sub_pos.mpr h1
  have p2 := sub_pos.mpr h2
  have e : bump w a c u = ((w u - w a)*(c-u) - (w c - w u)*(u-a))^2/((u-a)*(c-u)*(c-a)) := by
    have p3 : 0 < c-a := by linarith
    unfold bump
    field_simp
    ring
  rw [e]
  have : 0 < c-a := by linarith
  positivity

/-- What a cut does to the cost. -/
theorem after_eq : after w a c (place a c p) =
    cost w a c + bump w a c (place a c p) - (c-a)^3*(p*(1-p))/4 := by
  unfold after cost bump place
  ring

/-- The mean square of an increment. -/
theorem inc_sq (ha : 0 ≤ a) (h : a < c) :
    Integrable (fun W : Path => (W c - W a)^2/(c-a)) wiener ∧ ∫ W : Path, (W c - W a)^2/(c-a) ∂wiener = 1 := by
  have m1 := BrownianRange.eval_L2 (ha.trans h.le)
  have m2 := BrownianRange.eval_L2 ha
  have hp := sub_pos.mpr h
  refine ⟨((m1.sub m2).integrable_sq).div_const _, ?_⟩
  have e : ∀ W : Path, (W c - W a)^2 = W c * W c - 2*(W a * W c) + W a * W a := fun W => by ring
  have i1 : Integrable (fun W : Path => W c * W c) wiener := m1.integrable_mul m1
  have i2 : Integrable (fun W : Path => W a * W c) wiener := m2.integrable_mul m1
  have i3 : Integrable (fun W : Path => W a * W a) wiener := m2.integrable_mul m2
  rw [integral_div]
  simp only [e]
  have s1 : ∫ W : Path, W c * W c - 2*(W a * W c) ∂wiener =
      (∫ W : Path, W c * W c ∂wiener) - ∫ W : Path, 2*(W a * W c) ∂wiener := integral_sub i1 (i2.const_mul 2)
  have s2 : ∫ W : Path, W c * W c - 2*(W a * W c) + W a * W a ∂wiener =
      (∫ W : Path, W c * W c - 2*(W a * W c) ∂wiener) + ∫ W : Path, W a * W a ∂wiener :=
    integral_add (i1.sub (i2.const_mul 2)) i3
  rw [s2, s1, integral_const_mul,
    BrownianRange.eval_cov (ha.trans h.le) (ha.trans h.le), BrownianRange.eval_cov ha (ha.trans h.le),
    BrownianRange.eval_cov ha ha, min_self, min_self, min_eq_left h.le]
  field_simp; ring

theorem bump_mean (ha : 0 ≤ a) (h1 : a < u) (h2 : u < c) :
    Integrable (fun W : Path => bump W a c u) wiener ∧ ∫ W : Path, bump W a c u ∂wiener = 1 := by
  have e1 := inc_sq ha h1
  have e2 := inc_sq (ha.trans h1.le) h2
  have e3 := inc_sq ha (h1.trans h2)
  refine ⟨(e1.1.add e2.1).sub e3.1, ?_⟩
  refine (integral_sub (e1.1.add e2.1) e3.1).trans ?_
  rw [e3.2, show ∫ W : Path, ((fun W : Path => (W u - W a)^2/(u-a)) + fun W : Path => (W c - W u)^2/(c-u)) W
    ∂wiener = _ from integral_add e1.1 e2.1, e1.2, e2.2]; norm_num

/-! ### Close candidates -/

/-- |x|^(-3/4). -/
def spike (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (|x|^(-(3/4):ℝ))

@[fun_prop] theorem spike_meas : Measurable spike := by unfold spike; fun_prop

/-- The integral of the spike over [-1,1]. -/
def spikeMass : ℝ≥0∞ := ∫⁻ x in Icc (-1) 1, spike x

theorem spikeMass_lt : spikeMass < ∞ := by
  have h0 : IntegrableOn (fun x : ℝ => |x|^(-(3/4):ℝ)) (Ioc 0 1) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(3/4)) (by norm_num)).1
    exact this.congr_fun (fun x hx => by change x^_ = |x|^_; rw [abs_of_pos hx.1]) measurableSet_Ioc
  have h1 : IntegrableOn (fun x : ℝ => |x|^(-(3/4):ℝ)) (Ico (-1) 0) := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun x : ℝ => |x|^(-(3/4):ℝ)) (s := Ioc 0 1)
    have e : Neg.neg ⁻¹' Ioc (0:ℝ) 1 = Ico (-1) 0 := by ext x; simp [and_comm, neg_le]
    rw [e] at this
    simpa [Function.comp_def] using this.mpr h0
  have h2 : IntegrableOn (fun x : ℝ => |x|^(-(3/4):ℝ)) (Icc (-1) 1) := by
    have e : Icc (-1:ℝ) 1 = Ico (-1) 0 ∪ {0} ∪ Ioc 0 1 := by
      ext x; simp only [mem_Icc, mem_union, mem_Ico, mem_singleton_iff, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy x 0 with h | h | h
        exacts [Or.inl (Or.inl ⟨h1, h⟩), Or.inl (Or.inr h), Or.inr ⟨h, h2⟩]
      · rintro ((⟨h1, h2⟩ | h) | ⟨h1, h2⟩) <;> constructor <;> linarith
    rw [e]
    exact (h1.union (by rw [IntegrableOn, Measure.restrict_eq_zero.mpr (by simp)]; exact integrable_zero_measure)).union h0
  exact h2.lintegral_lt_top

/-- The spike moved by a number in [0,1] has at most this mass on [0,1]. -/
theorem spike_shift {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ∫⁻ x in Icc 0 1, spike (x-s) ≤ spikeMass := by
  rw [← lintegral_indicator measurableSet_Icc, spikeMass, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_sub_right_eq_self (fun x => (Icc (-1:ℝ) 1).indicator spike x) s]
  refine lintegral_mono fun x => ?_
  change (Icc (0:ℝ) 1).indicator (fun x => spike (x-s)) x ≤ _
  by_cases h : x ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem (show x-s ∈ Icc (-1:ℝ) 1 from
      ⟨by linarith [h.1, hs.2], by linarith [h.2, hs.1]⟩)]
  · rw [indicator_of_notMem h]; exact zero_le

/-- The difference of p(1-p) at two fractions. -/
def gap (u v : ℝ) : ℝ := u*(1-u) - v*(1-v)

theorem spike_mul (x y : ℝ) : spike (x*y) = spike x * spike y := by
  unfold spike
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ENNReal.ofReal_mul (by positivity)]

theorem spike_two (x : ℝ) : spike (2*x) ≤ spike x := by
  rw [spike_mul]
  refine mul_le_of_le_one_left zero_le ?_
  unfold spike
  rw [ENNReal.ofReal_le_one]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)

theorem gap_spike : ∫⁻ u, ∫⁻ v, spike (gap u v) ∂uniform ∂uniform < ∞ := by
  have e (u v : ℝ) : spike (gap u v) = spike (u-v) * spike (u+v-1) := by
    rw [show gap u v = (u-v)*(-(u+v-1)) by unfold gap; ring, spike_mul]
    congr 1; unfold spike; rw [abs_neg]
  have h1 (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ∫⁻ v, spike (gap u v) ∂uniform ≤
      ∫⁻ s in Icc 0 2, spike (2*u-s) * spike (s-1) := by
    rw [uniform, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_add_left_eq_self (fun s => (Icc (0:ℝ) 2).indicator (fun s => spike (2*u-s) * spike (s-1)) s) u]
    refine lintegral_mono fun v => ?_
    change (Icc (0:ℝ) 1).indicator (fun v => spike (gap u v)) v ≤ _
    by_cases h : v ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem h, indicator_of_mem (show u+v ∈ Icc (0:ℝ) 2 from
        ⟨by linarith [h.1, hu.1], by linarith [h.2, hu.2]⟩), e, show 2*u-(u+v) = u-v by ring]
    · rw [indicator_of_notMem h]; exact zero_le
  calc _ ≤ ∫⁻ u in Icc 0 1, ∫⁻ s in Icc 0 2, spike (2*u-s) * spike (s-1) :=
        setLIntegral_mono' measurableSet_Icc h1
    _ = ∫⁻ s in Icc 0 2, ∫⁻ u in Icc 0 1, spike (2*u-s) * spike (s-1) :=
        lintegral_lintegral_swap (by fun_prop)
    _ ≤ ∫⁻ s in Icc 0 2, spikeMass * spike (s-1) := by
        refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
        rw [lintegral_mul_const _ (by fun_prop)]
        refine mul_le_mul_left ?_ _
        refine (lintegral_mono fun u => ?_).trans (spike_shift (s := s/2) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        rw [show 2*u-s = 2*(u-s/2) by ring]; exact spike_two _
    _ = spikeMass * ∫⁻ s in Icc 0 2, spike (s-1) := lintegral_const_mul _ (by fun_prop)
    _ ≤ spikeMass * spikeMass := by
        refine mul_le_mul_right ?_ _
        rw [← lintegral_indicator measurableSet_Icc, spikeMass, ← lintegral_indicator measurableSet_Icc,
          ← lintegral_sub_right_eq_self (fun x => (Icc (-1:ℝ) 1).indicator spike x) 1]
        refine lintegral_mono fun x => ?_
        change (Icc (0:ℝ) 2).indicator (fun x => spike (x-1)) x ≤ _
        by_cases h : x ∈ Icc (0:ℝ) 2
        · rw [indicator_of_mem h, indicator_of_mem (show x-1 ∈ Icc (-1:ℝ) 1 from
            ⟨by linarith [h.1], by linarith [h.2]⟩)]
        · rw [indicator_of_notMem h]; exact zero_le
    _ < ∞ := ENNReal.mul_lt_top spikeMass_lt spikeMass_lt

theorem edge_spike : ∫⁻ u, spike (u*(1-u)) ∂uniform < ∞ := by
  have h (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : spike (u*(1-u)) ≤ 2*(spike u + spike (u-1)) := by
    have two (x : ℝ) (hx : 1/2 ≤ x) (hx1 : x ≤ 1) : spike x ≤ 2 := by
      unfold spike
      rw [abs_of_pos (by linarith), ← ENNReal.ofReal_ofNat]
      refine ENNReal.ofReal_le_ofReal ?_
      calc x^(-(3/4):ℝ) ≤ (1/2)^(-(3/4):ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by norm_num)
        _ = 2^(3/4:ℝ) := by rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
        _ ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have s1 : spike (1-u) = spike (u-1) := by unfold spike; rw [abs_sub_comm]
    rw [spike_mul, ← s1]
    rcases le_total u (1/2) with h1 | h1
    · calc _ ≤ spike u * 2 := mul_le_mul_right (two _ (by linarith) (by linarith [hu.1])) _
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_right le_self_add _
    · calc _ ≤ 2 * spike (1-u) := mul_le_mul_left (two _ h1 hu.2) _
        _ ≤ _ := mul_le_mul_right le_add_self _
  calc _ ≤ ∫⁻ u in Icc 0 1, 2*(spike u + spike (u-1)) := setLIntegral_mono' measurableSet_Icc h
    _ = 2*((∫⁻ u in Icc 0 1, spike (u-0)) + ∫⁻ u in Icc 0 1, spike (u-1)) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]; simp
    _ ≤ 2*(spikeMass + spikeMass) := mul_le_mul_right
        (add_le_add (spike_shift ⟨le_rfl, zero_le_one⟩) (spike_shift ⟨zero_le_one, le_rfl⟩)) _
    _ < ∞ := ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr ⟨spikeMass_lt, spikeMass_lt⟩)

end OracleCount.RandomCuts
