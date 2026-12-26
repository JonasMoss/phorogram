module

public import CantorBins.Tools
import Mathlib.Tactic

/-!
# Densities on [0,1] with a given slope

`dens h` is the density on [0,1] whose slope is the continuous function `h ≥ 0`. It is close to
`dens h'` if the integrals of `h` and `h'` over all intervals `[0,x]` are close. The functions `h`
and `h'` themselves need not be close.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace CantorBins
open TameBins

variable {h h' : ℝ → ℝ} {x : ℝ}

/-- The integral of the slope over `[0,x]`. -/
def prim (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, h t

/-- The function with slope `h` and mean 1 on [0,1]. -/
def base (h : ℝ → ℝ) (x : ℝ) : ℝ := 1 + prim h x - ∫ t in (0 : ℝ)..1, prim h t

/-- **The density on [0,1] with slope `h`.** -/
def dens (h : ℝ → ℝ) : ℝ → ℝ := (Icc 0 1).indicator (base h)

/-- What is asked of a slope. The bound makes `dens h` positive on [0,1]. -/
structure Slope (h : ℝ → ℝ) : Prop where
  cont : Continuous h
  nonneg : ∀ x, 0 ≤ h x
  le : ∀ x, h x ≤ 1 / 4

theorem Slope.hasDerivAt_prim (hs : Slope h) (x : ℝ) : HasDerivAt (prim h) (h x) x :=
  intervalIntegral.integral_hasDerivAt_right (hs.cont.intervalIntegrable _ _)
    (hs.cont.stronglyMeasurableAtFilter _ _) hs.cont.continuousAt

theorem Slope.hasDerivAt (hs : Slope h) (x : ℝ) : HasDerivAt (base h) (h x) x :=
  ((hs.hasDerivAt_prim x).const_add 1).sub_const _

theorem Slope.cont_prim (hs : Slope h) : Continuous (prim h) :=
  continuous_iff_continuousAt.2 fun x => (hs.hasDerivAt_prim x).continuousAt

theorem Slope.cont_base (hs : Slope h) : Continuous (base h) :=
  continuous_iff_continuousAt.2 fun x => (hs.hasDerivAt x).continuousAt

theorem dens_eq (hx : x ∈ Icc (0 : ℝ) 1) : dens h x = base h x := indicator_of_mem hx _

theorem dens_out (hx : x ∉ Icc (0 : ℝ) 1) : dens h x = 0 := indicator_of_notMem hx _

/-- **Close integrals give close densities.** -/
theorem dens_close (hs : Slope h) (hs' : Slope h') {s : ℝ}
    (hc : ∀ x ∈ Icc (0 : ℝ) 1, |prim h x - prim h' x| ≤ s) (hx : x ∈ Icc (0 : ℝ) 1) :
    |dens h x - dens h' x| ≤ 2 * s := by
  have h1 : |(∫ t in (0 : ℝ)..1, prim h t) - ∫ t in (0 : ℝ)..1, prim h' t| ≤ s := by
    rw [← intervalIntegral.integral_sub (hs.cont_prim.intervalIntegrable _ _)
      (hs'.cont_prim.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := s)
      (f := fun x => prim h x - prim h' x) fun x hx => by
        rw [uIoc_of_le zero_le_one] at hx; exact hc x ⟨hx.1.le, hx.2⟩
    simpa using this
  rw [dens_eq hx, dens_eq hx, base, base]
  have h2 := hc x hx
  rw [abs_le] at *
  constructor <;> linarith

theorem prim_zero (x : ℝ) : prim (fun _ => 0) x = 0 := by simp [prim]

theorem slope_zero : Slope fun _ => 0 := ⟨continuous_const, fun _ => le_rfl, fun _ => by norm_num⟩

/-- `dens h` is within `2 B` of 1 if `h ≤ B`. -/
theorem Slope.near (hs : Slope h) {B : ℝ} (hB : ∀ x, h x ≤ B) (hx : x ∈ Icc (0 : ℝ) 1) :
    |dens h x - 1| ≤ 2 * B := by
  have h1 := dens_close hs slope_zero (s := B) (fun x hx => ?_) hx
  · rwa [dens_eq (h := fun _ => 0) hx, base, prim_zero, show (∫ t in (0 : ℝ)..1,
      prim (fun _ => 0) t) = 0 by simp [prim_zero], add_zero, sub_zero] at h1
  · rw [prim_zero, sub_zero, prim]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x) (C := B)
      (f := h) fun x _ => by rw [Real.norm_of_nonneg (hs.nonneg x)]; exact hB x
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at this
    exact this.trans (mul_le_of_le_one_right ((hs.nonneg 0).trans (hB 0)) hx.2)

theorem Slope.bounds (hs : Slope h) (hx : x ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ dens h x ∧ dens h x ≤ 3 / 2 := by
  have := abs_le.1 (hs.near hs.le hx)
  constructor <;> linarith [this.1, this.2]

theorem isDomain_dens (h : ℝ → ℝ) : IsDomain (dens h) (Icc 0 1) :=
  ⟨isClosed_Icc, ordConnected_Icc, fun _ hx => dens_out hx⟩

theorem Slope.density (hs : Slope h) : Density (dens h) := by
  have hi : IntegrableOn (base h) (Icc 0 1) := hs.cont_base.continuousOn.integrableOn_Icc
  refine ⟨hs.cont_base.measurable.indicator measurableSet_Icc, fun x => ?_,
    (integrable_indicator_iff measurableSet_Icc).2 hi, ?_⟩
  · by_cases hx : x ∈ Icc (0 : ℝ) 1
    · linarith [(hs.bounds hx).1]
    · rw [dens_out hx]
  · rw [dens, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp only [base]
    have h1 : IntervalIntegrable (fun x => 1 + prim h x) volume 0 1 :=
      (continuous_const.add hs.cont_prim).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 intervalIntegrable_const,
      intervalIntegral.integral_add intervalIntegrable_const (hs.cont_prim.intervalIntegrable _ _)]
    simp

theorem Slope.isDensity (hs : Slope h) : FreeCuts.IsDensity (dens h) := by
  have hd := hs.density
  refine ⟨hd.meas, hd.nonneg, fun x hx => dens_out hx, hd.integrable, ?_⟩
  refine Eq.trans ?_ hd.total
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => dens_out hx

theorem Slope.le_two (hs : Slope h) (x : ℝ) : dens h x ≤ 3 / 2 := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hs.bounds hx).2
  · rw [dens_out hx]; norm_num

/-! ## The derivative -/

theorem dens_eventually (hx : x ∈ Ioo (0 : ℝ) 1) : dens h =ᶠ[𝓝 x] base h := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using dens_eq (Ioo_subset_Icc_self hy)

theorem Slope.deriv (hs : Slope h) (hx : x ∈ Ioo (0 : ℝ) 1) : deriv (dens h) x = h x :=
  (dens_eventually hx).deriv_eq.trans (hs.hasDerivAt x).deriv

theorem dens_eventually_out (hx : x ∉ Icc (0 : ℝ) 1) : dens h =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy using dens_out hy

theorem deriv_out (hx : x ∉ Icc (0 : ℝ) 1) : _root_.deriv (dens h) x = 0 := by
  rw [(dens_eventually_out hx).deriv_eq]; simp

theorem Slope.hasDerivWithinAt (hs : Slope h) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (dens h) (h x) (Icc 0 1) x :=
  (hs.hasDerivAt x).hasDerivWithinAt.congr (fun _ hy => dens_eq hy) (dens_eq hx)

theorem Slope.contDiffOn (hs : Slope h) : ContDiffOn ℝ 1 (dens h) (Icc 0 1) := by
  have : ContDiff ℝ 1 (base h) := contDiff_one_iff_deriv.2 ⟨fun x =>
    (hs.hasDerivAt x).differentiableAt, by
       rw [show _root_.deriv (base h) = h from funext fun x => (hs.hasDerivAt x).deriv]
       exact hs.cont⟩
  exact this.contDiffOn.congr fun x hx => dens_eq hx

/-- **The density is strictly increasing** if the slope vanishes on no interval. -/
theorem Slope.strictMono (hs : Slope h)
    (hz : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ x ∈ Icc a b, 0 < h x) :
    StrictMonoOn (dens h) (Icc 0 1) := by
  intro a ha b hb hab
  rw [dens_eq ha, dens_eq hb]
  have h1 : 0 < ∫ t in a..b, h t := intervalIntegral.integral_pos hab hs.cont.continuousOn
    (fun x _ => hs.nonneg x) (hz a b ha.1 hab hb.2)
  have h2 : prim h b - prim h a = ∫ t in a..b, h t :=
    intervalIntegral.integral_interval_sub_left (hs.cont.intervalIntegrable _ _)
      (hs.cont.intervalIntegrable _ _)
  simp only [base]; linarith

/-- A set in [0,1] has at most 3/2 of its length as probability. -/
theorem Slope.law_le (hs : Slope h) {S : Set ℝ} (hS : MeasurableSet S) (h1 : S ⊆ Icc 0 1) :
    (law (dens h)).real S ≤ 3 / 2 * volume.real S := by
  have hfin : volume S ≠ ∞ := ((measure_mono h1).trans_lt
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  rw [show (law (dens h)).real S = ∫ x in S, dens h x from hs.density.real_eq hS]
  have h2 := setIntegral_mono_on (g := fun _ => (3 / 2 : ℝ)) hs.density.integrable.integrableOn
    (integrableOn_const hfin) hS fun x _ => hs.le_two x
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
  exact h2

/-- The place where the slope is not zero. -/
def active (h : ℝ → ℝ) : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | h x ≠ 0}

theorem Slope.measurable_active (hs : Slope h) : MeasurableSet (active h) :=
  measurableSet_Icc.inter (hs.cont.measurable (measurableSet_singleton 0)).compl

theorem Slope.slopeMass_eq (hs : Slope h) :
    slopeMass (dens h) = (law (dens h)).real (active h) := by
  refine congrArg ENNReal.toReal (measure_congr ?_)
  have hac : law (dens h) ≪ volume := withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le (Measure.ae_ne volume (0 : ℝ)),
    hac.ae_le (Measure.ae_ne volume (1 : ℝ))] with x h4 h5
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · by_cases h3 : x ∈ Icc (0 : ℝ) 1
    · refine ⟨h3, ?_⟩
      rw [← hs.deriv ⟨lt_of_le_of_ne h3.1 (Ne.symm h4), lt_of_le_of_ne h3.2 h5⟩]
      exact h2
    · exact absurd (deriv_out h3) h2
  · have h3 := h2.1
    change _root_.deriv (dens h) x ≠ 0
    rw [hs.deriv ⟨lt_of_le_of_ne h3.1 (Ne.symm h4), lt_of_le_of_ne h3.2 h5⟩]
    exact h2.2

/-- The probability of a nonzero slope. -/
theorem Slope.slopeMass_le (hs : Slope h) :
    slopeMass (dens h) ≤ 3 / 2 * volume.real {x ∈ Icc (0 : ℝ) 1 | h x ≠ 0} :=
  hs.slopeMass_eq.trans_le (hs.law_le hs.measurable_active fun _ hx => hx.1)

/-- Close densities whose slopes are zero at nearly the same places have close slope masses. -/
theorem slopeMass_close (hs : Slope h) (hs' : Slope h') {e : ℝ}
    (hc : ∀ x ∈ Icc (0 : ℝ) 1, |dens h x - dens h' x| ≤ e) : slopeMass (dens h) ≤
      slopeMass (dens h') + e + 3 / 2 * volume.real {x ∈ Icc (0 : ℝ) 1 | h' x = 0 ∧ h x ≠ 0} := by
  have := hs.density.prob
  have := hs'.density.prob
  have m1 := hs.measurable_active
  have m2 := hs'.measurable_active
  have h1 : (law (dens h)).real (active h) ≤
      (law (dens h)).real (active h') + (law (dens h)).real (active h \ active h') := by
    refine le_trans (measureReal_mono fun x hx => ?_) (measureReal_union_le _ _)
    by_cases h2 : x ∈ active h'
    exacts [.inl h2, .inr ⟨hx, h2⟩]
  have h2 := mean_close hs.density hs'.density (isDomain_dens h) (isDomain_dens h') hc
    (u := (active h').indicator 1) (measurable_one.indicator m2)
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun x => indicator_le_self' (f := 1) (fun _ _ => zero_le_one) x)
  rw [integral_indicator_one m2, integral_indicator_one m2] at h2
  have h3 := hs.law_le (m1.diff m2) fun x hx => hx.1.1
  have h4 : active h \ active h' = {x ∈ Icc (0 : ℝ) 1 | h' x = 0 ∧ h x ≠ 0} := by
    ext x
    refine ⟨fun hx => ⟨hx.1.1, by_contra fun h5 => hx.2 ⟨hx.1.1, h5⟩, hx.1.2⟩,
      fun hx => ⟨⟨hx.1, hx.2.2⟩, fun h5 => h5.2 hx.2.1⟩⟩
  rw [h4] at h1 h3
  rw [hs.slopeMass_eq, hs'.slopeMass_eq]
  linarith [(abs_le.1 h2).2]

end CantorBins
