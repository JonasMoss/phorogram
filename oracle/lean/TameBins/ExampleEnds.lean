module

public import TameBins.ExampleCriteria
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Good ends at infinity, and densities with a known primitive

* `GoodEnd.of_zero`: a density that vanishes near an end of the line.
* `integrableAt_of_decay`: `√|f'|` is integrable at infinity if `|f'| ≤ C / |x|³`.
* `GoodEnd.log_tail`: a tail `φ (log x) / x`. These are the heaviest tails.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {f t : ℝ → ℝ} {l : Filter ℝ} {C : ℝ}

theorem spread_line {p : ℝ → Prop} (hl : l = atTop ∨ l = atBot) (h : ∀ᶠ x in l, p x) :
    ∀ᶠ x in l, ∀ᶠ y in 𝓝 x, p y := by
  rcases hl with rfl | rfl
  · obtain ⟨a, ha⟩ := eventually_atTop.1 h
    filter_upwards [eventually_gt_atTop a] with x hx
    exact (eventually_gt_nhds hx).mono fun y hy => ha y hy.le
  · obtain ⟨a, ha⟩ := eventually_atBot.1 h
    filter_upwards [eventually_lt_atBot a] with x hx
    exact (eventually_lt_nhds hx).mono fun y hy => ha y hy.le

/-! ## Light tails -/

/-- If `|f'| ≤ C / |x|³` near an end of the line, then `√|f'|` is integrable there. -/
theorem integrableAt_of_decay (hl : l = atTop ∨ l = atBot)
    (h : ∀ᶠ x in l, |deriv f x| ≤ C * |x| ^ (-3 : ℝ)) :
    IntegrableAtFilter (fun x => √|deriv f x|) l := by
  have hm : Measurable fun x => √|deriv f x| := (measurable_deriv f).abs.sqrt
  have h1 : IntegrableOn (fun x : ℝ => √C * |x| ^ (-(3 / 2) : ℝ)) (Ioi 1) := by
    have h : IntegrableOn (fun x : ℝ => √C * x ^ (-(3 / 2) : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul √C
    exact h.congr_fun (fun x hx => by simp only [abs_of_pos (zero_lt_one.trans hx)])
      measurableSet_Ioi
  have h2 : IntegrableOn (fun x : ℝ => √C * |x| ^ (-(3 / 2) : ℝ)) (Iio (-1)) := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun x : ℝ => √C * |x| ^ (-(3 / 2) : ℝ))
      (s := Ioi 1)
    have h3 := this.2 h1
    have h4 : (Neg.neg ⁻¹' Ioi (1 : ℝ)) = Iio (-1) := by ext x; simp [lt_neg]
    rw [h4] at h3
    simpa [Function.comp_def] using h3
  have key : ∀ x : ℝ, 1 < |x| → |deriv f x| ≤ C * |x| ^ (-3 : ℝ) →
      ‖√|deriv f x|‖ ≤ √C * |x| ^ (-(3 / 2) : ℝ) := by
    intro x hx h
    have hx0 : 0 < |x| := one_pos.trans hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
    rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_eq_rpow (|x| ^ (-3 : ℝ)),
      ← Real.rpow_mul hx0.le]
    norm_num
  rcases hl with rfl | rfl
  · obtain ⟨a, ha⟩ := eventually_atTop.1 h
    refine ⟨Ioi (max a 1), Ioi_mem_atTop _, ?_⟩
    refine (h1.mono_set (Ioi_subset_Ioi (le_max_right a 1))).mono' hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : max a 1 < x) => ?_)
    have h3 := (le_max_right a 1).trans_lt hx
    exact key x (by rwa [abs_of_pos (one_pos.trans h3)]) (ha x ((le_max_left a 1).trans hx.le))
  · obtain ⟨a, ha⟩ := eventually_atBot.1 h
    refine ⟨Iio (min a (-1)), Iio_mem_atBot _, ?_⟩
    refine (h2.mono_set (Iio_subset_Iio (min_le_right a (-1)))).mono' hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Iio).2 (ae_of_all _ fun x (hx : x < min a (-1)) => ?_)
    have h3 := hx.trans_le (min_le_right a (-1))
    exact key x (by rw [abs_of_neg (by linarith)]; linarith) (ha x (hx.le.trans (min_le_left a _)))

/-- An end of the line near which `f` vanishes. -/
theorem GoodEnd.of_zero (hl : l = atTop ∨ l = atBot) (h : ∀ᶠ x in l, f x = 0) :
    GoodEnd f l fun x => |x| := by
  have hd : ∀ᶠ x in l, deriv f x = 0 := (spread_line hl h).mono fun x hx => by
    have h1 : f =ᶠ[𝓝 x] fun _ => 0 := hx
    rw [h1.deriv_eq, deriv_const]
  refine .of_order (Or.inl ⟨hl, rfl⟩) zero_ne_one
    (tendsto_const_nhds.congr' (hd.mono fun x hx => ?_)) (integrableAt_of_decay (C := 0) hl
      (hd.mono fun x hx => by simp [hx]))
  simp [TameBins.order, hx]

/-! ## Tails of the form `φ (log x) / x` -/

/-- A tail `φ (log x) / x` with `φ' ≤ 0 ≤ φ''`, `-u φ'(u) / φ(u) → L` and `φ''/φ → 0`. The order
tends to 1 and the logarithmic limit is `L`. -/
theorem log_tail_limits {φ φ₁ : ℝ → ℝ} {L : ℝ} (hf : ∀ᶠ x in atTop, f x = φ (Real.log x) / x)
    (h1 : ∀ᶠ u in atTop, HasDerivAt φ (φ₁ u) u) (h0 : ∀ᶠ u in atTop, 0 < φ u)
    (s1 : ∀ᶠ u in atTop, φ₁ u ≤ 0) (l1 : Tendsto (fun u => -φ₁ u * u / φ u) atTop (𝓝 L)) :
    Tendsto (TameBins.order f fun x => |x|) atTop (𝓝 1) ∧
    Tendsto (fun x => (TameBins.order f (fun x => |x|) x - 1) * |Real.log (|x|)|) atTop (𝓝 L) := by
  have hlog := Real.tendsto_log_atTop
  have hd : ∀ᶠ x in atTop, TameBins.order f (fun x => |x|) x =
      1 + -φ₁ (Real.log x) / φ (Real.log x) := by
    filter_upwards [spread_line (Or.inl rfl) hf, hf, hlog.eventually h1, hlog.eventually h0,
      hlog.eventually s1, eventually_gt_atTop 0] with x hx hx' a b c d
    have e1 : f =ᶠ[𝓝 x] fun y => φ (Real.log y) / y := hx
    have e2 : HasDerivAt (fun y => φ (Real.log y) / y)
        ((φ₁ (Real.log x) * x⁻¹ * x - φ (Real.log x) * 1) / x ^ 2) x :=
      (a.comp x (Real.hasDerivAt_log d.ne')).div (hasDerivAt_id x) d.ne'
    have e3 : deriv f x = -((φ (Real.log x) - φ₁ (Real.log x)) / x ^ 2) := by
      rw [e1.deriv_eq, e2.deriv]; field_simp; ring
    have e4 : 0 < φ (Real.log x) - φ₁ (Real.log x) := by linarith
    simp only [TameBins.order]
    rw [e3, abs_neg, abs_of_pos (by positivity : 0 < (φ (Real.log x) - φ₁ (Real.log x)) / x ^ 2),
      hx', abs_of_pos d]
    field_simp
    ring
  have l0 : Tendsto (fun u => -φ₁ u / φ u) atTop (𝓝 0) := by
    have := l1.mul tendsto_inv_atTop_zero
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    field_simp
  constructor
  · have := (l0.comp hlog).const_add 1
    rw [add_zero] at this
    exact this.congr' (hd.mono fun x hx => hx.symm)
  · refine (l1.comp hlog).congr' ?_
    filter_upwards [hd, eventually_gt_atTop 1] with x hx h
    rw [hx, abs_of_pos (one_pos.trans h), abs_of_pos (Real.log_pos h)]
    simp only [Function.comp]
    ring

theorem GoodEnd.log_tail {φ φ₁ φ₂ : ℝ → ℝ} {L : ℝ} (hf : ∀ᶠ x in atTop, f x = φ (Real.log x) / x)
    (h1 : ∀ᶠ u in atTop, HasDerivAt φ (φ₁ u) u) (h2 : ∀ᶠ u in atTop, HasDerivAt φ₁ (φ₂ u) u)
    (h0 : ∀ᶠ u in atTop, 0 < φ u) (s1 : ∀ᶠ u in atTop, φ₁ u ≤ 0) (s2 : ∀ᶠ u in atTop, 0 ≤ φ₂ u)
    (an : ∀ᶠ u in atTop, AnalyticAt ℝ φ u)
    (l1 : Tendsto (fun u => -φ₁ u * u / φ u) atTop (𝓝 L))
    (l2 : Tendsto (fun u => φ₂ u / φ u) atTop (𝓝 0)) : GoodEnd f atTop fun x => |x| := by
  obtain ⟨lim1, lim2⟩ := log_tail_limits hf h1 h0 s1 l1
  have hlog := Real.tendsto_log_atTop
  have hx := hf.and (eventually_gt_atTop 0)
  have hψ : ∀ᶠ x in atTop, |x| * f x = φ (Real.log x) := hx.mono fun x ⟨a, b⟩ => by
    rw [a, abs_of_pos b]; field_simp
  have d1 : ∀ᶠ x in atTop, deriv (fun y => |y| * f y) x = φ₁ (Real.log x) / x := by
    filter_upwards [spread_line (Or.inl rfl) hψ, hlog.eventually h1, eventually_gt_atTop 0]
      with x a b c
    have e1 : (fun y => |y| * f y) =ᶠ[𝓝 x] fun y => φ (Real.log y) := a
    rw [e1.deriv_eq]
    exact (b.comp x (Real.hasDerivAt_log c.ne')).deriv
  have d2 : ∀ᶠ x in atTop, deriv (deriv fun y => |y| * f y) x =
      (φ₂ (Real.log x) - φ₁ (Real.log x)) / x ^ 2 := by
    filter_upwards [spread_line (Or.inl rfl) d1, hlog.eventually h2, eventually_gt_atTop 0]
      with x a b c
    have e1 : (deriv fun y => |y| * f y) =ᶠ[𝓝 x] fun y => φ₁ (Real.log y) / y := a
    have e2 : HasDerivAt (fun y => φ₁ (Real.log y) / y)
        ((φ₂ (Real.log x) * x⁻¹ * x - φ₁ (Real.log x) * 1) / x ^ 2) x :=
      (b.comp x (Real.hasDerivAt_log c.ne')).div (hasDerivAt_id x) c.ne'
    rw [e1.deriv_eq, e2.deriv]
    field_simp
  have l0 : Tendsto (fun u => -φ₁ u / φ u) atTop (𝓝 0) := by
    have := l1.mul tendsto_inv_atTop_zero
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    field_simp
  refine ⟨⟨_, (continuous_coe_real_ereal.tendsto 1).comp lim1⟩,
    ⟨_, (continuous_coe_real_ereal.tendsto L).comp lim2⟩, Or.inr ⟨?_, Or.inl ?_, ?_⟩⟩
  · filter_upwards [spread_line (Or.inl rfl) hf, hlog.eventually an, eventually_gt_atTop 0]
      with x a b c
    have e1 : (fun y => φ (Real.log y) / y) =ᶠ[𝓝 x] f := a.mono fun _ h => h.symm
    exact ((b.comp (analyticAt_log c)).div analyticAt_id c.ne').congr e1
  · filter_upwards [d2, hlog.eventually s1, hlog.eventually s2] with x a b c
    rw [a]
    exact div_nonneg (by linarith) (sq_nonneg _)
  · have := (l2.add l0).comp hlog
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [d2, hψ, eventually_gt_atTop 0] with x a b c
    rw [a, b, abs_of_pos c]
    simp only [Function.comp]
    field_simp
    ring

/-! ## Densities -/

theorem density_of_lintegral (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h : ∫⁻ x, ENNReal.ofReal (f x) = 1) : Density f := by
  refine ⟨hm, h0, (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ h0)).1 (by simp [h]), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable, h]
  rfl

/-- A density on a half-line with a primitive that grows by one. -/
theorem density_of_primitive {g G : ℝ → ℝ} {a m : ℝ} (hg : Measurable g)
    (hd : ∀ x ∈ Ici a, HasDerivAt G (g x) x) (h0 : ∀ x ∈ Ici a, 0 ≤ g x)
    (hG : Tendsto G atTop (𝓝 m)) (hm : m - G a = 1) : Density ((Ici a).indicator g) := by
  have h0' : ∀ x ∈ Ioi a, 0 ≤ g x := fun x hx => h0 x (Ioi_subset_Ici_self hx)
  refine ⟨hg.indicator measurableSet_Ici, indicator_nonneg h0, ?_, ?_⟩
  · rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_deriv_of_nonneg' hd h0' hG
  · rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_nonneg' hd h0' hG, hm]

theorem isDomain_indicator {s D : Set ℝ} {g : ℝ → ℝ} (h : IsClosed D) (h' : D.OrdConnected)
    (hs : s ⊆ D) : IsDomain (s.indicator g) D :=
  ⟨h, h', fun _ hx => indicator_of_notMem (fun h => hx (hs h)) g⟩

theorem isDomain_univ (f : ℝ → ℝ) : IsDomain f univ := ⟨isClosed_univ, ordConnected_univ, by simp⟩

end TameBins
