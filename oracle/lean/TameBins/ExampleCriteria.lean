module

public import TameBins.Defs

/-!
# Criteria for the class of densities with finitely many pieces

`GoodEnd f l t` collects what `Shape`, `LogShape` and `GapEnds` ask at the end `l`. At a point near
which `f` is constant or positive and smooth it holds automatically (`GoodEnd.of_const`,
`GoodEnd.of_smooth`). So it is enough to check finitely many ends, and to check the pieces locally:
near each other point `f` is constant, or `Bent`. This is `inClass`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {f t : ℝ → ℝ} {l : Filter ℝ} {z x K C : ℝ}

/-- `f` meets the conditions of `Shape`, `LogShape` and `GapEnds` at the end `l`. -/
structure GoodEnd (f : ℝ → ℝ) (l : Filter ℝ) (t : ℝ → ℝ) : Prop where
  order_lim : ∃ L : EReal, Tendsto (fun x => (order f t x : EReal)) l (𝓝 L)
  log_lim : ∃ L : EReal,
    Tendsto (fun x => (((order f t x - 1) * |Real.log (t x)| : ℝ) : EReal)) l (𝓝 L)
  gap : IntegrableAtFilter (fun x => √|deriv f x|) l ∨
    ((∀ᶠ x in l, AnalyticAt ℝ f x) ∧
      ((∀ᶠ x in l, 0 ≤ deriv (deriv fun y => t y * f y) x) ∨
        ∀ᶠ x in l, deriv (deriv fun y => t y * f y) x ≤ 0) ∧
      Tendsto (fun x => t x ^ 2 * deriv (deriv fun y => t y * f y) x / (t x * f x)) l (𝓝 0))

/-- Near `x` the function `f` is positive and C² with `f' ≠ 0`, and `f'' ≠ 0` at `x`, or `f'' = 0`
in a neighbourhood of `x`. -/
structure Bent (f : ℝ → ℝ) (x : ℝ) : Prop where
  pos : 0 < f x
  smooth : ContDiffAt ℝ 2 f x
  slope : deriv f x ≠ 0
  second : deriv (deriv f) x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, deriv (deriv f) y = 0

/-! ## Limits of the order -/

/-- `|log t| → ∞` at every end. -/
theorem tendsto_abs_log (h : IsEnd l t) : Tendsto (fun x => |Real.log (t x)|) l atTop := by
  rcases h with ⟨h | h, rfl⟩ | ⟨z, h, rfl⟩
  · subst h
    exact tendsto_abs_atTop_atTop.comp (Real.tendsto_log_atTop.comp tendsto_abs_atTop_atTop)
  · subst h
    exact tendsto_abs_atTop_atTop.comp (Real.tendsto_log_atTop.comp tendsto_abs_atBot_atTop)
  · have h1 : l ≤ 𝓝[≠] z := by
      rcases h with rfl | rfl
      · exact nhdsWithin_mono z fun y (hy : z < y) => hy.ne'
      · exact nhdsWithin_mono z fun y (hy : y < z) => hy.ne
    have h2 : Tendsto (fun x => x - z) (𝓝[≠] z) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun x => x - z) (𝓝 z) (𝓝 (z - z)) :=
          (continuous_id.sub continuous_const).tendsto z
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact sub_ne_zero.2 hy
    have h3 := tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp (h2.mono_left h1))
    refine h3.congr fun x => ?_
    simp [Real.log_abs]

/-- An order less than one: the logarithmic limit is `-∞`. -/
theorem logLim_of_lt (h : IsEnd l t) {L : ℝ} (hL : L < 1) (hf : Tendsto (order f t) l (𝓝 L)) :
    ∃ M : EReal, Tendsto (fun x => (((order f t x - 1) * |Real.log (t x)| : ℝ) : EReal)) l (𝓝 M) :=
  ⟨⊥, EReal.tendsto_coe_nhds_bot_iff.2 <|
    (hf.sub_const 1).neg_mul_atTop (by linarith) (tendsto_abs_log h)⟩

/-- An order greater than one: the logarithmic limit is `∞`. -/
theorem logLim_of_gt (h : IsEnd l t) {L : ℝ} (hL : 1 < L) (hf : Tendsto (order f t) l (𝓝 L)) :
    ∃ M : EReal, Tendsto (fun x => (((order f t x - 1) * |Real.log (t x)| : ℝ) : EReal)) l (𝓝 M) :=
  ⟨⊤, EReal.tendsto_coe_nhds_top_iff.2 <|
    (hf.sub_const 1).pos_mul_atTop (by linarith) (tendsto_abs_log h)⟩

/-- An infinite order: the logarithmic limit is `∞`. -/
theorem logLim_of_top (h : IsEnd l t) (hf : Tendsto (order f t) l atTop) :
    ∃ M : EReal, Tendsto (fun x => (((order f t x - 1) * |Real.log (t x)| : ℝ) : EReal)) l (𝓝 M) :=
  ⟨⊤, EReal.tendsto_coe_nhds_top_iff.2 <|
    (tendsto_atTop_add_const_right l (-1) hf).atTop_mul_atTop₀ (tendsto_abs_log h)⟩

/-- A finite order other than one, and `√|f'|` integrable. -/
theorem GoodEnd.of_order (h : IsEnd l t) {L : ℝ} (hL : L ≠ 1) (hf : Tendsto (order f t) l (𝓝 L))
    (hg : IntegrableAtFilter (fun x => √|deriv f x|) l) : GoodEnd f l t :=
  ⟨⟨L, (continuous_coe_real_ereal.tendsto L).comp hf⟩,
    hL.lt_or_gt.elim (logLim_of_lt h · hf) (logLim_of_gt h · hf), Or.inl hg⟩

/-- An infinite order, and `√|f'|` integrable. -/
theorem GoodEnd.of_top (h : IsEnd l t) (hf : Tendsto (order f t) l atTop)
    (hg : IntegrableAtFilter (fun x => √|deriv f x|) l) : GoodEnd f l t :=
  ⟨⟨⊤, EReal.tendsto_coe_nhds_top_iff.2 hf⟩, logLim_of_top h hf, Or.inl hg⟩

/-! ## Quiet ends -/

/-- At a point where `f'` and `f'/f` are bounded, the order tends to 0. -/
theorem order_tendsto_zero (hl : l = 𝓝[>] z ∨ l = 𝓝[<] z) (hK : 0 ≤ K)
    (h : ∀ᶠ x in l, |deriv f x| ≤ K * f x) : Tendsto (order f fun x => |x - z|) l (𝓝 0) := by
  have h1 : l ≤ 𝓝 z := by rcases hl with rfl | rfl <;> exact nhdsWithin_le_nhds
  have h2 : Tendsto (fun x => |x - z| * K) l (𝓝 0) := by
    have : Tendsto (fun x => |x - z| * K) (𝓝 z) (𝓝 (|z - z| * K)) :=
      ((continuous_id.sub continuous_const).abs.mul continuous_const).tendsto z
    simpa using this.mono_left h1
  have key : ∀ᶠ x in l, 0 ≤ order f (fun x => |x - z|) x ∧
      order f (fun x => |x - z|) x ≤ |x - z| * K := by
    filter_upwards [h] with x hx
    unfold order
    rcases le_or_gt (f x) 0 with h0 | h0
    · have : |deriv f x| = 0 :=
        le_antisymm (hx.trans (mul_nonpos_of_nonneg_of_nonpos hK h0)) (abs_nonneg _)
      rw [this]
      constructor
      · simp
      · simp only [mul_zero, zero_div]; positivity
    · refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ h0, mul_assoc]
      gcongr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)

/-- `√|f'|` is integrable on each side of a point near which `f'` is bounded. -/
theorem integrableAt_of_bounded (hl : l = 𝓝[>] z ∨ l = 𝓝[<] z)
    (h : ∀ᶠ x in l, |deriv f x| ≤ C) : IntegrableAtFilter (fun x => √|deriv f x|) l := by
  have hm : Measurable fun x => √|deriv f x| := (measurable_deriv f).abs.sqrt
  have hb : l.IsBoundedUnder (· ≤ ·) (norm ∘ fun x => √|deriv f x|) := by
    refine ⟨√C, eventually_map.2 (h.mono fun x hx => ?_)⟩
    simp only [Function.comp, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hx
  rcases hl with rfl | rfl
  · exact Measure.FiniteAtFilter.integrableAtFilter hm.stronglyMeasurable.stronglyMeasurableAtFilter
      (volume.finiteAt_nhdsWithin z _) hb
  · exact Measure.FiniteAtFilter.integrableAtFilter hm.stronglyMeasurable.stronglyMeasurableAtFilter
      (volume.finiteAt_nhdsWithin z _) hb

/-- A side of a point near which `f'` and `f'/f` are bounded is good. -/
theorem GoodEnd.quiet (hl : l = 𝓝[>] z ∨ l = 𝓝[<] z) (hK : 0 ≤ K)
    (h : ∀ᶠ x in l, |deriv f x| ≤ K * f x) (h' : ∀ᶠ x in l, |deriv f x| ≤ C) :
    GoodEnd f l fun x => |x - z| :=
  .of_order (Or.inr ⟨z, hl, rfl⟩) zero_ne_one (order_tendsto_zero hl hK h)
    (integrableAt_of_bounded hl h')

/-- What holds near a point on one side also holds near each of the points there. -/
theorem spread {p : ℝ → Prop} (hl : l = 𝓝[>] z ∨ l = 𝓝[<] z) (h : ∀ᶠ x in l, p x) :
    ∀ᶠ x in l, ∀ᶠ y in 𝓝 x, p y := by
  rcases hl with rfl | rfl
  · filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with x h1 h2
    rwa [isOpen_Ioi.nhdsWithin_eq h2] at h1
  · filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with x h1 h2
    rwa [isOpen_Iio.nhdsWithin_eq h2] at h1

theorem continuousAt_deriv_of_contDiffAt (h : ContDiffAt ℝ 1 f x) : ContinuousAt (deriv f) x := by
  rw [show deriv f = fun x => fderiv ℝ f x 1 from funext fun _ => fderiv_apply_one_eq_deriv.symm]
  exact (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

theorem deriv_eq_zero_of_const {c : ℝ} (hl : l = 𝓝[>] z ∨ l = 𝓝[<] z)
    (h : ∀ᶠ x in l, f x = c) : ∀ᶠ x in l, deriv f x = 0 := by
  filter_upwards [spread hl h] with x hx
  have h1 : f =ᶠ[𝓝 x] fun _ => c := hx
  rw [h1.deriv_eq, deriv_const]

/-- Next to a flat piece of any height. -/
theorem GoodEnd.of_const {c : ℝ} (hl : l = 𝓝[>] z ∨ l = 𝓝[<] z) (h : ∀ᶠ x in l, f x = c) :
    GoodEnd f l fun x => |x - z| :=
  .quiet (K := 0) (C := 0) hl le_rfl
    ((deriv_eq_zero_of_const hl h).mono fun x hx => by simp [hx])
    ((deriv_eq_zero_of_const hl h).mono fun x hx => by simp [hx])

/-- Next to a point where `f` agrees with a positive C¹ function `g`. -/
theorem GoodEnd.of_eq {g : ℝ → ℝ} (hl : l = 𝓝[>] z ∨ l = 𝓝[<] z) (hf : ∀ᶠ x in l, f x = g x)
    (hg : ContDiffAt ℝ 1 g z) (h0 : 0 < g z) : GoodEnd f l fun x => |x - z| := by
  have h1 : l ≤ 𝓝 z := by rcases hl with rfl | rfl <;> exact nhdsWithin_le_nhds
  have hd : ∀ᶠ x in l, deriv f x = deriv g x :=
    (spread hl hf).mono fun x hx => Filter.EventuallyEq.deriv_eq hx
  have hc : ContinuousAt (deriv g) z := continuousAt_deriv_of_contDiffAt hg
  have h2 : ∀ᶠ x in l, |deriv g x| < |deriv g z| + 1 :=
    h1 (hc.abs.eventually_lt_const (lt_add_one _))
  have h3 : ∀ᶠ x in l, g z / 2 < g x := h1 (hg.continuousAt.eventually_const_lt (half_lt_self h0))
  refine .quiet (K := (|deriv g z| + 1) / (g z / 2)) (C := |deriv g z| + 1) hl (by positivity) ?_ ?_
  · filter_upwards [hf, hd, h2, h3] with x a b c d
    rw [a, b, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    gcongr
  · filter_upwards [hd, h2] with x b c
    rw [b]; exact c.le

/-- Next to a point near which `f` is C¹ and positive. -/
theorem GoodEnd.of_smooth (hl : l = 𝓝[>] z ∨ l = 𝓝[<] z) (hf : ContDiffAt ℝ 1 f z)
    (h0 : 0 < f z) : GoodEnd f l fun x => |x - z| :=
  .of_eq hl (Eventually.of_forall fun _ => rfl) hf h0

/-! ## Pieces -/

theorem Bent.continuousAt (h : Bent f x) : ContinuousAt (deriv (deriv f)) x := by
  have h1 : ContDiffAt ℝ 1 (deriv f) x := by
    rw [show deriv f = fun x => fderiv ℝ f x 1 from funext fun _ => fderiv_apply_one_eq_deriv.symm]
    exact (h.smooth.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact continuousAt_deriv_of_contDiffAt h1

theorem Bent.eventually (h : Bent f x) : ∀ᶠ y in 𝓝 x, Bent f y := by
  have h1 : ContinuousAt (deriv f) x :=
    continuousAt_deriv_of_contDiffAt (h.smooth.of_le (by norm_num))
  have h2 : ∀ᶠ y in 𝓝 x, deriv (deriv f) y ≠ 0 ∨ ∀ᶠ y in 𝓝 y, deriv (deriv f) y = 0 := by
    rcases h.second with h2 | h2
    · exact (h.continuousAt.eventually_ne h2).mono fun _ => Or.inl
    · exact h2.eventually_nhds.mono fun _ => Or.inr
  filter_upwards [h.smooth.continuousAt.eventually_const_lt h.pos, h.smooth.eventually (by simp),
    h1.eventually_ne h.slope, h2] with y a b c d
  exact ⟨a, b, c, d⟩

/-- An interval all of whose points are bent is one curved piece. -/
theorem curved_of_bent {a b : ℝ} (h : ∀ x ∈ Ioo a b, Bent f x) : Curved f a b := by
  have hs : ContDiffOn ℝ 2 f (Ioo a b) := fun x hx => (h x hx).smooth.contDiffWithinAt
  have hc : ContinuousOn (deriv (deriv f)) (Ioo a b) := fun x hx =>
    (h x hx).continuousAt.continuousWithinAt
  refine ⟨fun x hx => (h x hx).pos, hs, fun x hx => (h x hx).slope, ?_⟩
  have o1 : IsOpen (Ioo a b ∩ deriv (deriv f) ⁻¹' Ioi 0) :=
    hc.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have o2 : IsOpen (Ioo a b ∩ deriv (deriv f) ⁻¹' Iio 0) :=
    hc.isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have o3 : IsOpen {x | ∀ᶠ y in 𝓝 x, deriv (deriv f) y = 0} := isOpen_setOfPred_eventually_nhds
  have hsign : (∀ x ∈ Ioo a b, 0 ≤ deriv (deriv f) x) ∨ ∀ x ∈ Ioo a b, deriv (deriv f) x ≤ 0 := by
    have cover : Ioo a b ⊆ (Ioo a b ∩ deriv (deriv f) ⁻¹' Ioi 0) ∪
        ((Ioo a b ∩ deriv (deriv f) ⁻¹' Iio 0) ∪ {x | ∀ᶠ y in 𝓝 x, deriv (deriv f) y = 0}) := by
      intro x hx
      rcases (h x hx).second with h1 | h1
      · rcases h1.lt_or_gt with h2 | h2
        · exact Or.inr (Or.inl ⟨hx, h2⟩)
        · exact Or.inl ⟨hx, h2⟩
      · exact Or.inr (Or.inr h1)
    have disj : Disjoint (Ioo a b ∩ deriv (deriv f) ⁻¹' Ioi 0)
        ((Ioo a b ∩ deriv (deriv f) ⁻¹' Iio 0) ∪ {x | ∀ᶠ y in 𝓝 x, deriv (deriv f) y = 0}) := by
      rw [Set.disjoint_left]
      rintro x ⟨_, h1⟩ (⟨_, h2⟩ | h2)
      · exact lt_asymm (show 0 < deriv (deriv f) x from h1) h2
      · exact (show 0 < deriv (deriv f) x from h1).ne' (show ∀ᶠ y in 𝓝 x, _ from h2).self_of_nhds
    rcases isPreconnected_Ioo.subset_or_subset o1 (o2.union o3) disj cover with h1 | h1
    · exact Or.inl fun x hx => (show 0 < deriv (deriv f) x from (h1 hx).2).le
    · refine Or.inr fun x hx => ?_
      rcases h1 hx with ⟨_, h2⟩ | h2
      · exact (show deriv (deriv f) x < 0 from h2).le
      · exact (show ∀ᶠ y in 𝓝 x, _ from h2).self_of_nhds.le
  have hd : DifferentiableOn ℝ f (Ioo a b) := hs.differentiableOn (by norm_num)
  have hd2 : DifferentiableOn ℝ (deriv f) (Ioo a b) :=
    (hs.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).differentiableOn (by norm_num)
  rcases hsign with h1 | h1
  · refine Or.inl (convexOn_of_deriv2_nonneg (convex_Ioo a b) hd.continuousOn ?_ ?_ ?_) <;>
      rw [interior_Ioo] <;> assumption
  · refine Or.inr (concaveOn_of_deriv2_nonpos (convex_Ioo a b) hd.continuousOn ?_ ?_ ?_) <;>
      rw [interior_Ioo] <;> assumption

/-- An interval near each point of which `f` is constant is one flat piece. -/
theorem const_of_locally {a b : ℝ} (h : ∀ x ∈ Ioo a b, ∃ c, ∀ᶠ y in 𝓝 x, f y = c) :
    ∃ c, ∀ x ∈ Ioo a b, f x = c := by
  rcases (Ioo a b).eq_empty_or_nonempty with h0 | ⟨x₀, h0⟩
  · exact ⟨0, by simp [h0]⟩
  refine ⟨f x₀, fun x hx => ?_⟩
  have hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x := fun x hx => by
    obtain ⟨c, hc⟩ := h x hx
    exact (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hx h0

/-- **The criterion.** Off a finite set `f` is locally constant or bent, and both ends of the line
and both sides of the points of the finite set are good. -/
theorem inClass (hf : Density f) (Z : Finset ℝ)
    (h : ∀ x ∉ Z, (∃ c, ∀ᶠ y in 𝓝 x, f y = c) ∨ Bent f x)
    (top : GoodEnd f atTop fun x => |x|) (bot : GoodEnd f atBot fun x => |x|)
    (hZ : ∀ z ∈ Z, GoodEnd f (𝓝[>] z) (fun x => |x - z|) ∧ GoodEnd f (𝓝[<] z) fun x => |x - z|) :
    Shape f ∧ LogShape f ∧ GapEnds f := by
  have ends : ∀ l t, IsEnd l t → GoodEnd f l t := by
    rintro l t (⟨rfl | rfl, rfl⟩ | ⟨z, hl, rfl⟩)
    · exact top
    · exact bot
    · by_cases hz : z ∈ Z
      · rcases hl with rfl | rfl
        exacts [(hZ z hz).1, (hZ z hz).2]
      · have h1 : l ≤ 𝓝 z := by rcases hl with rfl | rfl <;> exact nhdsWithin_le_nhds
        rcases h z hz with ⟨c, hc⟩ | hb
        · exact .of_const hl (h1 hc)
        · exact .of_smooth hl (hb.smooth.of_le (by norm_num)) hb.pos
  refine ⟨⟨hf, ⟨Z, fun a b _ hab => ?_⟩, fun l t hl => (ends l t hl).order_lim⟩,
    fun l t hl => (ends l t hl).log_lim, fun l t hl => (ends l t hl).gap⟩
  have h' : ∀ x ∈ Ioo a b, (∃ c, ∀ᶠ y in 𝓝 x, f y = c) ∨ Bent f x := fun x hx =>
    h x fun hxZ => hab x hxZ hx
  have o1 : IsOpen {x | ∃ c, ∀ᶠ y in 𝓝 x, f y = c} := isOpen_iff_mem_nhds.2 fun x ⟨c, hc⟩ =>
    hc.eventually_nhds.mono fun y hy => ⟨c, hy⟩
  have o2 : IsOpen {x | Bent f x} := isOpen_iff_mem_nhds.2 fun x hx => Bent.eventually hx
  have disj : Disjoint {x | ∃ c, ∀ᶠ y in 𝓝 x, f y = c} {x | Bent f x} := by
    rw [Set.disjoint_left]
    rintro x ⟨c, hc⟩ hb
    exact hb.slope ((hasDerivAt_const x c).congr_of_eventuallyEq hc).deriv
  rcases isPreconnected_Ioo.subset_or_subset o1 o2 disj h' with h1 | h1
  · obtain ⟨c, hc⟩ := const_of_locally h1
    rcases eq_or_ne c 0 with rfl | h0
    · exact Or.inl hc
    · refine Or.inr (Or.inl ?_)
      rcases (Ioo a b).eq_empty_or_nonempty with he | ⟨x, hx⟩
      · exact ⟨1, one_pos, by simp [he]⟩
      · exact ⟨c, lt_of_le_of_ne (hc x hx ▸ hf.nonneg x) h0.symm, hc⟩
  · exact Or.inr (Or.inr (curved_of_bent h1))

/-- `inClass` for a density that is C² and positive with `f' ≠ 0` and `f'' ≠ 0` off a finite set. -/
theorem inClass_of_smooth (hf : Density f) (Z : Finset ℝ)
    (h : ∀ x ∉ Z, 0 < f x ∧ ContDiffAt ℝ 2 f x ∧ deriv f x ≠ 0 ∧ deriv (deriv f) x ≠ 0)
    (top : GoodEnd f atTop fun x => |x|) (bot : GoodEnd f atBot fun x => |x|)
    (hZ : ∀ z ∈ Z, GoodEnd f (𝓝[>] z) (fun x => |x - z|) ∧ GoodEnd f (𝓝[<] z) fun x => |x - z|) :
    Shape f ∧ LogShape f ∧ GapEnds f :=
  inClass hf Z (fun x hx => have ⟨p, q, r, s⟩ := h x hx; Or.inr ⟨p, q, r, Or.inl s⟩)
    top bot hZ

end TameBins
