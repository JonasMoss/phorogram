module

public import TameBins.NormalPlain
import Mathlib.Tactic

/-!
# When no end is critical

A density `f` in the class has no critical end if and only if `E|X|^q` and `∫ f^(1+r)` are finite for
some `q, r > 0` (`noCritical_iff`). The first moment excludes the critical tails, and the second one
the critical poles. So `f` need not be bounded, and it need not have a mean.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins
open Rest (End CurvedEnd)
open Zone (dist pt)
open Zone.Calc (base side near isEnd pt_eq dist_eq)

variable {f t : ℝ → ℝ} {l : Filter ℝ} {e : End} {q r γ : ℝ}

/-! ## A critical end has no moment -/

/-- **A lower bound at an end of order 1**: `f ≥ c t^(-γ)`, for `γ > 1` at an end of the line, and for
`γ < 1` at a pole. -/
theorem lower_of_order (hf : Shape f) (hl : IsEnd l t) (ho : Tendsto (order f t) l (𝓝 1))
    (h : ((l = atTop ∨ l = atBot) ∧ 1 < γ) ∨
      (∃ z, l = 𝓝[>] z ∨ l = 𝓝[<] z) ∧ γ < 1 ∧ Tendsto f l atTop) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in l, 0 < t x ∧ 0 < f x ∧ c ≤ t x ^ γ * f x := by
  have hne := hl.side.neBot
  rcases hf.near_end hl with h0 | ⟨hd, hs⟩
  · have h1 : Tendsto (order f t) l (𝓝 0) :=
      tendsto_const_nhds.congr' (h0.mono fun x hx => by simp [order, hx])
    exact (zero_ne_one (tendsto_nhds_unique h1 ho)).elim
  obtain ⟨σ, τ, hdir, hσ, hτ, ht⟩ := hl.dir
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have excl (z) (h1 : l = atTop ∨ l = atBot) (h2 : l = 𝓝[>] z ∨ l = 𝓝[<] z) : False :=
    line_ne_point h1 ⟨z, h2⟩
  have hg : ∀ᶠ x in l, HasDerivAt (fun x => t x ^ γ * f x)
      (t x ^ (γ - 1) * (γ * σ * f x + t x * deriv f x)) x := by
    filter_upwards [hd, ht] with x h1 h2
    refine ((h2.2.rpow_const (p := γ) (.inl h2.1.ne')).mul h1.2.hasDerivAt).congr_deriv ?_
    rw [show t x ^ γ = t x * t x ^ (γ - 1) by rw [Real.rpow_sub_one h2.1.ne']; field_simp [h2.1.ne']]
    ring
  have habs {x : ℝ} (hx : 0 < f x) : t x * |deriv f x| = order f t x * f x := by
    rw [order, div_mul_cancel₀ _ hx.ne']
  have key : ∀ᶠ x in l, 0 ≤ τ * (γ * σ * f x + t x * deriv f x) := by
    rcases h with ⟨hi, hγ⟩ | ⟨⟨z, hi⟩, hγ, htop⟩
    · have e : τ = σ := by
        rcases hτ with h | ⟨⟨z, h⟩, -⟩
        exacts [h.2, (excl z hi h).elim]
      filter_upwards [hd, ht, ho.eventually (gt_mem_nhds hγ)] with x h1 h2 h3
      have h4 := habs h1.1
      have h5 : -(t x * |deriv f x|) ≤ σ * (t x * deriv f x) := by
        rw [show t x * |deriv f x| = |t x * deriv f x| by rw [abs_mul, abs_of_pos h2.1]]
        rcases hσ with rfl | rfl
        · rw [one_mul]; exact neg_abs_le _
        · rw [neg_one_mul]; exact neg_le_neg (le_abs_self _)
      have h6 : order f t x * f x ≤ γ * f x := by have := h1.1; gcongr
      calc 0 ≤ γ * f x + σ * (t x * deriv f x) := by linarith
        _ = γ * (σ * σ) * f x + σ * (t x * deriv f x) := by rw [hσ2, mul_one]
        _ = _ := by rw [e]; ring
    · have e : τ = -σ := by
        rcases hτ with h | h
        exacts [(excl z h.1 hi).elim, h.2]
      have up : ∀ᶠ x in l, 0 ≤ τ * deriv f x := by
        refine (sign_mul (hdir.imp And.left And.left) hs).resolve_right fun hs => ?_
        obtain ⟨x₀, h1⟩ := (hdir.lower (g := fun x => -f x) (by
          filter_upwards [hs, hd] with x h1 h2
          exact ⟨h2.2.neg, by rw [deriv.fun_neg]; linarith⟩)).exists
        obtain ⟨x, h2, h3⟩ := (h1.and (htop.eventually_gt_atTop (f x₀))).exists
        linarith
      filter_upwards [hd, ht, up, ho.eventually (lt_mem_nhds hγ)] with x h1 h2 h3 h4
      have h5 := habs h1.1
      have h6 : |deriv f x| = τ * deriv f x := by
        rw [← abs_of_nonneg h3, abs_mul]
        rcases hσ with rfl | rfl <;> simp [e]
      have h7 : γ * f x ≤ order f t x * f x := by have := h1.1; gcongr
      rw [h6] at h5
      calc 0 ≤ t x * (τ * deriv f x) - γ * f x := by linarith
        _ = t x * (τ * deriv f x) - γ * (σ * σ) * f x := by rw [hσ2, mul_one]
        _ = _ := by rw [e]; ring
  have hlow := hdir.lower (g := fun x => t x ^ γ * f x) (by
    filter_upwards [hg, key, ht] with x h1 h2 h3
    refine ⟨h1.differentiableAt, ?_⟩
    rw [h1.deriv, mul_left_comm]
    exact mul_nonneg (Real.rpow_nonneg h3.1.le _) h2)
  obtain ⟨x₀, h1, h2, h3⟩ := (hlow.and (hd.and ht)).exists
  refine ⟨t x₀ ^ γ * f x₀, mul_pos (Real.rpow_pos_of_pos h3.1 _) h2.1, ?_⟩
  filter_upwards [h1, hd, ht] with x h4 h5 h6 using ⟨h6.1, h5.1, h4⟩

/-- **A simple condition.** If `E|X|^q` and `∫ f^(1+r)` are finite for some `q, r > 0`, then no end is
critical. -/
theorem noCritical_of_moments (hf : Shape f) (hq : 0 < q) (h1 : Integrable fun x => |x| ^ q * f x)
    (hr : 0 < r) (h2 : Integrable fun x => f x ^ (1 + r)) : NoCritical f := by
  rintro e - ⟨ho, hc⟩
  have hl := isEnd e
  have line (hi : e.filter = atTop ∨ e.filter = atBot) (hd : dist e = fun x => |x|) : False := by
    rw [hd] at ho hl
    obtain ⟨c, hc, h⟩ := lower_of_order hf hl ho (γ := 1 + q) (.inl ⟨hi, by linarith⟩)
    refine hl.not_integrable (h := fun x => |x| ^ q * f x) hc ?_ (h1.integrableAtFilter _)
    filter_upwards [h] with x ⟨h3, h4, h5⟩
    rw [abs_of_nonneg (show 0 ≤ |x| ^ q * f x by positivity), ← mul_assoc]
    rwa [Real.rpow_add h3, Real.rpow_one] at h5
  have pole (hi : ∃ z, e.filter = 𝓝[>] z ∨ e.filter = 𝓝[<] z) (htop : Tendsto f e.filter atTop) :
      False := by
    obtain ⟨c, hc, h⟩ := lower_of_order hf hl ho (γ := (1 + r)⁻¹)
      (.inr ⟨hi, inv_lt_one_of_one_lt₀ (by linarith), htop⟩)
    refine hl.not_integrable (h := fun x => f x ^ (1 + r)) (c := c ^ (1 + r)) (by positivity) ?_
      (h2.integrableAtFilter _)
    filter_upwards [h] with x ⟨h3, h4, h5⟩
    rw [abs_of_nonneg (show 0 ≤ f x ^ (1 + r) by positivity)]
    calc c ^ (1 + r) ≤ (dist e x ^ (1 + r)⁻¹ * f x) ^ (1 + r) := by gcongr
      _ = _ := by
        rw [Real.mul_rpow (by positivity) h4.le, ← Real.rpow_mul h3.le,
          inv_mul_cancel₀ (by linarith), Real.rpow_one]
  cases e with
  | top => exact line (.inl rfl) rfl
  | bot => exact line (.inr rfl) rfl
  | right z => exact pole ⟨z, .inl rfl⟩ hc
  | left z => exact pole ⟨z, .inr rfl⟩ hc

/-- Bounded densities need the first condition only. -/
theorem noCritical_of_bounded (hf : Shape f) {B : ℝ} (hB : ∀ x, f x ≤ B) (hq : 0 < q)
    (h1 : Integrable fun x => |x| ^ q * f x) : NoCritical f := by
  have hd := hf.density
  refine noCritical_of_moments hf hq h1 one_pos ?_
  refine (hd.integrable.const_mul B).mono' (hd.meas.pow_const _).aestronglyMeasurable
    (.of_forall fun x => ?_)
  have h2 := hd.nonneg x
  rw [Real.norm_of_nonneg (by positivity), show (1 : ℝ) + 1 = (2 : ℕ) by norm_num,
    Real.rpow_natCast, sq]
  gcongr
  exact hB x

/-! ## The condition is exact -/

/-- Near an end `f` is constant or curved. -/
theorem end_kind (hf : Shape f) (e : End) :
    (∃ c, ∀ᶠ x in e.filter, f x = c) ∨ CurvedEnd f e := by
  obtain ⟨Z, hZ⟩ := hf.pieces
  obtain ⟨a, b, hT, hfree⟩ := (isEnd e).exists_seg Z
  rcases Rest.gap_kind hZ hfree with h | ⟨c, -, h⟩ | h
  · exact .inl ⟨0, eventually_of_mem hT h⟩
  · exact .inl ⟨c, eventually_of_mem hT h⟩
  · exact .inr ⟨_, hT, Exhaust.ordConnected_seg a b, h⟩

/-- **The power bound**, in terms of the distance: at an end that is not critical, `f` is bounded, or
at most `C t^(-γ)` with an exponent on the good side of 1. -/
theorem upper_of_not_critical (hf : Shape f) (he : CurvedEnd f e) (hc : ¬ Zone.Critical f e) :
    ∃ C γ : ℝ, ((e.filter = atTop ∨ e.filter = atBot) ∧ 1 < γ ∨
      (∃ z, e.filter = 𝓝[>] z ∨ e.filter = 𝓝[<] z) ∧ γ < 1) ∧
        ∀ᶠ x in e.filter, f x ≤ C * dist e x ^ (-γ) := by
  obtain ⟨C, γ, hγ, h⟩ := Zone.Calc.exists_pow hf he hc
  have h0 (z : ℝ) : Tendsto (fun x => |x - z|) (𝓝 z) (𝓝 0) := by
    have : Continuous fun x => |x - z| := by fun_prop
    simpa using this.tendsto z
  have hne : (atTop : Filter ℝ) ≠ 𝓝[>] 0 := fun h => line_ne_point (.inl rfl) ⟨0, .inl h⟩
  refine ⟨C, γ, ?_, ?_⟩
  · cases e <;> simp only [near, End.filter] at hγ ⊢
    · exact .inl ⟨by simp, (hγ.resolve_right fun h => hne h.1).2⟩
    · exact .inl ⟨by simp, (hγ.resolve_right fun h => hne h.1).2⟩
    · exact .inr ⟨⟨_, .inl rfl⟩, (hγ.resolve_left fun h => hne h.1.symm).2⟩
    · exact .inr ⟨⟨_, .inr rfl⟩, (hγ.resolve_left fun h => hne h.1.symm).2⟩
  · cases e with
    | top =>
      filter_upwards [tendsto_abs_atTop_atTop.eventually h, eventually_gt_atTop 0] with x h1 h2
      simpa [pt, Zone.dist, abs_of_pos h2] using h1
    | bot =>
      filter_upwards [tendsto_abs_atBot_atTop.eventually h, eventually_lt_atBot 0] with x h1 h2
      simpa [pt, Zone.dist, abs_of_neg h2] using h1
    | right z =>
      have h1 : Tendsto (fun x => |x - z|) (𝓝[>] z) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(h0 z).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x hx using abs_pos.2 (sub_ne_zero.2 (ne_of_gt hx))
      filter_upwards [h1.eventually h, self_mem_nhdsWithin] with x h2 (h3 : z < x)
      simpa [pt, Zone.dist, abs_of_pos (sub_pos.2 h3)] using h2
    | left z =>
      have h1 : Tendsto (fun x => |x - z|) (𝓝[<] z) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(h0 z).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x hx using abs_pos.2 (sub_ne_zero.2 (ne_of_lt hx))
      filter_upwards [h1.eventually h, self_mem_nhdsWithin] with x h2 (h3 : x < z)
      simpa [pt, Zone.dist, abs_of_neg (sub_neg.2 h3)] using h2

/-- Gluing: a function is integrable if it is at each end. -/
theorem integrable_of_ends {g : ℝ → ℝ} (h : ∀ e : End, IntegrableAtFilter g e.filter) :
    Integrable g := by
  refine integrable_iff_integrableAtFilter_atBot_atTop.2 ⟨⟨h .bot, h .top⟩, fun z => ?_⟩
  have h3 : IntegrableAtFilter g (𝓝[{z}] z) :=
    ⟨{z}, self_mem_nhdsWithin, integrableOn_singleton
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)⟩
  rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT, ← nhdsWithin_singleton]
  exact IntegrableAtFilter.sup_iff.2
    ⟨IntegrableAtFilter.sup_iff.2 ⟨h (.left z), h (.right z)⟩, h3⟩

theorem power_at_bounded (hd : Density f) (e : End) (hr : 0 < r) {B : ℝ}
    (hB : ∀ᶠ x in e.filter, f x ≤ B) : IntegrableAtFilter (fun x => f x ^ (1 + r)) e.filter := by
  refine (isEnd e).side.integrable_of_le (hd.meas.pow_const _) (g := fun x => B ^ r * f x) ?_
    ((hd.integrable.const_mul _).integrableAtFilter _)
  filter_upwards [hB] with x hx
  have h2 := hd.nonneg x
  rw [abs_of_nonneg (Real.rpow_nonneg h2 _), Real.rpow_add_of_nonneg h2 zero_le_one hr.le,
    Real.rpow_one, mul_comm]
  gcongr

theorem power_at (hf : Shape f) (hc : NoCritical f) (e : End) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IntegrableAtFilter (fun x => f x ^ (1 + r)) e.filter := by
  have hd := hf.density
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  rcases end_kind hf e with ⟨c, h⟩ | he
  · exact hp.mono fun r hr => power_at_bounded hd e hr (h.mono fun x hx => hx.le)
  obtain ⟨C, γ, hγ, h⟩ := upper_of_not_critical hf he (hc e he)
  have h1 : Tendsto (fun r => γ * (1 + r)) (𝓝[>] 0) (𝓝 γ) := by
    have : Continuous fun r : ℝ => γ * (1 + r) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (e.filter = atTop ∨ e.filter = atBot) ∧ 1 < γ * (1 + r) ∨
      (∃ z, e.filter = 𝓝[>] z ∨ e.filter = 𝓝[<] z) ∧ γ * (1 + r) < 1 := by
    rcases hγ with ⟨hi, hγ⟩ | ⟨hi, hγ⟩
    · exact (h1.eventually (lt_mem_nhds hγ)).mono fun r hr => .inl ⟨hi, hr⟩
    · exact (h1.eventually (gt_mem_nhds hγ)).mono fun r hr => .inr ⟨hi, hr⟩
  obtain ⟨σ, τ, -, -, -, ht⟩ := (isEnd e).dir
  filter_upwards [hp, h2] with r hr h2
  refine (isEnd e).side.integrable_of_le (hd.meas.pow_const _)
    (g := fun x => |C| ^ (1 + r) * dist e x ^ (-(γ * (1 + r)))) ?_ ?_
  · filter_upwards [h, ht] with x h3 h4
    have h5 := hd.nonneg x
    have h6 := h4.1
    rw [abs_of_nonneg (Real.rpow_nonneg h5 _), ← neg_mul, Real.rpow_mul h6.le,
      ← Real.mul_rpow (abs_nonneg _) (by positivity)]
    refine Real.rpow_le_rpow h5 (h3.trans ?_) (by linarith)
    gcongr
    exact le_abs_self C
  · obtain ⟨s, hs, h3⟩ := (isEnd e).integrable_rpow h2
    exact ⟨s, hs, h3.const_mul _⟩

theorem moment_at_line (hf : Shape f) (hc : NoCritical f) {e : End}
    (hi : e.filter = atTop ∨ e.filter = atBot) (hd : dist e = fun x => |x|) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), IntegrableAtFilter (fun x => |x| ^ q * f x) e.filter := by
  have hden := hf.density
  have hl := isEnd e
  have hm (q : ℝ) : Measurable fun x => |x| ^ q * f x := by have := hden.meas; fun_prop
  have h1 : ∀ᶠ x in e.filter, 1 ≤ |x| := by
    rcases hi with hi | hi <;> rw [hi]
    exacts [tendsto_abs_atTop_atTop.eventually_ge_atTop 1,
      tendsto_abs_atBot_atTop.eventually_ge_atTop 1]
  rcases end_kind hf e with ⟨c, h⟩ | he
  · have h0 : c = 0 := by
      by_contra h0
      refine hl.not_integrable (h := f) (abs_pos.2 h0) ?_ (hden.integrable.integrableAtFilter _)
      filter_upwards [h, h1] with x h2 h3
      rw [h2, hd]
      exact le_mul_of_one_le_left (abs_nonneg _) h3
    refine .of_forall fun q => hl.side.integrable_of_le (hm q) (g := 0) ?_
      ((integrable_zero ℝ ℝ volume).integrableAtFilter _)
    filter_upwards [h] with x h2
    simp [h2, h0]
  obtain ⟨C, γ, hγ, h⟩ := upper_of_not_critical hf he (hc e he)
  have hγ : 1 < γ := (hγ.resolve_right fun h => line_ne_point hi h.1).2
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.2 hγ))] with q hq
  have h2 : IntegrableAtFilter (fun x => C * |x| ^ (-(γ - q))) e.filter := by
    obtain ⟨s, hs, h3⟩ := hl.integrable_rpow (γ := γ - q)
      (.inl ⟨hi, by linarith [show q < γ - 1 from hq]⟩)
    rw [hd] at h3
    exact ⟨s, hs, h3.const_mul _⟩
  refine hl.side.integrable_of_le (hm q) ?_ h2
  filter_upwards [h, h1] with x h3 h4
  have h5 := hden.nonneg x
  have h6 : 0 < |x| := by linarith
  rw [abs_of_nonneg (by positivity), show -(γ - q) = q + -γ by ring, Real.rpow_add h6,
    mul_left_comm]
  rw [hd] at h3
  gcongr

/-- **The condition is exact**: no end is critical if and only if `E|X|^q` and `∫ f^(1+r)` are finite
for some `q, r > 0`. -/
theorem noCritical_iff (hf : Shape f) : NoCritical f ↔
    (∃ q : ℝ, 0 < q ∧ Integrable fun x => |x| ^ q * f x) ∧
      ∃ r : ℝ, 0 < r ∧ Integrable fun x => f x ^ (1 + r) := by
  refine ⟨fun hc => ⟨?_, ?_⟩, fun ⟨⟨q, hq, h1⟩, r, hr, h2⟩ => noCritical_of_moments hf hq h1 hr h2⟩
  · obtain ⟨q, h1, h2, hq : 0 < q⟩ := ((moment_at_line hf hc (e := .top) (.inl rfl) rfl).and
      ((moment_at_line hf hc (e := .bot) (.inr rfl) rfl).and self_mem_nhdsWithin)).exists
    refine ⟨q, hq, integrable_of_ends fun e => ?_⟩
    have near (z : ℝ) (l : Filter ℝ) (hl : Side l) (hz : l ≤ 𝓝 z) :
        IntegrableAtFilter (fun x => |x| ^ q * f x) l := by
      have h3 : ∀ᶠ x in 𝓝 z, |x| < |z| + 1 :=
        continuous_abs.continuousAt.eventually_lt_const (by linarith)
      refine hl.integrable_of_le (by have := hf.density.meas; fun_prop)
        (g := fun x => (|z| + 1) ^ q * f x) ?_
        ((hf.density.integrable.const_mul _).integrableAtFilter _)
      filter_upwards [hz h3] with x (hx : |x| < |z| + 1)
      have := hf.density.nonneg x
      rw [abs_of_nonneg (by positivity)]
      gcongr
    cases e with
    | top => exact h1
    | bot => exact h2
    | right z => exact near z _ (.inr ⟨z, .inl rfl⟩) nhdsWithin_le_nhds
    | left z => exact near z _ (.inr ⟨z, .inr rfl⟩) nhdsWithin_le_nhds
  · have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ poles f,
        IntegrableAtFilter (fun x => f x ^ (1 + r)) (𝓝[>] z) ∧
          IntegrableAtFilter (fun x => f x ^ (1 + r)) (𝓝[<] z) :=
      (poles_finite hf).eventually_all.2 fun z _ =>
        (power_at hf hc (.right z)).and (power_at hf hc (.left z))
    obtain ⟨r, h1, h2, h3, hr : 0 < r⟩ := (h1.and ((power_at hf hc .top).and
      ((power_at hf hc .bot).and self_mem_nhdsWithin))).exists
    refine ⟨r, hr, integrable_of_ends fun e => ?_⟩
    have bdd {z : ℝ} (hz : z ∉ poles f) : ∃ B, ∀ᶠ x in 𝓝 z, f x ≤ B := not_not.1 hz
    cases e with
    | top => exact h2
    | bot => exact h3
    | right z =>
      by_cases hz : z ∈ poles f
      · exact (h1 z hz).1
      · obtain ⟨B, hB⟩ := bdd hz
        exact power_at_bounded hf.density _ hr (hB.filter_mono nhdsWithin_le_nhds)
    | left z =>
      by_cases hz : z ∈ poles f
      · exact (h1 z hz).2
      · obtain ⟨B, hB⟩ := bdd hz
        exact power_at_bounded hf.density _ hr (hB.filter_mono nhdsWithin_le_nhds)

end TameBins
