module

public import TameBins.TameEnds
public import TameBins.ExampleEnds
import Mathlib.Tactic

/-!
# The rate near an end, from a logarithmic moment

Let `t` be the distance to an end and `u = |log t|`. The rate `(f |f'|)^(1/3)` is the geometric mean
of `u^q f`, `t u^q |f'|` and `1 / (t u^(2q))`, so it is at most their sum. The last one is
integrable for `q > 1/2`, and the first one by assumption. If `f` falls with the distance, the
second one is integrable too, since `t u^q f'` is the derivative of a bounded monotone function:
`t u^q f` minus a primitive of `(t u^q)' f`. This is `IsEnd.rate_of_falls`.
-/

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins

variable {f t : ℝ → ℝ} {l : Filter ℝ} {q B : ℝ}

theorem geom_le_add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a * b * c) ^ (1 / 3 : ℝ) ≤ a + b + c := by
  have h1 : a * b * c ≤ (a + b + c) ^ 3 := by
    calc a * b * c ≤ (a + b + c) * (a + b + c) * (a + b + c) := by gcongr <;> linarith
      _ = _ := by ring
  calc (a * b * c) ^ (1 / 3 : ℝ) ≤ ((a + b + c) ^ 3) ^ (1 / 3 : ℝ) := by gcongr
    _ = a + b + c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem Side.interior_mem (hl : Side l) {S : Set ℝ} (hS : S ∈ l) : interior S ∈ l := by
  have h : ∀ᶠ x in l, ∀ᶠ y in 𝓝 x, y ∈ S := by
    rcases hl with hl | ⟨z, hl⟩
    exacts [spread_line hl hS, spread hl hS]
  exact h.mono fun x hx => mem_interior_iff_mem_nhds.2 hx

theorem line_ne_point (h : l = atTop ∨ l = atBot) : ¬∃ z, l = 𝓝[>] z ∨ l = 𝓝[<] z := by
  rintro ⟨z, h'⟩
  have hne : l.NeBot := by rcases h with rfl | rfl <;> infer_instance
  have h3 : l ≤ 𝓝 z := by rcases h' with rfl | rfl <;> exact nhdsWithin_le_nhds
  refine hne.ne (disjoint_self.1 ?_)
  rcases h with rfl | rfl
  exacts [(disjoint_nhds_atTop z).mono_left h3, (disjoint_nhds_atBot z).mono_left h3]

/-- The logarithm of the distance: `|log t| = s log t` grows with the slope `τ / t`. -/
theorem IsEnd.log_dir (hl : IsEnd l t) : ∃ σ τ s : ℝ, Dir l τ ∧ (σ = 1 ∨ σ = -1) ∧ s * σ = τ ∧
    (τ = 1 ∨ τ = -1) ∧
    ∀ᶠ x in l, 0 < t x ∧ HasDerivAt t σ x ∧ 1 < s * Real.log (t x) ∧
      |Real.log (t x)| = s * Real.log (t x) := by
  obtain ⟨σ, τ, hd, hσ, hτ, ht⟩ := hl.dir
  have hu := (tendsto_abs_log hl).eventually_gt_atTop 1
  have hτ1 : τ = 1 ∨ τ = -1 := by rcases hd with h | h <;> simp [h.1]
  rcases hl with ⟨h, rfl⟩ | ⟨z, h, rfl⟩
  · have h1 : ∀ᶠ x in l, 1 ≤ |x| := by
      rcases h with rfl | rfl
      exacts [tendsto_abs_atTop_atTop.eventually_ge_atTop 1,
        tendsto_abs_atBot_atTop.eventually_ge_atTop 1]
    have hτ2 : τ = σ := (hτ.resolve_right fun h2 => line_ne_point h h2.1).2
    refine ⟨σ, σ, 1, hτ2 ▸ hd, hσ, one_mul _, hσ, ?_⟩
    filter_upwards [h1, ht, hu] with x a b c
    have h2 := abs_of_nonneg (Real.log_nonneg a)
    rw [h2] at c
    exact ⟨b.1, b.2, by rwa [one_mul], by rwa [one_mul]⟩
  · have h1 : ∀ᶠ x in l, |x - z| ≤ 1 := by
      have h2 : ∀ᶠ x in 𝓝 z, |x - z| < 1 := by
        have : ContinuousAt (fun x => |x - z|) z := by fun_prop
        exact this.eventually_lt_const (by simp)
      have h3 : l ≤ 𝓝 z := by rcases h with rfl | rfl <;> exact nhdsWithin_le_nhds
      exact (h2.filter_mono h3).mono fun x hx => le_of_lt hx
    have hτ2 : τ = -σ := (hτ.resolve_left fun h2 => line_ne_point h2.1 ⟨z, h⟩).2
    refine ⟨σ, τ, -1, hd, hσ, by rw [hτ2]; ring, hτ1, ?_⟩
    filter_upwards [h1, ht, hu] with x a b c
    have h2 := abs_of_nonpos (Real.log_nonpos b.1.le a)
    rw [h2] at c
    exact ⟨b.1, b.2, by linarith, by rw [h2]; ring⟩

/-- `1 / (t |log t|^(2q))` is integrable at every end if `q > 1/2`. -/
theorem IsEnd.integrable_log (hl : IsEnd l t) (hq : 1 / 2 < q) :
    IntegrableAtFilter (fun x => (t x)⁻¹ * |Real.log (t x)| ^ (-(2 * q))) l := by
  obtain ⟨σ, τ, s, hd, hσ, hs, hτ, ht⟩ := hl.log_dir
  have h0 : 1 - 2 * q < 0 := by linarith
  have key : ∀ᶠ x in l, HasDerivAt (fun x => (s * Real.log (t x)) ^ (1 - 2 * q) / (1 - 2 * q))
      (τ * ((t x)⁻¹ * |Real.log (t x)| ^ (-(2 * q)))) x := by
    filter_upwards [ht] with x ⟨a, b, c, d⟩
    refine ((((b.log a.ne').const_mul s).rpow_const (p := 1 - 2 * q)
      (Or.inl (by linarith))).div_const (1 - 2 * q)).congr_deriv ?_
    rw [d, ← hs, show 1 - 2 * q - 1 = -(2 * q) by ring]
    field_simp [h0.ne]
  have pos : ∀ᶠ x in l, 0 ≤ (t x)⁻¹ * |Real.log (t x)| ^ (-(2 * q)) :=
    ht.mono fun x hx => mul_nonneg (inv_nonneg.2 hx.1.le) (Real.rpow_nonneg (abs_nonneg _) _)
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have h1 := hd.integrable_of_upper (B := 0) (by
    filter_upwards [key, pos] with x h1 h2
    refine ⟨h1.differentiableAt, ?_⟩
    rw [h1.deriv, ← mul_assoc, hτ2, one_mul]
    exact h2) (by
    filter_upwards [ht] with x ⟨a, b, c, d⟩
    exact div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by linarith) _) h0.le)
  obtain ⟨S, hS, h2⟩ := h1
  have hm := hl.measurable
  refine hl.side.integrable_of_le (by fun_prop) ?_ ⟨S, hS, h2.const_mul τ⟩
  filter_upwards [key, pos] with x h3 h4
  rw [h3.deriv, ← mul_assoc, hτ2, one_mul, abs_of_nonneg h4]

/-- A bounded primitive near an end. -/
theorem Side.primitive (hl : Side l) {k : ℝ → ℝ} (hm : Measurable k) (hk : IntegrableAtFilter k l)
    (hc : ∀ᶠ x in l, ContinuousAt k x) : ∃ (P : ℝ → ℝ) (C : ℝ), (∀ x, |P x| ≤ C) ∧
      ∀ᶠ x in l, HasDerivAt P (k x) x := by
  obtain ⟨S, hS, h1⟩ := hk
  have hK : Integrable ((interior S).indicator k) :=
    (integrable_indicator_iff isOpen_interior.measurableSet).2 (h1.mono_set interior_subset)
  refine ⟨fun x => ∫ y in 0..x, (interior S).indicator k y,
    ∫ y, ‖(interior S).indicator k y‖, fun x => ?_, ?_⟩
  · rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    exact setIntegral_le_integral hK.norm (ae_of_all _ fun y => norm_nonneg _)
  · filter_upwards [hl.interior_mem hS, hc] with x hx h2
    have h3 : (interior S).indicator k =ᶠ[𝓝 x] k :=
      eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy => indicator_of_mem hy _
    have h4 := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x)
      hK.intervalIntegrable
      ((hm.indicator isOpen_interior.measurableSet).stronglyMeasurable.stronglyMeasurableAtFilter)
      (h2.congr h3.symm)
    rwa [indicator_of_mem hx] at h4

/-- **The rate at an end where `f` falls with the distance.** A moment of `|log t|` of order more
than 1/2 is enough. -/
theorem IsEnd.rate_of_falls (hl : IsEnd l t) (hq : 1 / 2 < q) (hm : Measurable f)
    (hf : ∀ᶠ x in l, 0 ≤ f x ∧ DifferentiableAt ℝ f x) (hs : ∀ᶠ x in l, deriv t x * deriv f x ≤ 0)
    (hi : IntegrableAtFilter (fun x => |Real.log (t x)| ^ q * f x) l) :
    IntegrableAtFilter (rate f) l := by
  obtain ⟨σ, τ, s, hd, hσ, hsσ, hτ, ht⟩ := hl.log_dir
  have hmt := hl.measurable
  have hq0 : 0 < q := by linarith
  have hs1 : |s| = 1 := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    all_goals
      first
      | (have : s = 1 := by linarith) ; simp [this]
      | (have : s = -1 := by linarith) ; simp [this]
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  set V : ℝ → ℝ := fun x => t x * (s * Real.log (t x)) ^ q with hV
  set W : ℝ → ℝ := fun x => σ * (s * Real.log (t x)) ^ q +
    s * σ * q * (s * Real.log (t x)) ^ (q - 1) with hW
  have dV : ∀ᶠ x in l, HasDerivAt V (W x) x := by
    filter_upwards [ht] with x ⟨a, b, c, d⟩
    refine (b.mul (((b.log a.ne').const_mul s).rpow_const (p := q)
      (Or.inl (by linarith)))).congr_deriv ?_
    have := a.ne'
    simp only [hW]
    field_simp
  have cW : ∀ᶠ x in l, ContinuousAt W x := by
    filter_upwards [ht] with x ⟨a, b, c, d⟩
    have h1 : ContinuousAt (fun x => s * Real.log (t x)) x :=
      ((b.log a.ne').const_mul s).continuousAt
    exact (continuousAt_const.mul (h1.rpow_const (Or.inl (by linarith)))).add
      (continuousAt_const.mul (h1.rpow_const (Or.inl (by linarith))))
  have bW : ∀ᶠ x in l, |W x| ≤ (1 + q) * |Real.log (t x)| ^ q := by
    filter_upwards [ht] with x ⟨a, b, c, d⟩
    rw [d]
    have h1 : 0 < (s * Real.log (t x)) ^ q := Real.rpow_pos_of_pos (by linarith) _
    have h2 : 0 < (s * Real.log (t x)) ^ (q - 1) := Real.rpow_pos_of_pos (by linarith) _
    have h3 : (s * Real.log (t x)) ^ (q - 1) ≤ (s * Real.log (t x)) ^ q :=
      Real.rpow_le_rpow_of_exponent_le c.le (by linarith)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, hs1, hσ1, abs_of_pos h1, abs_of_pos h2, abs_of_pos hq0]
    nlinarith
  obtain ⟨S, hS, h1⟩ := id hi
  obtain ⟨P, C, hP, dP⟩ := hl.side.primitive (k := fun x => W x * f x) (by fun_prop)
    (hl.side.integrable_of_le (by fun_prop) (g := fun x => (1 + q) * (|Real.log (t x)| ^ q * f x))
      (by
        filter_upwards [bW, hf] with x a b
        rw [abs_mul, abs_of_nonneg b.1, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right a b.1) ⟨S, hS, h1.const_mul (1 + q)⟩)
    (by
      filter_upwards [cW, hf] with x a b
      exact a.mul b.2.continuousAt)
  have dM : ∀ᶠ x in l, HasDerivAt (fun x => V x * f x - P x) (V x * deriv f x) x := by
    filter_upwards [dV, hf, dP] with x a b c
    exact ((a.mul b.2.hasDerivAt).sub c).congr_deriv (by ring)
  have pV : ∀ᶠ x in l, 0 < V x ∧ V x = t x * |Real.log (t x)| ^ q := by
    filter_upwards [ht] with x ⟨a, b, c, d⟩
    exact ⟨mul_pos a (Real.rpow_pos_of_pos (by linarith) _), by rw [d]⟩
  have hsf : ∀ᶠ x in l, σ * (V x * deriv f x) ≤ 0 := by
    filter_upwards [hs, ht, pV] with x a b c
    rw [b.2.1.deriv] at a
    have := mul_le_mul_of_nonneg_left a c.1.le
    linarith
  have hM : IntegrableAtFilter (deriv fun x => V x * f x - P x) l := by
    rcases (show τ = σ ∨ τ = -σ by
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp) with e | e
    · refine hd.integrable_of_lower (B := -C) ?_ ?_
      · filter_upwards [dM, hsf] with x a b
        exact ⟨a.differentiableAt, by rw [a.deriv, e]; exact b⟩
      · filter_upwards [pV, hf] with x a b
        have := mul_nonneg a.1.le b.1
        linarith [(abs_le.1 (hP x)).2]
    · have hmono : ∀ᶠ x in l, DifferentiableAt ℝ (fun x => V x * f x - P x) x ∧
          0 ≤ τ * deriv (fun x => V x * f x - P x) x := by
        filter_upwards [dM, hsf] with x a b
        exact ⟨a.differentiableAt, by rw [a.deriv, e]; linarith⟩
      refine hd.integrable_of_upper (B := C + 1) hmono ?_
      by_contra hn
      obtain ⟨x₀, h2, h3⟩ := ((not_eventually.1 hn).and_eventually (hd.lower hmono)).exists
      refine hl.not_integrable one_pos ?_ hi
      filter_upwards [h3, pV, hf] with x a b c
      have h4 := (abs_le.1 (hP x)).1
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) c.1), ← mul_assoc, ← b.2]
      linarith [not_le.1 h2]
  have h2 := (hi.add hM.norm).add (hl.integrable_log hq)
  refine hl.side.integrable_of_le ((hm.mul (measurable_deriv f).abs).pow_const _) ?_ h2
  filter_upwards [ht, dM, pV, hf] with x ⟨a, b, c, d⟩ e g h
  have h3 : 0 < |Real.log (t x)| := by rw [d]; linarith
  have h4 : 0 < |Real.log (t x)| ^ q := Real.rpow_pos_of_pos h3 _
  simp only [Pi.add_apply]
  rw [rate, e.deriv, Real.norm_eq_abs, abs_mul, abs_of_pos g.1, g.2, abs_of_nonneg
    (Real.rpow_nonneg (mul_nonneg h.1 (abs_nonneg _)) _)]
  refine le_trans (le_of_eq ?_) (geom_le_add (mul_nonneg h4.le h.1) (by positivity) (by positivity))
  congr 1
  rw [Real.rpow_neg h3.le, two_mul, Real.rpow_add h3]
  field_simp

/-- The rate at a point near which `f` is bounded and monotone. -/
theorem rate_of_bounded {τ z : ℝ} (hl : l = 𝓝[>] z ∨ l = 𝓝[<] z) (hd : Dir l τ)
    (hf : Integrable f) (hm : Measurable f)
    (hD : ∀ᶠ x in l, 0 ≤ f x ∧ f x ≤ B ∧ DifferentiableAt ℝ f x)
    (hs : (∀ᶠ x in l, 0 ≤ τ * deriv f x) ∨ ∀ᶠ x in l, τ * deriv f x ≤ 0) :
    IntegrableAtFilter (rate f) l := by
  have h1 : IntegrableAtFilter (deriv f) l := by
    rcases hs with hs | hs
    · refine hd.integrable_of_upper ?_ (hD.mono fun x hx => hx.2.1)
      filter_upwards [hD, hs] with x a b using ⟨a.2.2, b⟩
    · refine hd.integrable_of_lower ?_ (hD.mono fun x hx => hx.1)
      filter_upwards [hD, hs] with x a b using ⟨a.2.2, b⟩
  have hside : Side l := Or.inr ⟨z, hl⟩
  have h2 : IntegrableAtFilter (fun _ : ℝ => (1 : ℝ)) l := by
    have h3 : volume.FiniteAtFilter l := by
      rcases hl with rfl | rfl <;> exact volume.finiteAt_nhdsWithin z _
    obtain ⟨S, hS, h4⟩ := h3
    exact ⟨S, hS, integrableOn_const h4.ne⟩
  refine hside.integrable_of_le ((hm.mul (measurable_deriv f).abs).pow_const _) ?_
    (((hf.integrableAtFilter l).add h1.norm).add h2)
  filter_upwards [hD] with x h
  simp only [Pi.add_apply]
  rw [rate, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (mul_nonneg h.1 (abs_nonneg _)) _)]
  have := geom_le_add h.1 (abs_nonneg (deriv f x)) zero_le_one
  rwa [mul_one] at this

end TameBins
