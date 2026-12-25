module

public import TameBins.GapLastInterface
import Mathlib.Tactic

/-!
# The end of a critical arm

`nearEnd : NearEnd`, Lemma 1 of `oracle/notes/gap-critical-lean.md`. In the coordinate `t` let
`ψ(t) = t f(t)`. As `f` is integrable, `ψ` is not at least `c > 0` near the end. This excludes the wrong
signs of `ψ''` and `ψ'` and gives `ψ → 0`. At a pole with `ψ'' ≥ 0`, `t² f' = t ψ' - ψ` would increase, so
`f' ≤ -c / t²` and `ψ ≥ c / 2` near 0.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Last
open Rest (End CurvedEnd)
open Edge (Slow Kind kind)
open Zone (Critical deep pt)
open Zone.Calc (base side near pt_eq abs_side near_cases near_pos tendsto_near eventually_times not_int)

namespace Near

variable {k : Kind} {f g u v : ℝ → ℝ} {R c : ℝ} {P : ℝ → Prop}

theorem exists_zone (h : ∀ᶠ t in tipFilter k, P t) : ∃ R, 0 < R ∧ ∀ t ∈ zone R k, P t := by
  cases k with
  | pole =>
    obtain ⟨b, hb, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    exact ⟨b, hb, fun t ht => h1 ht⟩
  | tail =>
    obtain ⟨b, hb⟩ := eventually_atTop.1 h
    exact ⟨max b 1, by positivity, fun t ht => hb t ((le_max_left _ _).trans (le_of_lt ht))⟩

theorem zone_mem (hR : 0 < R) : ∀ᶠ t in tipFilter k, t ∈ zone R k := by
  cases k
  exacts [Ioo_mem_nhdsGT hR, Ioi_mem_atTop R]

theorem zone_pos (hR : 0 < R) {t : ℝ} (ht : t ∈ zone R k) : 0 < t := by
  cases k
  exacts [ht.1, hR.trans ht]

theorem isOpen_zone : IsOpen (zone R k) := by
  cases k
  exacts [isOpen_Ioo, isOpen_Ioi]

theorem mono_of (h : ∀ x ∈ zone R k, HasDerivAt u (v x) x) (hv : ∀ x ∈ zone R k, 0 ≤ v x) :
    MonotoneOn u (zone R k) := by
  refine monotoneOn_of_deriv_nonneg (ordConnected_zone R k).convex
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [(h x (interior_subset hx)).deriv]; exact hv x (interior_subset hx)

theorem anti_of (h : ∀ x ∈ zone R k, HasDerivAt u (v x) x) (hv : ∀ x ∈ zone R k, v x ≤ 0) :
    AntitoneOn u (zone R k) := by
  have := mono_of (u := fun x => -u x) (v := fun x => -v x) (fun x hx => (h x hx).neg)
    fun x hx => neg_nonneg.2 (hv x hx)
  exact fun x hx y hy hxy => neg_le_neg_iff.1 (this hx hy hxy)

/-- `ψ` is not bounded from below by a positive number near the end. -/
theorem not_low (hg : Integrable g) (hc : 0 < c) : ¬ ∀ᶠ t in tipFilter k, c ≤ psi g t := by
  intro h
  have hl : tipFilter k = atTop ∨ tipFilter k = 𝓝[>] 0 := by cases k; exacts [.inr rfl, .inl rfl]
  refine not_int hl hc ?_ (hg.integrableAtFilter _)
  filter_upwards [h, zone_mem (k := k) one_pos] with t h1 h2
  exact ⟨zone_pos one_pos h2, h1⟩

/-- The facts about `g` near the end, before the signs of `ψ'` and `ψ''` are known. -/
structure Pre (k : Kind) (g : ℝ → ℝ) (R : ℝ) : Prop where
  R_pos : 0 < R
  int : Integrable g
  pos : ∀ x ∈ zone R k, 0 < g x
  anal : AnalyticOnNhd ℝ g (zone R k)
  falls : ∀ x ∈ zone R k, deriv g x < 0
  slow : Slow g (zone R k)

theorem Pre.mono {R' : ℝ} (h : Pre k g R) (hR : R' ∈ zone R k) : Pre k g R' := by
  have hs := Near.zone_sub hR
  exact ⟨zone_pos h.R_pos hR, h.int, fun x hx => h.pos x (hs hx), h.anal.mono hs,
    fun x hx => h.falls x (hs hx), ⟨fun x hx => h.slow.nonneg x (hs hx), ordConnected_zone _ _,
      fun x hx => h.slow.pos x (hs hx), fun x hx y hy => h.slow.fall x (hs hx) y (hs hy),
      fun x hx y hy => h.slow.rise x (hs hx) y (hs hy)⟩⟩

variable {x a : ℝ}

theorem Pre.psi_pos (h : Pre k g R) (hx : x ∈ zone R k) : 0 < psi g x :=
  mul_pos (zone_pos h.R_pos hx) (h.pos x hx)

theorem Pre.d0 (h : Pre k g R) (hx : x ∈ zone R k) : HasDerivAt g (deriv g x) x :=
  (h.anal x hx).differentiableAt.hasDerivAt

theorem Pre.d1 (h : Pre k g R) (hx : x ∈ zone R k) : HasDerivAt (psi g) (deriv (psi g) x) x :=
  (analyticAt_id.mul (h.anal x hx)).differentiableAt.hasDerivAt

theorem Pre.d2 (h : Pre k g R) (hx : x ∈ zone R k) :
    HasDerivAt (deriv (psi g)) (deriv (deriv (psi g)) x) x :=
  (analyticAt_id.mul (h.anal x hx)).deriv.differentiableAt.hasDerivAt

theorem Pre.d0' (h : Pre k g R) (hx : x ∈ zone R k) :
    HasDerivAt (deriv g) (deriv (deriv g) x) x := (h.anal x hx).deriv.differentiableAt.hasDerivAt

theorem Pre.e1 (h : Pre k g R) (hx : x ∈ zone R k) : deriv (psi g) x = g x + x * deriv g x := by
  have := ((hasDerivAt_id x).mul (h.d0 hx)).deriv
  simpa [psi] using! this

theorem Pre.e2 (h : Pre k g R) (hx : x ∈ zone R k) :
    deriv (deriv (psi g)) x = 2 * deriv g x + x * deriv (deriv g) x := by
  have k1 : deriv (psi g) =ᶠ[𝓝 x] fun x => g x + x * deriv g x := by
    filter_upwards [isOpen_zone.mem_nhds hx] with y hy using h.e1 hy
  rw [k1.deriv_eq, ((h.d0 hx).fun_add ((hasDerivAt_id' x).fun_mul (h.d0' hx))).deriv]
  ring

/-- `ψ → 0`, if `ψ` falls towards the end. -/
theorem Pre.small (h : Pre k g R)
    (hm : ∀ᶠ a in tipFilter k, ∀ᶠ t in tipFilter k, psi g t ≤ psi g a) :
    Tendsto (psi g) (tipFilter k) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [zone_mem h.R_pos] with t ht using hc.trans (h.psi_pos ht)
  · obtain ⟨a, h1, h2⟩ := ((not_eventually.1 (not_low (k := k) h.int hc)).and_eventually hm).exists
    filter_upwards [h2] with t ht using ht.trans_lt (not_le.1 h1)

/-- **A tail.** -/
theorem Pre.tail (h : Pre .tail g R) (hs : (∀ x ∈ zone R .tail, 0 ≤ deriv (deriv (psi g)) x) ∨
    ∀ x ∈ zone R .tail, deriv (deriv (psi g)) x ≤ 0) :
    (∀ x ∈ zone R .tail, 0 ≤ deriv (deriv (psi g)) x ∧ deriv (psi g) x ≤ 0) ∧
      Tendsto (psi g) atTop (𝓝 0) := by
  -- `ψ` does not increase on a half-line
  have no {a : ℝ} (ha : a ∈ zone R .tail) (hd : ∀ x, a < x → 0 ≤ deriv (psi g) x) : False := by
    have ha' := h.mono ha
    have hm := mono_of (fun x hx => ha'.d1 hx) hd
    have h1 : a + 1 ∈ zone a .tail := lt_add_one a
    refine not_low (k := .tail) h.int (ha'.psi_pos h1) ?_
    filter_upwards [eventually_gt_atTop (a + 1)] with t ht
    exact hm h1 ((lt_add_one a).trans ht) ht.le
  have hR1 : R + 1 ∈ zone R .tail := lt_add_one R
  have h2 : ∀ x ∈ zone R .tail, 0 ≤ deriv (deriv (psi g)) x := by
    refine hs.resolve_right fun hs => ?_
    have hm := anti_of (fun x hx => h.d2 hx) hs
    refine no hR1 fun a ha => ?_
    by_contra! hneg
    have haz : a ∈ zone R .tail := lt_trans hR1 ha
    -- the tangent at `a` is negative far out
    have ha' := h.mono haz
    have hm2 := anti_of (k := .tail) (R := a) (u := fun x => psi g x - deriv (psi g) a * x)
      (v := fun x => deriv (psi g) x - deriv (psi g) a * 1)
      (fun x hx => (ha'.d1 hx).sub ((hasDerivAt_id' x).const_mul _)) fun x hx => by
        have := hm haz (lt_trans haz hx) (le_of_lt hx)
        linarith
    have h1 : a + 1 ∈ zone a .tail := lt_add_one a
    set d := psi g (a + 1) - deriv (psi g) a * (a + 1)
    set y := max (a + 1) (d / -deriv (psi g) a)
    have hy : y ∈ zone a .tail := lt_of_lt_of_le (lt_add_one a) (le_max_left _ _)
    have h3 := hm2 h1 hy (le_max_left _ _)
    have h4 : d ≤ y * -deriv (psi g) a := (div_le_iff₀ (by linarith)).1 (le_max_right _ _)
    have h5 := ha'.psi_pos hy
    simp only at h3
    linarith
  have h1 : ∀ x ∈ zone R .tail, deriv (psi g) x ≤ 0 := by
    intro a ha
    by_contra! hpos
    exact no ha fun x hx => hpos.le.trans (mono_of (fun x hx => h.d2 hx) h2 ha (lt_trans ha hx) hx.le)
  refine ⟨fun x hx => ⟨h2 x hx, h1 x hx⟩, h.small (k := .tail) ?_⟩
  filter_upwards [zone_mem (k := .tail) h.R_pos] with a ha
  filter_upwards [eventually_ge_atTop a] with t ht
  exact anti_of (fun x hx => h.d1 hx) h1 ha (lt_of_lt_of_le ha ht) ht

/-- **A pole.** -/
theorem Pre.pole (h : Pre .pole g R) (hs : (∀ x ∈ zone R .pole, 0 ≤ deriv (deriv (psi g)) x) ∨
    ∀ x ∈ zone R .pole, deriv (deriv (psi g)) x ≤ 0) :
    ∃ R' ∈ zone R .pole, (∀ x ∈ zone R' .pole, deriv (deriv (psi g)) x ≤ 0 ∧ 0 ≤ deriv (psi g) x) ∧
      Tendsto (psi g) (𝓝[>] 0) (𝓝 0) := by
  have hR := h.R_pos
  have h2 : ∀ x ∈ zone R .pole, deriv (deriv (psi g)) x ≤ 0 := by
    refine hs.resolve_left fun hs => ?_
    -- `t² g' = t ψ' - ψ` increases
    have hm := mono_of (u := fun x => x * deriv (psi g) x - psi g x)
      (v := fun x => 1 * deriv (psi g) x + x * deriv (deriv (psi g)) x - deriv (psi g) x)
      (fun x hx => ((hasDerivAt_id' x).mul (h.d2 hx)).sub (h.d1 hx)) fun x hx => by
        have := mul_nonneg (zone_pos hR hx).le (hs x hx)
        linarith
    have e {x : ℝ} (hx : x ∈ zone R .pole) : x * deriv (psi g) x - psi g x = x ^ 2 * deriv g x := by
      rw [h.e1 hx, psi]; ring
    set a := R / 2 with ha
    have haz : a ∈ zone R .pole := ⟨by positivity, by linarith⟩
    have ha' := h.mono haz
    have a0 : 0 < a := haz.1
    set c := -(a ^ 2 * deriv g a) with hcd
    have hc : 0 < c := by
      have := mul_neg_of_pos_of_neg (pow_pos a0 2) (h.falls a haz)
      linarith
    have key : ∀ x ∈ Ioc 0 a, g a - c * a⁻¹ ≤ g x - c * x⁻¹ := by
      intro x hx
      have hd : ∀ y ∈ Icc x a, HasDerivAt (fun x => g x - c * x⁻¹) (deriv g y - c * -(y ^ 2)⁻¹) y :=
        fun y hy => by
          have hy0 : 0 < y := hx.1.trans_le hy.1
          exact (h.d0 (⟨hy0, hy.2.trans_lt haz.2⟩ : y ∈ zone R .pole)).sub
            ((hasDerivAt_inv hy0.ne').const_mul c)
      refine antitoneOn_of_deriv_nonpos (convex_Icc x a)
        (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => ?_) (left_mem_Icc.2 hx.2) (right_mem_Icc.2 hx.2) hx.2
      have hy := interior_subset hy
      have hy0 : 0 < y := hx.1.trans_le hy.1
      have hyz : y ∈ zone R .pole := ⟨hy0, hy.2.trans_lt haz.2⟩
      rw [(hd y hy).deriv]
      have k1 := hm hyz haz hy.2
      simp only at k1
      rw [e hyz, e haz] at k1
      have k2 : c * (y ^ 2)⁻¹ * y ^ 2 = c := by field_simp
      by_contra! k3
      have k4 := mul_pos k3 (pow_pos hy0 2)
      nlinarith
    refine not_low (k := .pole) h.int (half_pos hc) ?_
    set M := |g a - c * a⁻¹| with hM
    have hM0 : 0 ≤ M := abs_nonneg _
    have hr : 0 < min a (c / (2 * (M + 1))) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hr] with x hx
    have x1 := hx.2.trans_le (min_le_left _ _)
    have x2 := hx.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at x2
    have k1 := key x ⟨hx.1, x1.le⟩
    have k2 := neg_abs_le (g a - c * a⁻¹)
    have k3 := mul_le_mul_of_nonneg_left (k2.trans k1) hx.1.le
    have k4 : x * (g x - c * x⁻¹) = psi g x - c := by
      have := hx.1.ne'
      rw [psi]; field_simp
    rw [k4] at k3
    nlinarith [hx.1]
  have hm := anti_of (fun x hx => h.d2 hx) h2
  obtain ⟨R', hR', h0⟩ : ∃ R' ∈ zone R .pole, 0 ≤ deriv (psi g) R' := by
    by_contra! hneg
    have hm := anti_of (fun x hx => h.d1 hx) fun x hx => (hneg x hx).le
    have haz : R / 2 ∈ zone R .pole := ⟨by positivity, by linarith⟩
    refine not_low (k := .pole) h.int (h.psi_pos haz) ?_
    filter_upwards [Ioo_mem_nhdsGT haz.1] with x hx
    exact hm ⟨hx.1, hx.2.trans haz.2⟩ haz hx.2.le
  have h' := h.mono hR'
  have h1 : ∀ x ∈ zone R' .pole, 0 ≤ deriv (psi g) x := fun x hx =>
    h0.trans (hm (Near.zone_sub hR' hx) hR' hx.2.le)
  refine ⟨R', hR', fun x hx => ⟨h2 x (Near.zone_sub hR' hx), h1 x hx⟩, h.small (k := .pole) ?_⟩
  filter_upwards [zone_mem (k := .pole) h'.R_pos] with a ha
  filter_upwards [Ioo_mem_nhdsGT ha.1] with t ht
  exact mono_of (fun x hx => h'.d1 hx) h1 ⟨ht.1, ht.2.trans ha.2⟩ ha ht.2.le

/-- **Lemma 1** in the coordinate `t`. -/
theorem of_pre (h : Pre k g R) (hord : Tendsto (fun x => x * |deriv g x| / g x) (tipFilter k) (𝓝 1))
    (hs : (∀ᶠ x in tipFilter k, 0 ≤ deriv (deriv (psi g)) x) ∨
      ∀ᶠ x in tipFilter k, deriv (deriv (psi g)) x ≤ 0)
    (hl : Tendsto (fun x => x ^ 2 * deriv (deriv (psi g)) x / psi g x) (tipFilter k) (𝓝 0)) :
    ∃ R, Near k g R := by
  have hz := zone_mem (k := k) h.R_pos
  have hflat : Tendsto (fun x => x * deriv (psi g) x / psi g x) (tipFilter k) (𝓝 0) := by
    have k1 := hord.const_sub 1
    rw [sub_self] at k1
    refine k1.congr' ?_
    filter_upwards [hz] with x hx
    have x0 := zone_pos h.R_pos hx
    have g0 := h.pos x hx
    rw [h.e1 hx, abs_of_neg (h.falls x hx), psi]
    field_simp
    ring
  -- `f'' ≥ 0`
  have hconv : ∀ᶠ x in tipFilter k, 0 ≤ deriv (deriv g) x := by
    have k1 := ((hl.sub (hflat.const_mul 2)).add_const 2).eventually_const_lt
      (show (0 : ℝ) < 0 - 2 * 0 + 2 by norm_num)
    filter_upwards [k1, hz] with x k1 hx
    have x0 := zone_pos h.R_pos hx
    have p0 := h.psi_pos hx
    have k2 : (x ^ 2 * deriv (deriv (psi g)) x / psi g x - 2 * (x * deriv (psi g) x / psi g x) + 2) *
        psi g x = x ^ 3 * deriv (deriv g) x := by
      have : psi g x ≠ 0 := p0.ne'
      field_simp
      rw [h.e1 hx, h.e2 hx, psi]; ring
    have k3 := mul_pos k1 p0
    rw [k2] at k3
    exact (pos_of_mul_pos_right k3 (by positivity)).le
  have hsmall : ∀ᶠ x in tipFilter k, x ^ 2 * deriv (deriv (psi g)) x ≤ psi g x / 20000 := by
    filter_upwards [hl.eventually_lt_const (show (0 : ℝ) < 1 / 20000 by norm_num), hz] with x k1 hx
    rw [div_lt_iff₀ (h.psi_pos hx)] at k1
    linarith
  -- a zone on which the signs are fixed
  obtain ⟨R₁, r1, h1⟩ : ∃ R₁, R₁ ∈ zone R k ∧ ((∀ x ∈ zone R₁ k, 0 ≤ deriv (deriv (psi g)) x) ∨
      ∀ x ∈ zone R₁ k, deriv (deriv (psi g)) x ≤ 0) := by
    have pick {P : ℝ → Prop} (hP : ∀ᶠ x in tipFilter k, P x) :
        ∃ R₁, R₁ ∈ zone R k ∧ ∀ x ∈ zone R₁ k, P x := by
      obtain ⟨R₂, r2, h2⟩ := exists_zone hP
      have : (tipFilter k).NeBot := by cases k; exacts [nhdsGT_neBot 0, atTop_neBot]
      obtain ⟨R₁, h3, h4⟩ := (hz.and (zone_mem r2)).exists
      exact ⟨R₁, h3, fun x hx => h2 x (Near.zone_sub h4 hx)⟩
    rcases hs with hs | hs
    · obtain ⟨R₁, h1, h2⟩ := pick hs; exact ⟨R₁, h1, .inl h2⟩
    · obtain ⟨R₁, h1, h2⟩ := pick hs; exact ⟨R₁, h1, .inr h2⟩
  have hp1 := h.mono r1
  -- the last zone
  have last {R₂ : ℝ} (h2 : Pre k g R₂) (hb : ∀ᶠ x in tipFilter k, Bend g x k)
      (h0 : Tendsto (psi g) (tipFilter k) (𝓝 0)) : ∃ R, Near k g R := by
    obtain ⟨R₃, r3, h3⟩ := exists_zone ((hb.and hconv).and (zone_mem h2.R_pos))
    have : (tipFilter k).NeBot := by cases k; exacts [nhdsGT_neBot 0, atTop_neBot]
    obtain ⟨R₄, h4, h5⟩ := ((zone_mem (k := k) h2.R_pos).and (zone_mem r3)).exists
    have hp := h2.mono h4
    have hsub := Near.zone_sub h5
    refine ⟨R₄, hp.R_pos, hp.anal, hp.slow, hp.falls, ?_, fun x hx => (h3 x (hsub hx)).1.1, hflat, h0⟩
    exact ((mono_of (fun x hx => hp.d0' hx) fun x hx => (h3 x (hsub hx)).1.2).mono
      interior_subset).convexOn_of_deriv (ordConnected_zone R₄ k).convex
      (fun x hx => (hp.d0 hx).continuousAt.continuousWithinAt)
      fun x hx => (hp.d0 (interior_subset hx)).differentiableAt.differentiableWithinAt
  cases k with
  | tail =>
    obtain ⟨h2, h0⟩ := hp1.tail h1
    refine last hp1 ?_ h0
    filter_upwards [zone_mem (k := .tail) hp1.R_pos, hsmall] with x hx h3
    exact ⟨(h2 x hx).2, (h2 x hx).1, h3⟩
  | pole =>
    obtain ⟨R₂, r2, h2, h0⟩ := hp1.pole h1
    refine last (hp1.mono r2) ?_ h0
    filter_upwards [zone_mem (k := .pole) (hp1.mono r2).R_pos] with x hx
    exact ⟨(h2 x hx).2, (h2 x hx).1⟩

end Near

open Near

theorem near_eq (e : End) : near e = tipFilter (kind e) := by cases e <;> rfl

/-- **Lemma 1.** The end of a critical arm with an analytic density. -/
theorem nearEnd : NearEnd := by
  intro f D hf hD e he hc ha hs hl
  set g : ℝ → ℝ := fun t => f (pt t e) with hgd
  have hgv : g = Exhaust.view f (base e) (side e) := funext fun t => by
    simp only [g, Exhaust.view, pt_eq]
  have hσ := Exhaust.sq_of_abs (abs_side e)
  have hg : Density g := (Edge.armMove f D e 0 0 hf.density hD).1
  have hT := tendsto_near e
  have h0 := near_pos e
  rw [near_eq] at hT h0
  -- the order
  have hL := EReal.tendsto_coe.2 hc.1
  rw [Zone.Calc.dist_eq] at hL
  have hord := EReal.tendsto_coe.1 (Exhaust.order_view hT h0 (abs_side e) hL)
  rw [← hgv] at hord
  -- the second derivative
  have hψ : ∀ᶠ t in tipFilter (kind e),
      deriv (deriv fun y => Zone.dist e y * f y) (base e + side e * t) = deriv (deriv (psi g)) t := by
    filter_upwards [h0] with t ht
    set F : ℝ → ℝ := fun y => Zone.dist e y * f y
    have k1 : Exhaust.view F (base e) (side e) =ᶠ[𝓝 t] psi g := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp only [Exhaust.view, F, Zone.Calc.dist_eq, add_sub_cancel_left, abs_mul, abs_side, one_mul,
        abs_of_pos hs, psi, g, pt_eq]
    have k2 : deriv (Exhaust.view F (base e) (side e)) =
        fun s => side e * Exhaust.view (deriv F) (base e) (side e) s :=
      funext fun s => Exhaust.deriv_view F _ _ s
    rw [← k1.deriv.deriv_eq, k2, deriv_const_mul_field, Exhaust.deriv_view, ← mul_assoc, hσ, one_mul]
  have hs' : (∀ᶠ x in tipFilter (kind e), 0 ≤ deriv (deriv (psi g)) x) ∨
      ∀ᶠ x in tipFilter (kind e), deriv (deriv (psi g)) x ≤ 0 := by
    refine hs.imp (fun h => ?_) fun h => ?_ <;>
    · filter_upwards [hT.eventually h, hψ] with t h1 h2
      rwa [h2] at h1
  have hl' : Tendsto (fun x => x ^ 2 * deriv (deriv (psi g)) x / psi g x) (tipFilter (kind e)) (𝓝 0) := by
    refine (hl.comp hT).congr' ?_
    filter_upwards [h0, hψ] with t ht h2
    simp only [Function.comp]
    rw [h2]
    simp only [Zone.Calc.dist_eq, add_sub_cancel_left, abs_mul, abs_side, one_mul,
      abs_of_pos ht, psi, g, pt_eq]
  -- the zone
  have hanal : ∀ᶠ t in tipFilter (kind e), AnalyticAt ℝ g t := by
    filter_upwards [hT.eventually ha] with t ht
    rw [hgv]
    exact AnalyticAt.comp (g := f) (f := fun t => base e + side e * t) ht (by fun_prop)
  obtain ⟨J, hS, -⟩ : ∃ J, Slow g ((kind e).arm J) ∧ _ := by
    have : (deep e).NeBot := by cases e; exacts [atTop_neBot, atTop_neBot, atBot_neBot, atBot_neBot]
    exact (Edge.slowEnd f e hf.density he hc 1 one_pos).exists
  have p : (0 : ℝ) < 2 ^ J := by positivity
  have harm : ∀ᶠ t in tipFilter (kind e), t ∈ (kind e).arm J := by
    filter_upwards [zone_mem (k := kind e) p] with t ht
    cases e
    exacts [le_of_lt ht, le_of_lt ht, ⟨ht.1.le, ht.2.le⟩, ⟨ht.1.le, ht.2.le⟩]
  obtain ⟨R, hR, h1⟩ := exists_zone ((hanal.and harm).and
    (h0.and (hord.eventually_const_lt (show (0 : ℝ) < 1 by norm_num))))
  have hsub : zone R (kind e) ⊆ (kind e).arm J := fun x hx => (h1 x hx).1.2
  have hanti : AntitoneOn g (zone R (kind e)) := fun x hx y hy hxy =>
    hS.anti (hsub hx) (hsub hy) (h1 x hx).2.1 hxy
  refine of_pre (R := R) ⟨hR, hg.integrable, fun x hx => hS.pos x (hsub hx) (h1 x hx).2.1,
    fun x hx => (h1 x hx).1.1, fun x hx => ?_, ⟨fun x hx => (h1 x hx).2.1.le, ordConnected_zone _ _,
      fun x hx => hS.pos x (hsub hx), fun x hx y hy => hS.fall x (hsub hx) y (hsub hy),
      fun x hx y hy => hS.rise x (hsub hx) y (hsub hy)⟩⟩ hord hs' hl'
  have k1 : deriv g x ≤ 0 := by
    rw [← derivWithin_of_isOpen isOpen_zone hx]; exact hanti.derivWithin_nonpos
  refine lt_of_le_of_ne k1 fun k2 => ?_
  have := (h1 x hx).2.2
  simp [k2] at this

end TameBins.Last
