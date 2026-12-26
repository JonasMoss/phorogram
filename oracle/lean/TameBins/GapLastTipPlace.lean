module

public import TameBins.GapLastInterface
public import TameBins.EdgePole
public import TameBins.EdgeSparseCell
import Mathlib.Tactic

/-!
# Sparse places near a critical end

Near the end `ψ(x) = x f(x)` is a small part of the mass between the end and `x` (`pole_small`,
`tail_small`): the derivative of `ε · mass - ψ` has a sign, and both terms tend to 0 at the end.
So for each fixed expected number of observations beyond a place, `λ = n ψ` is at most 1 there if
`n` is large (`pole_place`, `tail_place`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Last.Tip
open Edge (mass lam Slow mass_mono)

variable {f : ℝ → ℝ} {R b x : ℝ} {n : ℕ} {k : Edge.Kind}

/-- The mass from 0 on. -/
def prim (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t

theorem prim_cont (hf : Density f) : Continuous (prim f) :=
  intervalIntegral.continuous_primitive (fun _ _ => hf.integrable.intervalIntegrable) 0

theorem prim_deriv (hf : Density f) (hN : Near k f R) (hx : x ∈ zone R k) :
    HasDerivAt (prim f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right hf.integrable.intervalIntegrable
    (hf.meas.stronglyMeasurable.stronglyMeasurableAtFilter) (hN.anal x hx).continuousAt

theorem psi_deriv (hN : Near k f R) (hx : x ∈ zone R k) :
    HasDerivAt (psi f) (deriv (psi f) x) x := by
  have : AnalyticAt ℝ (psi f) x := analyticAt_id.mul (hN.anal x hx)
  exact this.differentiableAt.hasDerivAt

/-- `ψ' x` is small compared with `ψ`. -/
theorem flat_le (hN : Near k f R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in tipFilter k, x ∈ zone R k → |deriv (psi f) x| ≤ ε * f x := by
  filter_upwards [(hN.flat.abs.eventually_le_const (by simpa using hε))] with x hx hxz
  have h0 := hN.pos_of_mem hxz
  have h1 := hN.slow.pos x hxz h0
  have e : x * deriv (psi f) x / psi f x = deriv (psi f) x / f x := by
    unfold psi; field_simp
  rwa [e, abs_div, abs_of_pos h1, div_le_iff₀ h1] at hx

theorem pole_small (hf : Density f) (hN : Near .pole f R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), psi f x ≤ ε * prim f x := by
  obtain ⟨r, hr, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((flat_le hN hε).and (Ioo_mem_nhdsGT hN.R_pos))
  have hd {x : ℝ} (hx : x ∈ Ioo 0 r) :
      HasDerivAt (fun x => ε * prim f x - psi f x) (ε * f x - deriv (psi f) x) x :=
    ((prim_deriv hf hN (h hx).2).const_mul ε).sub (psi_deriv hN (h hx).2)
  have mono : MonotoneOn (fun x => ε * prim f x - psi f x) (Ioo 0 r) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo 0 r)
      (fun x hx => (hd hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => by
        have hx := interior_subset hx
        rw [(hd hx).deriv]
        linarith [(abs_le.1 ((h hx).1 (h hx).2)).2]
  have lim : Tendsto (fun x => ε * prim f x - psi f x) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (prim f) (𝓝[>] 0) (𝓝 0) := by
      have := (prim_cont hf).tendsto 0
      rw [show prim f 0 = 0 by simp [prim]] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using (h1.const_mul ε).sub hN.small
  filter_upwards [Ioo_mem_nhdsGT hr] with x hx
  have := le_of_tendsto lim (b := ε * prim f x - psi f x) (by
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact mono ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2.le)
  linarith

/-- The mass of the positive half line. -/
def whole (f : ℝ → ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), f t

theorem prim_lim (hf : Density f) : Tendsto (prim f) atTop (𝓝 (whole f)) :=
  intervalIntegral_tendsto_integral_Ioi 0 hf.integrable.integrableOn tendsto_id

theorem tail_small (hf : Density f) (hN : Near .tail f R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, psi f x ≤ ε * (whole f - prim f x) := by
  obtain ⟨r, h⟩ := eventually_atTop.1 ((flat_le hN hε).and (eventually_gt_atTop R))
  have hd {x : ℝ} (hx : x ∈ Ici r) : HasDerivAt (fun x => ε * (whole f - prim f x) - psi f x)
      (ε * (-f x) - deriv (psi f) x) x := by
    have h2 : x ∈ zone R .tail := (h x hx).2
    exact (((prim_deriv hf hN h2).const_sub (whole f)).const_mul ε).sub (psi_deriv hN h2)
  have anti : AntitoneOn (fun x => ε * (whole f - prim f x) - psi f x) (Ici r) :=
    antitoneOn_of_deriv_nonpos (convex_Ici r)
      (fun x hx => (hd hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => by
        have hx := interior_subset hx
        rw [(hd hx).deriv]
        linarith [(abs_le.1 ((h x hx).1 (h x hx).2)).1]
  have lim : Tendsto (fun x => ε * (whole f - prim f x) - psi f x) atTop (𝓝 0) := by
    simpa using (((prim_lim hf).const_sub (whole f)).const_mul ε).sub hN.small
  filter_upwards [eventually_ge_atTop r] with x hx
  have := le_of_tendsto lim (b := ε * (whole f - prim f x) - psi f x) (by
    filter_upwards [eventually_ge_atTop x] with y hy
    exact anti hx (hx.trans hy) hy)
  linarith

/-! ### The places -/

theorem lam_eq (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : lam f n x = n * psi f x := by
  unfold lam psi; ring

theorem prim_strict (hf : Density f) (hN : Near k f R) {x y : ℝ} (hx : x ∈ zone R k)
    (hy : y ∈ zone R k) (h : x < y) : prim f x < prim f y := by
  have hs := (ordConnected_zone R k).out hx hy
  exact strictMonoOn_of_deriv_pos (convex_Icc x y) (prim_cont hf).continuousOn (fun z hz => by
    have hz := hs (interior_subset hz)
    rw [(prim_deriv hf hN hz).deriv]
    exact hN.slow.pos z hz (hN.pos_of_mem hz)) (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h

/-- **Places near a pole.** -/
theorem pole_place (hf : Density f) (hN : Near .pole f R) (hb : b ∈ zone R .pole) {V W : ℝ}
    (hV : 0 < V) (hW : 0 < W) : ∀ᶠ n : ℕ in atTop, ∃ c d, 0 < c ∧ c ≤ d ∧ d ≤ b ∧
      V < mass f n (c / 2) ∧ mass f n d - mass f n c = W ∧ (∀ x ∈ Icc c d, lam f n x ≤ 1) ∧
        mass f n d ≤ 2 * V + W := by
  have hb0 : 0 < b := hb.1
  have hε : 0 < 1 / (2 * V + W) := by positivity
  obtain ⟨r, hr, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((pole_small hf hN hε).and (Ioo_mem_nhdsGT hb0))
  have hr0 : (0 : ℝ) < r := hr
  have hx₀ : r / 2 ∈ Ioo 0 r := ⟨by positivity, by linarith⟩
  have hxb := (h hx₀).2
  have h0 : prim f 0 = 0 := by simp [prim]
  have hp : 0 < prim f (r / 2) := by
    have h1 : 0 < psi f (r / 2) := mul_pos hx₀.1
      (hN.slow.pos _ ⟨hx₀.1, hxb.2.trans hb.2⟩ hx₀.1)
    exact pos_of_mul_pos_right (h1.trans_le (h hx₀).1) hε.le
  have hlim := tendsto_natCast_atTop_atTop.atTop_mul_const hp
  filter_upwards [hlim.eventually_ge_atTop (2 * V + W)] with n hn
  have hm (x : ℝ) : mass f n x = n * prim f x := rfl
  have hmono := mass_mono hf n
  have hc := Edge.Sparse.cont hf n
  obtain ⟨d, ⟨hd0, hd⟩, ed⟩ : ∃ d ∈ Icc 0 (r / 2), mass f n d = 2 * V + W :=
    intermediate_value_Icc hx₀.1.le hc.continuousOn
      ⟨by rw [hm, h0, mul_zero]; positivity, hn⟩
  obtain ⟨c, ⟨hc0, hcd⟩, ec⟩ : ∃ c ∈ Icc 0 d, mass f n c = 2 * V :=
    intermediate_value_Icc hd0 hc.continuousOn
      ⟨by rw [hm, h0, mul_zero]; positivity, by linarith⟩
  have hcpos : 0 < c := by
    refine lt_of_le_of_ne hc0 fun k => ?_
    rw [← k, hm, h0, mul_zero] at ec; linarith
  have hS : Slow f (Icc 0 b) := by
    have hz {x : ℝ} (hx : x ∈ Icc 0 b) (h0 : 0 < x) : x ∈ zone R .pole := ⟨h0, hx.2.trans_lt hb.2⟩
    exact ⟨fun x hx => hx.1, ordConnected_Icc, fun x hx h0 => hN.slow.pos x (hz hx h0) h0,
      fun x hx y hy h0 h1 => hN.slow.fall x (hz hx h0) y (hz hy (h0.trans_le h1)) h0 h1,
      fun x hx y hy h0 h1 => hN.slow.rise x (hz hx h0) y (hz hy (h0.trans_le h1)) h0 h1⟩
  refine ⟨c, d, hcpos, hcd, hd.trans hxb.2.le, ?_, by rw [ed, ec]; ring, fun x hx => ?_, ed.le⟩
  · have h1 := Edge.Pole.mean_right hf hS (show 0 < c / 2 by positivity) (by linarith : c / 2 ≤ c)
      (hcd.trans (hd.trans hxb.2.le)) n
    have e : mass f n (c / 2) / (c / 2) / 8 * (c - c / 2) = mass f n (c / 2) / 8 := by
      field_simp; ring
    rw [e, ec] at h1
    linarith
  · have h1 := (h ⟨hcpos.trans_le hx.1, by linarith [hx.2]⟩).1
    have h2 := hmono hx.2
    rw [ed, hm] at h2
    calc lam f n x = n * psi f x := lam_eq f n x
      _ ≤ n * (1 / (2 * V + W) * prim f x) := by gcongr
      _ = 1 / (2 * V + W) * (n * prim f x) := by ring
      _ ≤ 1 / (2 * V + W) * (2 * V + W) := by gcongr
      _ = 1 := by field_simp

/-- **Places in a tail.** -/
theorem tail_place (hf : Density f) (hN : Near .tail f R) (hb : b ∈ zone R .tail) {W : ℝ}
    (hW : 0 < W) : ∀ᶠ n : ℕ in atTop, ∃ c d, b ≤ c ∧ c ≤ d ∧
      mass f n d - mass f n c = W ∧ (∀ x ∈ Icc c d, lam f n x ≤ 1) ∧
        n * (whole f - prim f c) ≤ W + 1 := by
  have hε : 0 < 1 / (W + 1) := by positivity
  obtain ⟨r, h⟩ := eventually_atTop.1 (tail_small hf hN hε)
  set x₀ := max r b
  have hz {x : ℝ} (hx : x₀ ≤ x) : x ∈ zone R .tail :=
    lt_of_lt_of_le hb ((le_max_right r b).trans hx)
  have hlt {x : ℝ} (hx : x₀ ≤ x) : prim f x < whole f := by
    have h1 := prim_strict hf hN (hz hx) (hz (hx.trans (lt_add_one x).le)) (lt_add_one x)
    refine h1.trans_le (ge_of_tendsto (prim_lim hf) ?_)
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    rcases hy.eq_or_lt with rfl | hy
    · exact le_rfl
    · exact (prim_strict hf hN (hz (hx.trans (lt_add_one x).le))
        (hz (hx.trans ((lt_add_one x).le.trans hy.le))) hy).le
  have hlim := tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 (hlt le_rfl))
  filter_upwards [hlim.eventually_ge_atTop (W + 1), eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hm (x : ℝ) : mass f n x = n * prim f x := rfl
  -- a place with a given mass beyond it
  have ex {x t : ℝ} (hx : x₀ ≤ x) (ht : 0 < t) (h : t ≤ n * (whole f - prim f x)) :
      ∃ y, x ≤ y ∧ n * (whole f - prim f y) = t := by
    have h1 : whole f - t / n < whole f := by have : 0 < t / n := by positivity
                                              linarith
    obtain ⟨z, hz1, hz2⟩ := (((prim_lim hf).eventually_const_lt h1).and
      (eventually_ge_atTop x)).exists
    have h2 : prim f x ≤ whole f - t / n := by
      have : t / n ≤ whole f - prim f x := by rw [div_le_iff₀ hn']; linarith
      linarith
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc hz2 (prim_cont hf).continuousOn ⟨h2, hz1.le⟩
    exact ⟨y, hy.1, by rw [e]; field_simp; ring⟩
  obtain ⟨c, hc, ec⟩ := ex le_rfl (by positivity : 0 < W + 1) hn
  obtain ⟨d, hd, ed⟩ := ex hc one_pos (by linarith)
  refine ⟨c, d, (le_max_right r b).trans hc, hd, ?_, fun x hx => ?_, ec.le⟩
  · rw [hm, hm]; linarith
  · have h1 := h x ((le_max_left r b).trans (hc.trans hx.1))
    have h2 := mass_mono hf n hx.1
    rw [hm, hm] at h2
    calc lam f n x = n * psi f x := lam_eq f n x
      _ ≤ n * (1 / (W + 1) * (whole f - prim f x)) := by gcongr
      _ = 1 / (W + 1) * (n * (whole f - prim f x)) := by ring
      _ ≤ 1 / (W + 1) * (W + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        linarith
      _ = 1 := by field_simp

end TameBins.Last.Tip
