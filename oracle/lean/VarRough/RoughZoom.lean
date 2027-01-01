module

public import VarRough.RoughNear
public import VarRough.CutPoint
public import CountClt.LimitZoomDens
public import CountClt.Envelope
import Mathlib.Tactic

/-! # A rough density near a point, in the units of a smooth one

Let f be in H¹[0,1] with f(x) > 0 and the derivative a ≠ 0 at x. Near x the tangent of f is a piece
of a density φ of the class `Smooth`, and f is the same piece of a target F (`exists_model`). In
windows of length λ/n^(1/3) near x the target F is close to φ (`Model.rough`), if x is a Lebesgue
point of the derivative (`LebesguePt`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open OracleCount.CLT

variable {f φ γ F G : ℝ → ℝ} {a x c d s t lam : ℝ} {u v : ℕ → ℝ}

/-- The derivative of f is close to a in the mean near x. -/
def LebesguePt (f : ℝ → ℝ) (a x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ h, 0 < h → h ≤ r →
    (∫ z in (x-h)..(x+h), |deriv f z - a|) ≤ ε*h

/-- Windows near x with λ/n^(1/3) as length in the limit. -/
structure NearSeq (x lam : ℝ) (u v : ℕ → ℝ) : Prop where
  len : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*(v n - u n)) atTop (𝓝 lam)
  near : ∃ R : ℝ, ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)*|u n - x| ≤ R

/-- The tangent of f at x is a piece of φ on [c,d], and f is the same piece of F. -/
structure Model (f : ℝ → ℝ) (a x c d s t : ℝ) (φ γ F G : ℝ → ℝ) : Prop where
  smooth : Smooth φ γ
  low : 0 ≤ c
  left : c < x
  right : x < d
  high : d ≤ 1
  pos : 0 < s
  low' : 0 ≤ t + s*c
  high' : t + s*d ≤ 1
  tangent : ∀ y ∈ Icc c d, f x + a*(y-x) = s*φ (t+s*y)
  slope : ∀ y ∈ Ioo c d, γ (t+s*y) = a/s^2
  cont : Continuous F
  int : ∀ p q, IntervalIntegrable G volume p q
  prim : ∀ p q, F q - F p = ∫ z in p..q, G z
  target : ∀ y ∈ Icc c d, f y = s*F (t+s*y)
  dist : ∀ p q, c ≤ p → p ≤ q → q ≤ d →
    (∫ z in (t+s*p)..(t+s*q), |G z - a/s^2|) = (∫ z in p..q, |deriv f z - a|)/s

theorem exists_model (h : H1Density f) (ha : a ≠ 0) (hfx : 0 < f x) (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ c d s t φ γ F G, Model f a x c d s t φ γ F G := by
  let F₀ (y : ℝ) : ℝ := f x + a*(y-x)
  have hF₀ : ContDiff ℝ 1 F₀ := by fun_prop
  have hder (y : ℝ) : deriv F₀ y = a := by
    have h1 : HasDerivAt F₀ (a*1) y :=
      (((hasDerivAt_id y).sub_const x).const_mul a).const_add (f x)
    rw [mul_one] at h1
    exact h1.deriv
  have ha' : 0 < |a| := abs_pos.mpr ha
  let r := f x/(2*|a|)
  have hr : 0 < r := by positivity
  obtain ⟨δ, s, hδ, hs, hz⟩ := exists_zoom hF₀ (a := x-r) (b := x+r) (by linarith) fun y hy => by
    refine ⟨?_, by rw [hder]; exact ha⟩
    have h1 : |a*(y-x)| ≤ f x/2 := by
      rw [abs_mul]
      calc |a| * |y-x| ≤ |a| * r := by
            gcongr; exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        _ = f x/2 := by simp only [r]; field_simp
    change 0 < f x + a*(y-x)
    linarith [(abs_le.mp h1).1]
  let e := min (min r (δ/2)) (min x (1-x))
  have he : 0 < e := lt_min (by positivity) (lt_min hx.1 (sub_pos.mpr hx.2))
  have e1 : e ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : e ≤ δ/2 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : e ≤ x := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : e ≤ 1-x := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨φ, γ, t, hφ, h1, h2, h3⟩ := hz (x-e) (x+e) (by linarith) (by linarith) (by linarith)
    (by linarith)
  set c := x-e
  set d := x+e
  have hcd : c < d := by simp only [c, d]; linarith
  have hs0 := hs.ne'
  -- the slope of φ
  have hγ : ∀ y ∈ Ioo c d, γ (t+s*y) = a/s^2 := by
    intro y hy
    have hmem : t+s*y ∈ Ioo (0:ℝ) 1 := by
      constructor
      · have : s*c < s*y := by gcongr; exact hy.1
        linarith
      · have : s*y < s*d := by gcongr; exact hy.2
        linarith
    have d1 : HasDerivAt (fun z => φ 0 + ∫ w in (0:ℝ)..z, γ w) (γ (t+s*y)) (t+s*y) :=
      (hφ.deriv_cont.integral_hasStrictDerivAt 0 _).hasDerivAt.const_add _
    have d2 : HasDerivAt φ (γ (t+s*y)) (t+s*y) := d1.congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with z hz
      exact hφ.prim z (Ioo_subset_Icc_self hz)
    have d3 : HasDerivAt (fun y => s*φ (t+s*y)) (s*(γ (t+s*y)*s)) y := by
      have : HasDerivAt (fun y => t+s*y) s y := by
        simpa using ((hasDerivAt_id y).const_mul s).const_add t
      exact (d2.comp y this).const_mul s
    have d4 : HasDerivAt F₀ (s*(γ (t+s*y)*s)) y := d3.congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact h3 z (Ioo_subset_Icc_self hz)
    have d5 := d4.deriv
    rw [hder] at d5
    rw [d5]; field_simp
  -- the target
  let g := (Ioc c d).indicator (deriv f)
  have hint : IntervalIntegrable (deriv f) volume c d :=
    h.ac.intervalIntegrable_deriv.mono_set (by
      rw [uIcc_of_le hcd.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by linarith) (by linarith))
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioc).mpr ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      hcd.le).mp hint)
  let G (z : ℝ) : ℝ := g ((z-t)/s)/s^2
  have hG : Integrable G := ((hg.comp_div hs0).comp_sub_right t).div_const _
  let F (z : ℝ) : ℝ := f c/s + ∫ w in (t+s*c)..z, G w
  have hGi p q : IntervalIntegrable G volume p q := hG.intervalIntegrable
  have hcomp (Ψ : ℝ → ℝ) (p q : ℝ) : ∫ z in (t+s*p)..(t+s*q), Ψ ((z-t)/s) =
      s*∫ z in p..q, Ψ z := by
    have e := intervalIntegral.smul_integral_comp_add_mul (fun z => Ψ ((z-t)/s)) s t (a := p) (b := q)
    rw [← e, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun z _ => ?_
    change Ψ ((t+s*z-t)/s) = Ψ z
    congr 1; field_simp; ring
  have hind {p q : ℝ} (hp : c ≤ p) (hpq : p ≤ q) (hq : q ≤ d) {Ψ : ℝ → ℝ} :
      ∫ z in p..q, Ψ (g z) = ∫ z in p..q, Ψ (deriv f z) := by
    rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    simp only [g]
    rw [indicator_of_mem (show z ∈ Ioc c d from ⟨hp.trans_lt hz.1, hz.2.trans hq⟩)]
  refine ⟨c, d, s, t, φ, γ, F, G, hφ, by linarith, by linarith, by linarith, by linarith, hs, h1, h2,
    h3, hγ, ?_, hGi, fun p q => ?_, fun y hy => ?_, fun p q hp hpq hq => ?_⟩
  · exact continuous_const.add (intervalIntegral.continuous_primitive (fun p q => hGi p q) _)
  · change (f c/s + _) - (f c/s + _) = _
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left (hGi _ _) (hGi _ _)]
  · have h4 : ∫ z in (t+s*c)..(t+s*y), G z = (f y - f c)/s := by
      have hid : ∫ z in c..y, g z = ∫ z in c..y, deriv f z := hind le_rfl hy.1 hy.2 (Ψ := id)
      rw [hcomp (fun z => g z/s^2), intervalIntegral.integral_div, hid]
      have hsub : uIcc c y ⊆ uIcc 0 1 := by
        rw [uIcc_of_le hy.1, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc (by linarith) (by linarith [hy.2])
      rw [(h.ac.mono hsub).integral_deriv_eq_sub]
      field_simp
    change f y = s*(f c/s + _)
    rw [h4]; field_simp; ring
  · rw [hcomp (fun z => |g z/s^2 - a/s^2|), hind hp hpq hq (Ψ := fun w => |w/s^2 - a/s^2|)]
    have h4 : (fun z => |deriv f z/s^2 - a/s^2|) = fun z => |deriv f z - a|/s^2 := by
      funext z; rw [← sub_div, abs_div, abs_of_pos (show 0 < s^2 by positivity)]
    rw [h4, intervalIntegral.integral_div]; field_simp

theorem NearSeq.ratio (hs : NearSeq x lam u v) (hl : 0 < lam) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
    u n < v n ∧ ∀ y ∈ Icc (u n) (v n), |y-x| ≤ K*(v n - u n) := by
  obtain ⟨R, hR⟩ := hs.near
  refine ⟨2*|R|/lam + 1, by positivity, ?_⟩
  filter_upwards [hR, hs.len.eventually_const_lt (half_lt_self hl), eventually_gt_atTop 0]
    with n h1 h2 hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set T := (n:ℝ)^(1/3:ℝ)
  have h3 : 0 < v n - u n := by by_contra! h; nlinarith
  refine ⟨by linarith, fun y hy => ?_⟩
  have h4 : |u n - x| ≤ 2*|R|/lam*(v n - u n) := by
    have h5 : T*|u n - x| ≤ |R| := h1.trans (le_abs_self R)
    have h6 : |R| * 1 ≤ |R| * (2/lam*(T*(v n - u n))) := by
      gcongr
      rw [div_mul_eq_mul_div, le_div_iff₀ hl]; linarith
    refine le_of_mul_le_mul_left ?_ hT
    calc T*|u n - x| ≤ |R| * (2/lam*(T*(v n - u n))) := by linarith
      _ = _ := by ring
  have h5 : |y-x| ≤ (y - u n) + |u n - x| := by
    have := abs_add_le (y - u n) (u n - x)
    rw [abs_of_nonneg (show 0 ≤ y - u n by linarith [hy.1])] at this
    convert this using 2; ring
  linarith [hy.2]

theorem NearSeq.width (hs : NearSeq x lam u v) : Tendsto (fun n => v n - u n) atTop (𝓝 0) := by
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine (hs.len.div_atTop hT).congr' ?_
  filter_upwards [hT.eventually_gt_atTop 0] with n hn
  field_simp

/-- **In the windows the target is close to the smooth density.** -/
theorem Model.rough (hM : Model f a x c d s t φ γ F G) (hd : HasDerivAt f a x)
    (hi : IntervalIntegrable (deriv f) volume 0 1) (hL : LebesguePt f a x)
    (hs : NearSeq x lam u v) (hl : 0 < lam) (hc : ∀ᶠ n in atTop, c < u n ∧ v n < d) :
    RoughOn F G φ γ (fun n => t+s*u n) fun n => t+s*v n := by
  obtain ⟨K, hK, hr⟩ := hs.ratio hl
  have hs0 := hM.pos
  have hw := hs.width
  have hsc (n) : (t+s*v n) - (t+s*u n) = s*(v n - u n) := by ring
  refine ⟨hM.cont, hM.int, hM.prim, fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨r, hr0, hleb⟩ := hL (ε*s^2/K) (by positivity)
    have hm : 0 < min r (min (x-c) (d-x)) :=
      lt_min hr0 (lt_min (sub_pos.mpr hM.left) (sub_pos.mpr hM.right))
    filter_upwards [hr, hc, hw.eventually_le_const (show 0 < min r (min (x-c) (d-x))/K by positivity)]
      with n ⟨h1, h2⟩ ⟨h3, h4⟩ h5
    have h6 : K*(v n - u n) ≤ min r (min (x-c) (d-x)) := by rwa [le_div_iff₀' hK] at h5
    have h7 : 0 < K*(v n - u n) := mul_pos hK (sub_pos.mpr h1)
    have a1 := h6.trans ((min_le_right _ _).trans (min_le_left _ _))
    have a2 := h6.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hM.slope _ ⟨h3, h1.trans h4⟩, hM.dist _ _ h3.le h1.le h4.le, hsc]
    have b1 := (abs_le.mp (h2 _ ⟨le_rfl, h1.le⟩)).1
    have b2 := (abs_le.mp (h2 _ ⟨h1.le, le_rfl⟩)).2
    have h8 : (∫ z in u n..v n, |deriv f z - a|) ≤
        ∫ z in (x-K*(v n - u n))..(x+K*(v n - u n)), |deriv f z - a| := by
      refine intervalIntegral.integral_mono_interval (by linarith) h1.le (by linarith)
        (ae_of_all _ fun z => abs_nonneg _) ?_
      refine ((hi.mono_set ?_).sub intervalIntegrable_const).abs
      rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by linarith [hM.low]) (by linarith [hM.high])
    rw [div_le_iff₀ hs0]
    refine (h8.trans (hleb _ h7 (h6.trans (min_le_left _ _)))).trans (le_of_eq ?_)
    field_simp
  · obtain ⟨r, hr0, htan⟩ := exists_tangent hd (η := ε*s^2/K) (by positivity)
    filter_upwards [hr, hc, hw.eventually_le_const (show 0 < r/K by positivity)]
      with n ⟨h1, h2⟩ ⟨h3, h4⟩ h5 z hz
    have h6 : K*(v n - u n) ≤ r := by rwa [le_div_iff₀' hK] at h5
    have ez : z = t + s*((z-t)/s) := by field_simp; ring
    have hy : (z-t)/s ∈ Icc (u n) (v n) := by
      constructor
      · rw [le_div_iff₀ hs0]; linarith [hz.1]
      · rw [div_le_iff₀ hs0]; linarith [hz.2]
    set y := (z-t)/s
    have hy' : y ∈ Icc c d := ⟨h3.le.trans hy.1, hy.2.trans h4.le⟩
    have h7 := htan y ((h2 y hy).trans h6)
    have e1 : f y - f x - a*(y-x) = s*(F z - φ z) := by
      rw [hM.target y hy', ← ez]
      have := hM.tangent y hy'
      rw [← ez] at this
      linear_combination -this
    rw [e1, abs_mul, abs_of_pos hs0] at h7
    rw [hsc]
    have h8 : s*|F z - φ z| ≤ s*(ε*(s*(v n - u n))) := by
      refine h7.trans ((mul_le_mul_of_nonneg_left (h2 y hy) (by positivity)).trans (le_of_eq ?_))
      field_simp
    exact le_of_mul_le_mul_left h8 hs0

end OracleCount.VarRough
