module

public import CountClt.LimitDefs
import Mathlib.Tactic

/-! # Local units

Facts about the unit of length ℓ and the unit of mass n f ℓ for a density of the class `Smooth`,
and about windows with L units.

* `Smooth.bounds`: f and |f'| lie between positive constants, and f' has one sign.
* `unitLen_bounds`, `unitMass_bounds`: ℓ is of order n^{-1/3} and the mass is of order n^{2/3}.
* `Smooth.unit_cube`, `Smooth.unit_slope`: the slope is one in local units.
* `WinSeq.width`, `WinSeq.near`, `WinSeq.near_deriv`: the window shrinks, and f and f' are nearly
  constant on it.
* `WinSeq.mass_ratio`, `WinSeq.mass_top`: the window has L units of mass in the limit. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot SharpRisk SharpCount SharpCount.Mesh OracleCount.AlmostSure

variable {f g : ℝ → ℝ} {L : ℝ} {u v : ℕ → ℝ} {n : ℕ} {x : ℝ}

/-! ### Bounds for f and its derivative -/

theorem deriv_ge_of_slope {G F : ℝ → ℝ} {m : ℝ} (hd : ∀ x, HasDerivAt F (G x) x)
    (h : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → m*(y-x) ≤ F y - F x) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    m ≤ G x := by
  have h1 : HasDerivWithinAt (fun y => F y - m*y) (G x - m) (Icc 0 1) x := by
    have h2 : HasDerivAt (fun y => m*y) m x := by simpa using (hasDerivAt_id x).const_mul m
    exact ((hd x).fun_sub h2).hasDerivWithinAt
  have h2 : MonotoneOn (fun y => F y - m*y) (Icc 0 1) := fun a ha b hb hab => by
    have := h a b ha.1 hab hb.2
    change F a - m*a ≤ F b - m*b
    linarith
  have h3 := h2.derivWithin_nonneg (x := x)
  rw [h1.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)] at h3
  linarith

/-- f and |g| lie between positive constants on [0,1], and g has one sign there. -/
theorem Smooth.bounds (h : Smooth f g) : ∃ s c C : ℝ, (s = 1 ∨ s = -1) ∧ 0 < c ∧ 0 < C ∧
    ∀ x ∈ Icc (0:ℝ) 1, c ≤ f x ∧ f x ≤ C ∧ c ≤ s*g x ∧ s*g x ≤ C := by
  have hne : (Icc (0:ℝ) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨p, hp, hp'⟩ := isCompact_Icc.exists_isMinOn hne h.cont.continuousOn
  obtain ⟨q, hq, hq'⟩ := isCompact_Icc.exists_isMaxOn hne h.cont.continuousOn
  have h0 := h.sloped.pos p hp
  have h0' := h.sloped.pos q hq
  obtain ⟨Λ, hΛ, h1⟩ := h.sloped.slope
  have hd (x : ℝ) : HasDerivAt (fun y => f 0 + ∫ z in (0:ℝ)..y, g z) (g x) x :=
    (intervalIntegral.integral_hasDerivAt_right (h.deriv_cont.intervalIntegrable _ _)
      (h.deriv_cont.stronglyMeasurableAtFilter _ _)
      h.deriv_cont.continuousAt).const_add _
  have he {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      (f 0 + ∫ z in (0:ℝ)..y, g z) - (f 0 + ∫ z in (0:ℝ)..x, g z) = f y - f x := by
    rw [← h.prim y ⟨hx.trans hxy, hy⟩, ← h.prim x ⟨hx, hxy.trans hy⟩]
  have main : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ Icc (0:ℝ) 1, 1/Λ ≤ s*g x ∧ s*g x ≤ Λ := by
    rcases h1 with h1 | h1
    · refine ⟨1, .inl rfl, fun x hx => ⟨?_, ?_⟩⟩ <;> rw [one_mul]
      · refine deriv_ge_of_slope hd (fun a b ha hab hb => ?_) hx
        rw [he ha hab hb, one_div_mul_eq_div]; exact (h1 a b ha hab hb).1
      · refine neg_le_neg_iff.mp (deriv_ge_of_slope (fun x => (hd x).neg) (fun a b ha hab hb => ?_)
          hx)
        have := he ha hab hb; have := (h1 a b ha hab hb).2
        simp only [Pi.neg_apply]; linarith
    · refine ⟨-1, .inr rfl, fun x hx => ⟨?_, ?_⟩⟩ <;> rw [neg_one_mul]
      · refine deriv_ge_of_slope (fun x => (hd x).neg) (fun a b ha hab hb => ?_) hx
        have := he ha hab hb; have := (h1 a b ha hab hb).1
        rw [one_div_mul_eq_div]; simp only [Pi.neg_apply]; linarith
      · refine neg_le_neg_iff.mp ?_
        rw [neg_neg]
        refine deriv_ge_of_slope hd (fun a b ha hab hb => ?_) hx
        have := (h1 a b ha hab hb).2
        rw [he ha hab hb]; linarith
  obtain ⟨s, hs, h2⟩ := main
  refine ⟨s, min (f p) (1/Λ), max (f q) Λ, hs, by positivity, by positivity, fun x hx => ?_⟩
  exact ⟨(min_le_left _ _).trans (hp' hx), (hq' hx).trans (le_max_left _ _),
    (min_le_right _ _).trans (h2 x hx).1, (h2 x hx).2.trans (le_max_right _ _)⟩

theorem Smooth.pos (h : Smooth f g) (hx : x ∈ Icc (0:ℝ) 1) : 0 < f x := h.sloped.pos x hx

theorem Smooth.ne (h : Smooth f g) (hx : x ∈ Icc (0:ℝ) 1) : g x ≠ 0 := by
  obtain ⟨s, c, C, -, hc, -, hb⟩ := h.bounds
  intro h0
  have := (hb x hx).2.2.1
  rw [h0, mul_zero] at this
  linarith

/-- g has the same sign on [0,1]. -/
theorem Smooth.sign (h : Smooth f g) : ∃ s : SignType, s ≠ 0 ∧
    ∀ x ∈ Icc (0:ℝ) 1, SignType.sign (g x) = s := by
  obtain ⟨s, c, C, hs, hc, -, hb⟩ := h.bounds
  rcases hs with rfl | rfl
  · exact ⟨1, by decide, fun x hx => sign_pos (by linarith [(hb x hx).2.2.1])⟩
  · exact ⟨-1, by decide, fun x hx => sign_neg (by linarith [(hb x hx).2.2.1])⟩

/-- The extension of f by constants is a density in the sense of `Dens`, with the same law. -/
theorem Smooth.dens (h : Smooth f g) : Dens (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) ∧
    densLaw (ext f) = densLaw f := ⟨h.sloped.h1.dens, h.sloped.h1.law_ext⟩

theorem Smooth.prob (h : Smooth f g) : IsProbabilityMeasure (densLaw f) := h.sloped.h1.prob

/-! ### The units -/

theorem Smooth.unitLen_pos (h : Smooth f g) (hn : 0 < n) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < unitLen f g n x := by
  have := h.pos hx; have := h.ne hx
  unfold unitLen; positivity

theorem Smooth.unitMass_pos (h : Smooth f g) (hn : 0 < n) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < unitMass f g n x := by
  have := h.pos hx; have := h.unitLen_pos hn hx
  unfold unitMass; positivity

theorem Smooth.unit_cube (h : Smooth f g) (hn : 0 < n) (hx : x ∈ Icc (0:ℝ) 1) :
    unitLen f g n x ^ 3 * (n*g x^2) = f x := by
  have h1 := h.pos hx; have h2 := h.ne hx
  have h3 : unitLen f g n x ^ 3 = f x/(n*g x^2) := by
    rw [unitLen, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [h3]; field_simp

/-- The slope is one in local units. -/
theorem Smooth.unit_slope (h : Smooth f g) (hn : 0 < n) (hx : x ∈ Icc (0:ℝ) 1) :
    g x^2 * unitLen f g n x ^ 2 * unitMass f g n x = f x^2 := by
  unfold unitMass
  linear_combination f x * h.unit_cube hn hx

theorem Smooth.unitLen_eq (h : Smooth f g) (n : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    unitLen f g n x = (f x/g x^2)^(1/3:ℝ) / (n:ℝ)^(1/3:ℝ) := by
  have := (h.pos hx).le
  rw [unitLen, mul_comm, ← div_div, Real.div_rpow (by positivity) (by positivity)]

/-- The unit of length is of order n^{-1/3} and the unit of mass is of order n^{2/3}. -/
theorem Smooth.unit_bounds (h : Smooth f g) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 0 < n → ∀ x ∈ Icc (0:ℝ) 1,
      (c/(n:ℝ)^(1/3:ℝ) ≤ unitLen f g n x ∧ unitLen f g n x ≤ C/(n:ℝ)^(1/3:ℝ)) ∧
      c*(n:ℝ)^(2/3:ℝ) ≤ unitMass f g n x ∧ unitMass f g n x ≤ C*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨s, c, C, hs, hc, hC, hb⟩ := h.bounds
  let c₁ := (c/C^2)^(1/3:ℝ)
  let C₁ := (C/c^2)^(1/3:ℝ)
  have hc1 : 0 < c₁ := by positivity
  have hC1 : 0 < C₁ := by positivity
  refine ⟨min c₁ (c*c₁), max C₁ (C*C₁), by positivity, by positivity, fun n hn x hx => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hb x hx
  have hf := h.pos hx
  have hg : g x^2 = (s*g x)^2 := by rcases hs with rfl | rfl <;> ring
  have hsg : 0 < s*g x := by linarith
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have e1 : c₁ ≤ (f x/g x^2)^(1/3:ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [hg]; gcongr
  have e2 : (f x/g x^2)^(1/3:ℝ) ≤ C₁ := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [hg]; gcongr
  have l1 : c₁/(n:ℝ)^(1/3:ℝ) ≤ unitLen f g n x := by rw [h.unitLen_eq n hx]; gcongr
  have l2 : unitLen f g n x ≤ C₁/(n:ℝ)^(1/3:ℝ) := by rw [h.unitLen_eq n hx]; gcongr
  have hr (y : ℝ) : (n:ℝ)*(y/(n:ℝ)^(1/3:ℝ)) = y*(n:ℝ)^(2/3:ℝ) := by
    have : (n:ℝ) = (n:ℝ)^(2/3:ℝ)*(n:ℝ)^(1/3:ℝ) := by rw [← Real.rpow_add hN]; norm_num
    have h3 : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
    nth_rewrite 1 [this]
    field_simp
  refine ⟨⟨le_trans ?_ l1, l2.trans ?_⟩, ?_, ?_⟩
  · gcongr; exact min_le_left _ _
  · gcongr; exact le_max_left _ _
  · calc min c₁ (c*c₁)*(n:ℝ)^(2/3:ℝ) ≤ c*c₁*(n:ℝ)^(2/3:ℝ) := by gcongr; exact min_le_right _ _
      _ = c*(n*(c₁/(n:ℝ)^(1/3:ℝ))) := by rw [hr]; ring
      _ ≤ f x*(n*unitLen f g n x) := by gcongr
      _ = _ := by rw [unitMass]; ring
  · calc unitMass f g n x = f x*(n*unitLen f g n x) := by rw [unitMass]; ring
      _ ≤ C*(n*(C₁/(n:ℝ)^(1/3:ℝ))) := by
          have := (h.unitLen_pos hn hx).le
          gcongr
      _ = C*C₁*(n:ℝ)^(2/3:ℝ) := by rw [hr]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem Smooth.unitLen_tendsto (h : Smooth f g) (hu : ∀ n, u n ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => unitLen f g n (u n)) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, hC, hb⟩ := h.unit_bounds
  have h1 : Tendsto (fun n : ℕ => C/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_gt_atTop 0] with n hn using (h.unitLen_pos hn (hu n)).le
  · filter_upwards [eventually_gt_atTop 0] with n hn using (hb n hn _ (hu n)).1.2

theorem Smooth.unitMass_tendsto (h : Smooth f g) (hu : ∀ n, u n ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => unitMass f g n (u n)) atTop atTop := by
  obtain ⟨c, C, hc, hC, hb⟩ := h.unit_bounds
  have h1 : Tendsto (fun n : ℕ => c*(n:ℝ)^(2/3:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hc
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn using (hb n hn _ (hu n)).2.1

/-! ### Windows -/

theorem WinSeq.mem_left (hs : WinSeq f g L u v) (n : ℕ) : u n ∈ Icc (0:ℝ) 1 :=
  ⟨hs.low n, (hs.lt n).le.trans (hs.high n)⟩

theorem WinSeq.mem_right (hs : WinSeq f g L u v) (n : ℕ) : v n ∈ Icc (0:ℝ) 1 :=
  ⟨(hs.low n).trans (hs.lt n).le, hs.high n⟩

theorem WinSeq.sub (hs : WinSeq f g L u v) (n : ℕ) : Icc (u n) (v n) ⊆ Icc (0:ℝ) 1 :=
  Icc_subset_Icc (hs.low n) (hs.high n)

/-- The window shrinks to a point. -/
theorem WinSeq.width (h : Smooth f g) (hs : WinSeq f g L u v) :
    Tendsto (fun n => v n - u n) atTop (𝓝 0) := by
  have h1 := hs.len.mul (h.unitLen_tendsto hs.mem_left)
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (h.unitLen_pos hn (hs.mem_left n)).ne'

/-- A continuous function is nearly constant on the window. -/
theorem WinSeq.near_of_cont (h : Smooth f g) (hs : WinSeq f g L u v) {φ : ℝ → ℝ}
    (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (u n) (v n), |φ x - φ (u n)| ≤ ε := by
  have h1 := isCompact_Icc.uniformContinuousOn_of_continuous
    (hφ.continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.mp h1 ε hε
  filter_upwards [(hs.width h).eventually_lt_const hδ] with n hn x hx
  refine (h2 x (hs.sub n hx) (u n) (hs.mem_left n) ?_).le
  rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
  linarith [hx.2]

theorem WinSeq.near (h : Smooth f g) (hs : WinSeq f g L u v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (u n) (v n), |f x - f (u n)| ≤ ε := hs.near_of_cont h h.cont hε

theorem WinSeq.near_deriv (h : Smooth f g) (hs : WinSeq f g L u v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (u n) (v n), |g x - g (u n)| ≤ ε :=
  hs.near_of_cont h h.deriv_cont hε

/-- An interval in the window has nearly the mass f(u) times its length. -/
theorem WinSeq.mass_near (h : Smooth f g) (hs : WinSeq f g L u v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p q, u n ≤ p → p ≤ q → q ≤ v n →
      |(∫ x in p..q, f x) - f (u n)*(q-p)| ≤ ε*(q-p) := by
  filter_upwards [hs.near h hε] with n hn p q hp hpq hq
  have h1 : (∫ x in p..q, f x) - f (u n)*(q-p) = ∫ x in p..q, (f x - f (u n)) := by
    rw [intervalIntegral.integral_sub (h.cont.intervalIntegrable _ _) (by simp),
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have h2 : ∀ x ∈ uIoc p q, ‖f x - f (u n)‖ ≤ ε := fun x hx => by
    rw [uIoc_of_le hpq] at hx
    exact hn x ⟨hp.trans hx.1.le, hx.2.trans hq⟩
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const h2
  rwa [abs_of_nonneg (sub_nonneg.mpr hpq), Real.norm_eq_abs, ← h1] at h3

/-- The mass of an interval in the window, divided by f(u) times its length, tends to one. -/
theorem WinSeq.piece_ratio (h : Smooth f g) (hs : WinSeq f g L u v) {p q : ℕ → ℝ}
    (hp : ∀ n, u n ≤ p n) (hpq : ∀ n, p n < q n) (hq : ∀ n, q n ≤ v n) :
    Tendsto (fun n => (∫ x in (p n)..(q n), f x)/(f (u n)*(q n - p n))) atTop (𝓝 1) := by
  obtain ⟨s, c, C, -, hc, -, hb⟩ := h.bounds
  refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.mass_near h (show 0 < ε/2*c by positivity))
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn.le _ _ (hp n) (hpq n).le (hq n)
  have h3 := sub_pos.mpr (hpq n)
  have h4 := (hb _ (hs.mem_left n)).1
  have h5 : 0 < f (u n)*(q n - p n) := mul_pos (by linarith) h3
  rw [Real.dist_eq, div_sub_one h5.ne', abs_div, abs_of_pos h5, div_lt_iff₀ h5]
  calc _ ≤ ε/2*c*(q n - p n) := h2
    _ ≤ ε/2*(f (u n)*(q n - p n)) := by rw [mul_assoc]; gcongr
    _ < _ := by nlinarith

/-- The window has L units of mass in the limit. -/
theorem WinSeq.mass_ratio (h : Smooth f g) (hs : WinSeq f g L u v) :
    Tendsto (fun n : ℕ => n*(∫ x in (u n)..(v n), f x)/unitMass f g n (u n)) atTop (𝓝 L) := by
  have h1 := hs.piece_ratio h (fun _ => le_rfl) hs.lt fun _ => le_rfl
  have h2 := h1.mul hs.len
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h3 := (h.unitLen_pos hn (hs.mem_left n)).ne'
  have h4 := (h.pos (hs.mem_left n)).ne'
  have h5 := (sub_pos.mpr (hs.lt n)).ne'
  have h6 : (n:ℝ) ≠ 0 := by positivity
  unfold unitMass
  field_simp

/-- The expected number of observations in the window tends to infinity. -/
theorem WinSeq.mass_top (h : Smooth f g) (hs : WinSeq f g L u v) (hL : 0 < L) :
    Tendsto (fun n : ℕ => n*∫ x in (u n)..(v n), f x) atTop atTop := by
  refine ((hs.mass_ratio h).pos_mul_atTop hL (h.unitMass_tendsto hs.mem_left)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (h.unitMass_pos hn (hs.mem_left n)).ne'

end OracleCount.CLT
