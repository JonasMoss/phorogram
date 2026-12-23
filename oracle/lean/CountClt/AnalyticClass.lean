module

public import CountClt.PeakClass
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic

/-! # Analytic densities

Section 4 of `oracle/notes/clt-class-lean.md`. A positive density that is analytic on a
neighbourhood of [0,1] is in the classes `Bumpy` and `PeakSmooth`, unless it is uniform on [0,1]
(`bumpy_iff_of_analytic`, `peak_of_analytic`).

If f is not uniform, then f' is not zero on all of [0,1]. So f' has finitely many zeros there. Near
a zero x₀ it is (t - x₀)^k g(t) with k ≥ 1 and g(x₀) ≠ 0. This holds on both sides of x₀, also for
x₀ = 0 and x₀ = 1. So x₀ is a critical point of order k (`critAt_of_pow`). For even k it is an
inflection. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT

variable {f f' g : ℝ → ℝ} {Λ α x₀ c d : ℝ}

/-- The size of the derivative near x₀, if the derivative does not change its sign. -/
theorem powerOn_of_size (h1 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf' : ContinuousOn f' (Icc 0 1)) (hc : 0 ≤ c) (hd : d ≤ 1) (hα : 0 ≤ α)
    (hs : (∀ t ∈ Icc c d, 0 ≤ f' t) ∨ ∀ t ∈ Icc c d, f' t ≤ 0)
    (h : ∀ t ∈ Icc c d, |t - x₀|^α/Λ ≤ |f' t| ∧ |f' t| ≤ Λ*|t - x₀|^α) :
    PowerOn Λ α x₀ f c d := by
  have hm : Continuous fun t : ℝ => |t - x₀|^α :=
    (by fun_prop : Continuous fun t : ℝ => |t - x₀|).rpow_const fun _ => .inr hα
  have up {f f' : ℝ → ℝ} (h1 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
      (hf' : ContinuousOn f' (Icc 0 1))
      (h : ∀ t ∈ Icc c d, |t - x₀|^α/Λ ≤ f' t ∧ f' t ≤ Λ*|t - x₀|^α) : PowerUp Λ α x₀ f c d := by
    intro x y hx hxy hy
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
    exact deriv_between (hc.trans hx) hxy (hy.trans hd) h1 hf' (hm.div_const Λ)
      (hm.const_mul Λ) fun t ht => h t ⟨hx.trans ht.1, ht.2.trans hy⟩
  rcases hs with hs | hs
  · exact .inl (up h1 hf' fun t ht => by rw [← abs_of_nonneg (hs t ht)]; exact h t ht)
  · exact .inr (up (fun t ht => (h1 t ht).neg) hf'.neg fun t ht => by
      rw [← abs_of_nonpos (hs t ht)]; exact h t ht)

/-- A zero of f' of a finite order k is a critical point of order k. -/
theorem critAt_of_pow (h1 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf' : ContinuousOn f' (Icc 0 1)) (hx : x₀ ∈ Icc (0:ℝ) 1) {k : ℕ} (hk : 0 < k)
    (hg : ContinuousAt g x₀) (hg0 : g x₀ ≠ 0) (h : ∀ᶠ t in 𝓝 x₀, f' t = (t - x₀)^k * g t) :
    CritAt f x₀ k := by
  have ha : 0 < |g x₀| := abs_pos.mpr hg0
  obtain ⟨R, hR, h2⟩ := Metric.eventually_nhds_iff.mp
    (h.and (Metric.continuousAt_iff'.mp hg _ (half_pos ha)))
  set Λ := 2/|g x₀| + 2*|g x₀| with hΛd
  have hΛ : 0 < Λ := by positivity
  have near (t : ℝ) (ht : |t - x₀| ≤ R/2) :
      f' t = (t - x₀)^k * g t ∧ |g t - g x₀| < |g x₀|/2 :=
    h2 (by rw [Real.dist_eq]; linarith)
  have size (t : ℝ) (ht : |t - x₀| ≤ R/2) :
      |t - x₀|^(k:ℝ)/Λ ≤ |f' t| ∧ |f' t| ≤ Λ*|t - x₀|^(k:ℝ) := by
    obtain ⟨e, h3⟩ := near t ht
    have h4 : |g x₀|/2 ≤ |g t| := by
      have := abs_sub_abs_le_abs_sub (g x₀) (g t); rw [abs_sub_comm] at this; linarith
    have h5 : |g t| ≤ 2*|g x₀| := by
      have := abs_sub_abs_le_abs_sub (g t) (g x₀); linarith
    have hu : 0 ≤ |t - x₀|^k := by positivity
    rw [e, abs_mul, abs_pow, Real.rpow_natCast]
    have h6 : 1/Λ ≤ |g x₀|/2 := by
      rw [div_le_iff₀ hΛ]
      have : |g x₀|/2*Λ = 1 + |g x₀|^2 := by rw [hΛd]; field_simp
      rw [this]; nlinarith [sq_nonneg |g x₀|]
    have h7 : 2*|g x₀| ≤ Λ := by
      have : 0 < 2/|g x₀| := by positivity
      rw [hΛd]; linarith
    constructor
    · rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (h6.trans h4) hu
    · rw [mul_comm Λ]; exact mul_le_mul_of_nonneg_left (h5.trans h7) hu
  -- the sign of g near x₀
  have hsign : (∀ t, |t - x₀| ≤ R/2 → 0 ≤ g t) ∨ ∀ t, |t - x₀| ≤ R/2 → g t ≤ 0 := by
    rcases lt_or_gt_of_ne hg0 with h3 | h3
    · refine .inr fun t ht => ?_
      have h4 := (abs_lt.mp (near t ht).2).2
      rw [abs_of_neg h3] at h4; linarith
    · refine .inl fun t ht => ?_
      have h4 := (abs_lt.mp (near t ht).2).1
      rw [abs_of_pos h3] at h4; linarith
  have side {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1) (hcd : ∀ t ∈ Icc c d, |t - x₀| ≤ R/2)
      (hp : (∀ t ∈ Icc c d, 0 ≤ (t - x₀)^k) ∨ ∀ t ∈ Icc c d, (t - x₀)^k ≤ 0) :
      PowerOn Λ k x₀ f c d := by
    refine powerOn_of_size h1 hf' hc hd (Nat.cast_nonneg k) ?_ fun t ht => size t (hcd t ht)
    rcases hp with hp | hp <;> rcases hsign with hs | hs
    · exact .inl fun t ht => by
        rw [(near t (hcd t ht)).1]; exact mul_nonneg (hp t ht) (hs t (hcd t ht))
    · exact .inr fun t ht => by
        rw [(near t (hcd t ht)).1]; exact mul_nonpos_of_nonneg_of_nonpos (hp t ht) (hs t (hcd t ht))
    · exact .inr fun t ht => by
        rw [(near t (hcd t ht)).1]; exact mul_nonpos_of_nonpos_of_nonneg (hp t ht) (hs t (hcd t ht))
    · exact .inl fun t ht => by
        rw [(near t (hcd t ht)).1]; exact mul_nonneg_of_nonpos_of_nonpos (hp t ht) (hs t (hcd t ht))
  refine ⟨hx, Nat.cast_pos.mpr hk, R/2, Λ, by positivity, hΛ, ?_, ?_⟩
  · refine side (le_max_left _ _) hx.2 (fun t ht => ?_) ?_
    · have := (le_max_right _ _).trans ht.1
      exact abs_le.mpr ⟨by linarith, by linarith [ht.2]⟩
    · rcases Nat.even_or_odd k with hk | hk
      · exact .inl fun t _ => hk.pow_nonneg _
      · exact .inr fun t ht => hk.pow_nonpos (by linarith [ht.2])
  · refine side hx.1 (min_le_left _ _) (fun t ht => ?_)
      (.inl fun t ht => pow_nonneg (by linarith [ht.1]) k)
    have := ht.2.trans (min_le_right _ _)
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith⟩

/-- A density with a continuous derivative is in `Bumpy` if f' has finitely many zeros and they are
critical points. -/
theorem bumpy_of_zeros (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hmass : (∫ x in (0:ℝ)..1, f x) = 1)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hf' : ContinuousOn f' (Icc 0 1)) (hfin : {x ∈ Icc (0:ℝ) 1 | f' x = 0}.Finite)
    (hcrit : ∀ x ∈ Icc (0:ℝ) 1, f' x = 0 → ∃ α, CritAt f x α) : Bumpy f := by
  refine ⟨hpos, ?_, hmass, hfin.toFinset, fun z hz => ?_, fun ϑ hϑ =>
    kinkedAt_of_deriv h1 hf' (fun t ht h0 => by simpa using ⟨ht, h0⟩) hϑ⟩
  · obtain ⟨S, hS⟩ := isCompact_Icc.bddAbove_image hf'.abs
    have hS' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |f' t| ≤ S := hS (mem_image_of_mem _ ht)
    have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS' 0 (by simp))
    refine ⟨S+1, by linarith, fun x y hx hxy hy => ?_⟩
    have := deriv_between hx hxy hy h1 hf' (continuous_const (y := -S)) (continuous_const (y := S))
      fun t ht => abs_le.mp (hS' t ⟨hx.trans ht.1, ht.2.trans hy⟩)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
  · have hz : z ∈ Icc (0:ℝ) 1 ∧ f' z = 0 := by simpa using hz
    exact hcrit z hz.1 hz.2

/-- A density of the class `Bumpy` with a continuous derivative is in `PeakSmooth`. -/
theorem Bumpy.peak (hb : Bumpy f) (h1 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hf' : ContinuousOn f' (Icc 0 1)) : PeakSmooth f := by
  obtain ⟨Z, hZ, hK⟩ := hb.crit
  obtain ⟨F, hF, h3⟩ := exists_contDiff h1 hf'
  refine ⟨hb.pos, hb.lip, hb.mass, Z, hZ, hK, fun ϑ hϑ => ⟨∅, fun c d h0 _ hd hU _ =>
    ⟨F, hF, fun y hy => ?_⟩⟩⟩
  have hy1 : y ∈ Icc (0:ℝ) 1 := ⟨h0.trans hy.1, hy.2.trans hd⟩
  obtain ⟨κ, Λ, hκ, hΛ, h4⟩ := hK ϑ hϑ
  refine ⟨(h3 y hy1).1, ?_⟩
  rw [(h3 y hy1).2]
  exact h4.deriv_ne hκ (by linarith) h1 hf' hy1 (hU hy)

/-- **Analytic densities.** A positive density that is analytic on a neighbourhood of [0,1] is in
the class `Bumpy`, if it is not uniform on [0,1]. -/
theorem bumpy_of_analytic (hf : AnalyticOnNhd ℝ f (Icc 0 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hmass : (∫ x in (0:ℝ)..1, f x) = 1) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : Bumpy f := by
  have ha : AnalyticOnNhd ℝ (deriv f) (Icc 0 1) := hf.deriv
  have h1 (x) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f (deriv f x) (Icc 0 1) x :=
    (hf x hx).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hc : ContinuousOn (deriv f) (Icc 0 1) := ha.continuousOn
  -- f' is not zero near any point
  have h2 (x) (hx : x ∈ Icc (0:ℝ) 1) : ¬ ∃ᶠ t in 𝓝[≠] x, deriv f t = 0 := fun h3 => by
    have h4 := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Icc hx h3
    have h5 (y) (hy : y ∈ Icc (0:ℝ) 1) : f y = f 0 := by
      have := deriv_between le_rfl hy.1 hy.2 h1 hc (continuous_const (y := (0:ℝ)))
        (continuous_const (y := (0:ℝ))) fun t ht => by
          rw [h4 ⟨ht.1, ht.2.trans hy.2⟩]; exact ⟨le_rfl, le_rfl⟩
      simp only [intervalIntegral.integral_zero] at this
      linarith [this.1, this.2]
    have h6 : f 0 = 1 := by
      rw [← hmass, intervalIntegral.integral_congr (g := fun _ => f 0) fun y hy => h5 y (by
        rwa [uIcc_of_le zero_le_one] at hy)]
      simp
    obtain ⟨y, hy, hy1⟩ := hne
    exact hy1 ((h5 y hy).trans h6)
  refine bumpy_of_zeros hpos hmass h1 hc ?_ fun x hx h0 => ?_
  · by_contra hinf
    obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      fun x hx => hx.1
    refine h2 x hx (frequently_nhdsWithin_iff.mpr ?_)
    exact (accPt_iff_frequently.mp hacc).mono fun t ht => ⟨ht.2.2, ht.1⟩
  · obtain ⟨k, g, hg, hg0, h3⟩ := (ha x hx).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
      fun h3 => h2 x hx (h3.filter_mono nhdsWithin_le_nhds).frequently
    refine ⟨k, critAt_of_pow h1 hc hx (Nat.pos_of_ne_zero ?_) hg.continuousAt hg0 h3⟩
    rintro rfl
    have h4 := h3.self_of_nhds
    rw [h0, pow_zero, one_smul] at h4
    exact hg0 h4.symm

/-- The uniform density is the only exception. -/
theorem bumpy_iff_of_analytic (hf : AnalyticOnNhd ℝ f (Icc 0 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hmass : (∫ x in (0:ℝ)..1, f x) = 1) :
    Bumpy f ↔ ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1 :=
  ⟨Bumpy.not_one, bumpy_of_analytic hf hpos hmass⟩

/-- **Analytic densities** are also in the class `PeakSmooth`, if they are not uniform on [0,1]. -/
theorem peak_of_analytic (hf : AnalyticOnNhd ℝ f (Icc 0 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hmass : (∫ x in (0:ℝ)..1, f x) = 1) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : PeakSmooth f :=
  (bumpy_of_analytic hf hpos hmass hne).peak
    (fun x hx => (hf x hx).differentiableAt.hasDerivAt.hasDerivWithinAt) hf.deriv.continuousOn

/-- **A flat minimum.** All derivatives of 79/80 + (x - 1/2)⁴ up to the third are zero at 1/2. So
`peak_of_deriv` does not apply to this density. -/
theorem peak_quartic : PeakSmooth fun x => 79/80 + (x - 1/2)^4 := by
  refine peak_of_analytic (fun x _ => by fun_prop) (fun x _ => by positivity) ?_
    ⟨0, by simp, by norm_num⟩
  rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^4), integral_pow]
  norm_num

end OracleCount.CLT
