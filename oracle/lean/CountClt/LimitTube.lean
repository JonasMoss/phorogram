module

public import CountClt.LimitNoise
public import CountClt.LimitCells
public import SharpCount.SampleScale
import Mathlib.Tactic

/-! # Up-crossings of a window are tube mass

`winFit_tube`: in a window with L local units, the number of up-crossings of a histogram is the
mass of a thin tube, for all histograms with bounded loss at once. Also few up-crossings are not
robust. This is step 2 of section 10.3 of `oracle/notes/clt-lean.md`.

The window is cut into M = m⁸ cells of equal probability, where m depends on L, Λ and ϑ only. In
units of √(n f ℓ) a cell has at most the order m⁻⁴ of up-crossings. The error is a sum of three
terms of order m⁻¹ (`window_cells`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot SharpRisk SharpCount OracleCount.AlmostSure

variable {f g : ℝ → ℝ} {L a b : ℝ} {u v : ℕ → ℝ} {n : ℕ}

/-! ### The kernel -/

theorem tri_eq (ha : 0 < a) (y : ℝ) : tri a y = max 0 (a-|y|)/a^2 := by
  have h1 : max 0 (1-|y|/a) = max 0 (a-|y|)/a := by
    have h2 : 1-|y|/a = (a-|y|)/a := by field_simp
    rw [h2]; simpa using max_div_div_right ha.le 0 (a-|y|)
  rw [tri, h1, div_div, pow_two]

theorem tri_width (ha : 0 < a) (hb : a/2 ≤ b) (y : ℝ) : |tri b y - tri a y| ≤ 4*|b-a|/a^2 := by
  have hb0 : 0 < b := by linarith
  have h1 : |max 0 (b-|y|) - max 0 (a-|y|)| ≤ |b-a| := by
    have := abs_max_sub_max_le_abs (b-|y|) (a-|y|) 0
    rwa [max_comm _ 0, max_comm _ 0, sub_sub_sub_cancel_right] at this
  have h2 : 0 ≤ max 0 (b-|y|) := le_max_left _ _
  have h3 : max 0 (b-|y|) ≤ b := max_le hb0.le (by linarith [abs_nonneg y])
  rw [tri_eq ha, tri_eq hb0]
  have e : max 0 (b-|y|)/b^2 - max 0 (a-|y|)/a^2 =
      (max 0 (b-|y|) - max 0 (a-|y|))/a^2 - max 0 (b-|y|)*((b-a)*(b+a)/(b^2*a^2)) := by
    field_simp; ring
  have h4 : |max 0 (b-|y|) * ((b-a)*(b+a)/(b^2*a^2))| ≤ 3*|b-a|/a^2 := by
    rw [abs_mul, abs_of_nonneg h2, abs_div, abs_mul, abs_of_pos (show 0 < b+a by linarith),
      abs_of_pos (show 0 < b^2*a^2 by positivity)]
    calc _ ≤ b*(|b-a| * (b+a)/(b^2*a^2)) := by gcongr
      _ = |b-a|/a^2*((b+a)/b) := by field_simp
      _ ≤ |b-a|/a^2*3 := by gcongr; rw [div_le_iff₀ hb0]; linarith
      _ = _ := by ring
  have h5 : |(max 0 (b-|y|) - max 0 (a-|y|))/a^2| ≤ |b-a|/a^2 := by
    rw [abs_div, abs_of_pos (show 0 < a^2 by positivity)]; gcongr
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add h5 h4).trans (le_of_eq (by ring)))

/-- The kernels are close, uniformly on the line, if their widths are close. -/
theorem tri_tendsto (ha : 0 < a) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 0 < b n ∧ ∀ y, |tri (b n) y - tri a y| ≤ ε := by
  have h1 : Tendsto (fun n => 4*|b n - a|/a^2) atTop (𝓝 0) := by
    have := (((hb.sub_const a).abs).const_mul 4).div_const (a^2)
    simpa using this
  filter_upwards [hb.eventually_const_lt (show a/2 < a by linarith), h1.eventually_lt_const hε]
    with n h2 h3
  exact ⟨by linarith, fun y => (tri_width ha h2.le y).trans h3.le⟩

theorem tri_gap_integrable (ha : 0 < a) (X : Fin n → ℝ) (B : Bins) (c l r : ℝ) :
    IntervalIntegrable (fun x => tri a (gap X B x/c)) volume l r := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc l r)) := by rw [uIoc]; infer_instance
  refine Integrable.of_bound (((continuous_tri a).measurable.comp
    ((measurable_gap X B).div_const c)).aestronglyMeasurable) (1/a) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Mesh.tri_nonneg ha _)]
  exact Mesh.tri_le ha _

/-! ### Tube mass in local units -/

/-- The tube mass in the units of [S], written in local units. N is the unit of mass. The widths a
and b belong to the units T and √N. -/
theorem tube_units (hD : Dens f g) {T N l r : ℝ} (hb : 0 < b) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hN : 0 < N) (hl0 : 0 ≤ l) (hlr : l ≤ r) (hr1 : r ≤ 1) (hl : 0 < f l) (hr : 0 < f r)
    (X : Fin n → ℝ) (B : Bins) :
    tubeTime (b*(√N/T)) T f X B (Ioc (prim f l) (prim f r)) =
      n/√N*∫ x in l..r, tri b (gap X B x/√N)*f x := by
  have hs : 0 < √N := Real.sqrt_pos.mpr hN
  have hc : 0 < √N/T := by positivity
  rw [← tube_interval hD (by positivity) hT hn hl0 hlr hr1 hl hr, histTube_eq hT hn,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have h1 : gap X B x/T = √N/T*(gap X B x/√N) := by field_simp
  rw [h1, tri_scale hc, mul_div_cancel_right₀ _ hc.ne', hn]
  field_simp

/-- Replace the width b by a, and f by its value at the left end. -/
theorem tube_change (hf : Continuous f) (ha : 0 < a) (hb : 0 < b) {ε ρ l r c : ℝ} (hlr : l ≤ r)
    (hfl : 0 < f l) (hε1 : ε ≤ 1) (hε : ∀ x ∈ Icc l r, |f x - f l| ≤ ε*f l)
    (hρ : ∀ y, |tri b y - tri a y| ≤ ρ) (X : Fin n → ℝ) (B : Bins) :
    |(∫ x in l..r, tri b (gap X B x/c)*f x)/f l - ∫ x in l..r, tri a (gap X B x/c)| ≤
      (2*ρ+ε/a)*(r-l) := by
  have i1 := (tri_gap_integrable hb X B c l r).mul_continuousOn hf.continuousOn
  have i2 := tri_gap_integrable ha X B c l r
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub (i1.div_const _) i2]
  have h1 : ∀ x ∈ uIoc l r, ‖tri b (gap X B x/c)*f x/f l - tri a (gap X B x/c)‖ ≤ 2*ρ+ε/a := by
    intro x hx
    rw [uIoc_of_le hlr] at hx
    have h2 := hε x (Ioc_subset_Icc_self hx)
    have h3 := hρ (gap X B x/c)
    have h4 := Mesh.tri_nonneg ha (gap X B x/c)
    have h5 := Mesh.tri_le ha (gap X B x/c)
    have h6 : |f x/f l - 1| ≤ ε := by
      rw [div_sub_one hfl.ne', abs_div, abs_of_pos hfl, div_le_iff₀ hfl]; exact h2
    have h7 : |f x/f l| ≤ 2 := by
      have := abs_add_le (f x/f l - 1) 1
      rw [sub_add_cancel, abs_one] at this; linarith
    have e : tri b (gap X B x/c)*f x/f l - tri a (gap X B x/c) =
        (tri b (gap X B x/c) - tri a (gap X B x/c))*(f x/f l) +
          tri a (gap X B x/c)*(f x/f l - 1) := by ring
    have hρ0 := (abs_nonneg _).trans h3
    rw [e, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h4]
    calc _ ≤ ρ*2 + 1/a*ε := by gcongr
      _ = _ := by ring
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  rwa [abs_of_nonneg (sub_nonneg.mpr hlr), Real.norm_eq_abs] at h2

/-! ### The choice of the constants -/

/-- What holds for the window when n is large. -/
theorem WinSeq.large (h : Smooth f g) (hs : WinSeq f g L u v) (hL : 0 < L) (K : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, 0 < n ∧
      n*(∫ x in (u n)..(v n), f x) ≤ 2*L*unitMass f g n (u n) ∧
      K ≤ n*(∫ x in (u n)..(v n), f x) ∧ (∫ x in (u n)..(v n), f x) ≤ 1/2 ∧
      v n - u n ≤ 2*L*unitLen f g n (u n) ∧
      ∀ x ∈ Icc (u n) (v n), |f x - f (u n)| ≤ ε*f (u n) := by
  obtain ⟨s, c, C, -, hc, hC, hb⟩ := h.bounds
  have hw : ∀ᶠ n in atTop, v n - u n < 1/(2*C) :=
    (hs.width h).eventually_lt_const (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    (hs.mass_ratio h).eventually_lt_const (show L < 2*L by linarith),
    (hs.mass_top h hL).eventually_ge_atTop K, hw,
    hs.len.eventually_lt_const (show L < 2*L by linarith),
    hs.near h (show 0 < ε*c by positivity)] with n hn h1 h2 h3 h4 h5
  have hu := hs.mem_left n
  rw [div_lt_iff₀ (h.unitMass_pos hn hu)] at h1
  rw [div_lt_iff₀ (h.unitLen_pos hn hu)] at h4
  refine ⟨hn, h1.le, h2, ?_, h4.le, fun x hx => (h5 x hx).trans ?_⟩
  · have h6 : (∫ x in (u n)..(v n), f x) ≤ ∫ _ in (u n)..(v n), C :=
      intervalIntegral.integral_mono_on (hs.lt n).le (h.cont.intervalIntegrable _ _) (by simp)
        fun x hx => (hb x (hs.sub n hx)).2.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h6
    rw [lt_div_iff₀ (by positivity)] at h3
    linarith
  · have := (hb _ hu).1; gcongr

/-- The three terms of `window_cells` for M = m⁸ cells. -/
theorem cells_size {C Λ N I m : ℝ} (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hm : 0 < m)
    (hI : I ≤ 2*L*N) :
    √(I/m^8)*(m^8*(1/m^5) + C*m^3*(2*Λ) + m^3) ≤ √(2*L)*(2+2*C*Λ)/m*√N := by
  have h1 : √(I/m^8) ≤ √(2*L)*√N/m^4 := by
    rw [Real.sqrt_div' _ (by positivity), show m^8 = (m^4)^2 by ring,
      Real.sqrt_sq (by positivity), ← Real.sqrt_mul (by positivity)]
    gcongr
  calc _ ≤ √(2*L)*√N/m^4*(m^8*(1/m^5) + C*m^3*(2*Λ) + m^3) := by gcongr
    _ = _ := by field_simp; ring

/-- The energy of the fitted curve in the window. -/
theorem window_energy (h : Smooth f g) {l r T Λ : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) {X : Fin n → ℝ} {B : Bins} (hB : FreePartition B)
    (hf : ∀ x ∈ Icc l r, |f x - f l| ≤ 1/2*f l) (hc : n*sqErr f X B l r ≤ Λ*f l) :
    HasEnergyOn (OracleCount.timeCurve (ext f) X B T) (prim (ext f) l) (prim (ext f) r) (2*Λ) := by
  have h0 : 0 < f l := h.pos ⟨hl, hlr.le.trans hr⟩
  have hs : Spot (ext f) (f l/2) (2*f l) l r := spot_ext (by positivity) hl hlr hr
    (fun x hx => by linarith [(abs_le.mp (hf x hx)).1])
    (fun x hx => by linarith [(abs_le.mp (hf x hx)).2])
  have h1 := interval_energy (L := Λ*f l/T) h.dens.1 hs hB hT hn (by
    rw [loss_ext hl hlr.le hr, div_mul_cancel₀ _ hT.ne']; exact hc)
  have e : Λ*f l/T/(f l/2)*T = 2*Λ := by field_simp
  rwa [e] at h1

theorem root_pos (hn : 0 < n) : 0 < (n:ℝ)^(1/3:ℝ) := by positivity

/-- **Up-crossings of a window are tube mass, and few of them are not robust.** -/
theorem winFit_tube {L Λ ϑ : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ) (hϑ : 0 < ϑ) : ∃ a₀ β₀ : ℝ, 0 < a₀ ∧
    0 < β₀ ∧ ∀ a, 0 < a → a ≤ a₀ → ∀ (f g : ℝ → ℝ), Smooth f g →
    ∀ u v : ℕ → ℝ, WinSeq f g L u v → ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real Eᶜ ≤ ϑ ∧
      ∀ X ∈ E, ∀ B, FreePartition B →
        n*sqErr f X B (u n) (v n) ≤ Λ*f (u n) →
        |(ups X B (Ico (u n) (v n)) : ℝ)/√(unitMass f g n (u n)) -
          (∫ x in (u n)..(v n), tri a (gap X B x/√(unitMass f g n (u n))))/
            unitLen f g n (u n)| ≤ ϑ ∧
        (weakUps β₀ X B (Ico (u n) (v n)) : ℝ) ≤ ϑ*√(unitMass f g n (u n)) := by
  obtain ⟨C, hC, H⟩ := window_cells
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (max (4*C/ϑ) (√(2*L)*(2+2*C*Λ)/(ϑ/3))))
  simp only [max_le_iff] at hm
  obtain ⟨m1, m2, m3⟩ := hm
  have hm0 : (0:ℝ) < m := by linarith
  rw [div_le_comm₀ (by positivity) hm0] at m2
  replace m3 : √(2*L)*(2+2*C*Λ)/m ≤ ϑ/3 := by
    rwa [div_le_comm₀ (by positivity) hm0] at m3
  obtain ⟨a₁, ha₁, hunit⟩ := unit_tube.{0} (show 0 < 1/(m:ℝ)^5 by positivity)
    (show 0 < 1/(m:ℝ)^9 by positivity)
  obtain ⟨β₀, ε₁, hβ₀, hε₁, hrob⟩ := unit_robust.{0} (show 0 < 1/(m:ℝ)^5 by positivity)
    (show 0 < 1/(m:ℝ)^9 by positivity)
  refine ⟨a₁*√(L/m^8), β₀, by positivity, hβ₀, fun a ha haa f g h u v hs => ?_⟩
  have hq : 0 < √(L/m^8) := by positivity
  let α := a/√(L/m^8)
  have hα : 0 < α := by positivity
  have hαa : α ≤ a₁ := (div_le_iff₀ hq).mpr haa
  obtain ⟨ε₀, hε₀, hlik⟩ := hunit α hα hαa
  let N (n : ℕ) := unitMass f g n (u n)
  let I (n : ℕ) := ∫ x in (u n)..(v n), f x
  let b (n : ℕ) := α*√(n*I n/N n/m^8)
  have hb : Tendsto b atTop (𝓝 a) := by
    have h1 := (((hs.mass_ratio h).div_const ((m:ℝ)^8)).sqrt).const_mul α
    rwa [show α*√(L/m^8) = a from div_mul_cancel₀ _ hq.ne'] at h1
  let K := 1 + 1/ε₀ + 1/ε₁ + 1/α
  have hK1 : 1 ≤ K := by
    have : 0 < 1/ε₀ + 1/ε₁ + 1/α := by positivity
    unfold K; linarith
  filter_upwards [hs.large h hL (K^2*m^8) (show 0 < min (1/2) (ϑ*a/(6*L)) by positivity),
    tri_tendsto ha hb (show 0 < ϑ/(12*L) by positivity)] with n hn hbn
  obtain ⟨hn, n1, n2, n3, n4, n5⟩ := hn
  obtain ⟨b1, b2⟩ := hbn
  have hD := h.dens.1
  have hlaw := h.dens.2
  have := h.prob
  have hu := hs.mem_left n
  have hv := hs.mem_right n
  have huv := hs.lt n
  have hI : 0 < I n := hs.mass_pos h n
  have hN : 0 < N n := h.unitMass_pos hn hu
  have hℓ := h.unitLen_pos hn hu
  have hfu := h.pos hu
  let T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := root_pos hn
  have hnT : (n:ℝ) = T^3 := root_cube n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let t := I n/m^8
  have ht : 0 < t := by positivity
  have hnt : K^2 ≤ n*t := by
    unfold t; rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; exact n2
  have hKs : K ≤ √(n*t) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ K)]; exact Real.sqrt_le_sqrt hnt
  have hsq : 0 < √(n*t) := by linarith
  have hnt1 : 1 ≤ n*t := (one_le_pow₀ hK1).trans hnt
  have small {e : ℝ} (he : 0 < e) (h1 : 1/e < K) : 1/√(n*t) < e := by
    rw [div_lt_iff₀ he] at h1
    rw [div_lt_iff₀ hsq]; nlinarith
  have i0 : 0 < 1/ε₀ := by positivity
  have i1 : 0 < 1/ε₁ := by positivity
  have i2 : 0 < 1/α := by positivity
  have hs0 : 1/√(n*t) < ε₀ := small hε₀ (by unfold K; linarith)
  have hs1 : 1/√(n*t) < ε₁ := small hε₁ (by unfold K; linarith)
  have hsα : 1 ≤ α*√(n*t) := by
    have h1 : 1/√(n*t) < α := small hα (by unfold K; linarith)
    rw [div_lt_iff₀ hsq] at h1; exact h1.le
  have ht2 : t ≤ 1/2 := (div_le_self hI.le (one_le_pow₀ m1)).trans n3
  have hend : prim (ext f) (u n) + ((m^8:ℕ):ℝ)*t = prim (ext f) (v n) := by
    have h1 : prim (ext f) (v n) - prim (ext f) (u n) = I n :=
      prim_ext_sub h.cont (hs.low n) huv.le (hs.high n)
    have h2 : ((m^8:ℕ):ℝ)*t = I n := by unfold t; push_cast; field_simp
    rw [h2, ← h1]; ring
  have h01 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : prim (ext f) x ∈ Icc (0:ℝ) 1 := by
    rw [← hD.image]; exact mem_image_of_mem _ hx
  have hA : (1:ℝ) ≤ (m:ℝ)^3 := one_le_pow₀ m1
  obtain ⟨S₁, p1, q1⟩ := H (TubeGood α (1/(m:ℝ)^5)) ε₀ (1/(m:ℝ)^9)
    (fun {Ω} _ {P} _ {ε τ} hm he => hlik hm he) (ext f) _ hD n T hT hnT (prim (ext f) (u n)) t
    (m^8) (h01 hu).1 ht ht2 (by rw [hend]; exact (h01 hv).2) hnt1 hs0 (m^3) (m^3) hA (by positivity)
  obtain ⟨S₂, p2, q2⟩ := H (RobustGood β₀ (1/(m:ℝ)^5)) ε₁ (1/(m:ℝ)^9)
    (fun {Ω} _ {P} _ {ε τ} hm he => hrob β₀ hβ₀ le_rfl hm he) (ext f) _ hD n T hT hnT
    (prim (ext f) (u n)) t (m^8) (h01 hu).1 ht ht2 (by rw [hend]; exact (h01 hv).2) hnt1 hs1
    (m^3) (m^3) hA (by positivity)
  rw [hlaw] at p1 p2
  have hp : C*((m^8:ℕ):ℝ)*(1/(m:ℝ)^9 + 1/(((m:ℝ)^3)^2*(m:ℝ)^3)) ≤ ϑ/2 := by
    calc _ = 4*C/m/2 := by push_cast; field_simp; ring
      _ ≤ _ := by linarith
  let S₀ := {X : Fin n → ℝ | ¬ ((∀ i, X i ≠ u n) ∧ ∀ i, X i ≠ v n)}
  have p0 : (iidLaw (densLaw f) n).real S₀ = 0 := by
    have h1 : ∀ᵐ X ∂iidLaw (densLaw f) n, X ∉ S₀ := by
      rw [← hlaw]
      filter_upwards [ae_ne hD n (u n), ae_ne hD n (v n)] with X h1 h2
      exact not_not.mpr ⟨h1, h2⟩
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr h1, ENNReal.toReal_zero]
  let S := S₀ ∪ (S₁ ∪ S₂)
  refine ⟨(toMeasurable (iidLaw (densLaw f) n) S)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_compl, measureReal_def, measure_toMeasurable, ← measureReal_def]
    have h1 := measureReal_union_le (μ := iidLaw (densLaw f) n) S₀ (S₁ ∪ S₂)
    have h2 := measureReal_union_le (μ := iidLaw (densLaw f) n) S₁ S₂
    change (iidLaw (densLaw f) n).real (S₀ ∪ (S₁ ∪ S₂)) ≤ ϑ
    linarith
  intro X hX B hB hcost
  have hXS : X ∉ S := fun h1 => hX (subset_toMeasurable _ _ h1)
  simp only [S, mem_union, not_or] at hXS
  obtain ⟨x0, x1, x2⟩ := hXS
  obtain ⟨xu, xv⟩ := not_not.mp x0
  obtain ⟨hr, hpos, y1⟩ := q1 X x1
  obtain ⟨-, -, y2⟩ := q2 X x2
  have hen := window_energy h (hs.low n) huv (hs.high n) hT hnT hB (fun x hx =>
    (n5 x hx).trans (by gcongr; exact min_le_left _ _)) hcost
  rw [← hend] at hen
  have hFu : 0 < ext f (u n) := by rw [ext_eq hu]; exact hfu
  have hFv : 0 < ext f (v n) := by rw [ext_eq hv]; exact h.pos hv
  have hsize := cells_size (N := N n) (by linarith : 0 ≤ C) hΛ hL.le hm0 n1
  have hsize' : √(n*t)*(((m^8:ℕ):ℝ)*(1/(m:ℝ)^5) + C*(m:ℝ)^3*(2*Λ) + (m:ℝ)^3) ≤ ϑ/3*√(N n) := by
    have e : (n:ℝ)*t = n*I n/m^8 := by unfold t; ring
    rw [e]; push_cast
    exact hsize.trans (by gcongr)
  constructor
  · let w := b n*(√(N n)/T)
    have hTt : √(n*t) = T*√(T*t) := by
      rw [hnT, show T^3*t = T^2*(T*t) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT.le]
    have hw : w = α*√(T*t) := by
      have h1 : √(n*I n/N n/m^8) = √(n*t)/√(N n) := by
        rw [← Real.sqrt_div' _ hN.le]; congr 1; unfold t; ring
      have hsN : √(N n) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
      simp only [w, b]
      rw [h1, hTt]; field_simp
    have hw0 : 0 < w := by
      have := Real.sqrt_pos.mpr hN
      positivity
    have hwT : 1/T ≤ w := by
      rw [div_le_iff₀ hT, hw]; rw [hTt] at hsα; linarith
    have h1 := y1 B hB _ hen w hwT (excessOn w T (ext f) X B univ)
      (fun p q r hp hq => excessOn_add hD hw0 T X B MeasurableSet.univ hp hq)
      (excessOn_le hD hw0 T X B univ) (1/(m:ℝ)^5) (by positivity) (fun p hp0 hp1 he hG => by
        rw [excessOn, inter_univ]
        refine cell_tube hD hr hpos hw0 hT hnT hB hp0 ht hp1 hnt1 he ?_
        rwa [hw, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'])
    rw [excessOn, inter_univ, hend, ← ups_interval hD hFu hFv xu Ioo_subset_Ico_self
      Ico_subset_Icc_self xv, tube_units hD b1 hT hnT hN (hs.low n) huv.le (hs.high n) hFu hFv]
      at h1
    have h2 := h1.trans hsize'
    have h3 := tube_change (c := √(N n)) h.cont ha b1 huv.le hfu
      ((min_le_left _ _).trans (by norm_num)) n5 b2 X B
    have h4 : (∫ x in (u n)..(v n), tri (b n) (gap X B x/√(N n))*ext f x) =
        ∫ x in (u n)..(v n), tri (b n) (gap X B x/√(N n))*f x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le huv.le] at hx
      simp only [ext_eq (hs.sub n hx)]
    rw [h4] at h2
    set J := ∫ x in (u n)..(v n), tri (b n) (gap X B x/√(N n))*f x
    set J' := ∫ x in (u n)..(v n), tri a (gap X B x/√(N n))
    set y : ℝ := (ups X B (Ico (u n) (v n)) : ℝ)
    have hsN : 0 < √(N n) := Real.sqrt_pos.mpr hN
    have hNN : √(N n)*√(N n) = n*f (u n)*unitLen f g n (u n) := Real.mul_self_sqrt hN.le
    have e : y/√(N n) - J'/unitLen f g n (u n) =
        (y - n/√(N n)*J)/√(N n) + (J/f (u n) - J')/unitLen f g n (u n) := by
      have h5 : n/√(N n)*J/√(N n) = J/f (u n)/unitLen f g n (u n) := by
        rw [div_mul_eq_mul_div, div_div, hNN]; field_simp
      rw [sub_div, sub_div, h5]; ring
    change |y/√(N n) - J'/unitLen f g n (u n)| ≤ ϑ
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hsN, abs_of_pos hℓ]
    have h6 : |y - n/√(N n)*J|/√(N n) ≤ ϑ/3 := (div_le_iff₀ hsN).mpr h2
    have h7 : |J/f (u n) - J'|/unitLen f g n (u n) ≤ 2*ϑ/3 := by
      rw [div_le_iff₀ hℓ]
      have h8 : min (1/2) (ϑ*a/(6*L))/a ≤ ϑ/(6*L) := by
        rw [div_le_iff₀ ha]
        exact (min_le_right _ _).trans (le_of_eq (by ring))
      calc _ ≤ _ := h3
        _ ≤ (2*(ϑ/(12*L)) + ϑ/(6*L))*(2*L*unitLen f g n (u n)) := by
            have := sub_pos.mpr huv
            gcongr
        _ = _ := by field_simp; ring
    linarith
  · have h1 := y2 B hB _ hen (1/T) le_rfl (fun S => weakUps β₀ X B (prim (ext f) ⁻¹' S))
      (fun p q r h1 h2 => by
        rw [← Ioc_union_Ioc_eq_Ioc h1 h2, preimage_union]
        exact_mod_cast weakUps_union β₀ X B _ _)
      (fun S => (Nat.cast_le.mpr (weakUps_le β₀ X B _)).trans (le_max_left _ _))
      (1/(m:ℝ)^5) (by positivity)
      (fun p _ _ he hG => cell_robust hD hr hpos hT hnT hB ht hnt1 hβ₀ he hG)
    rw [hend] at h1
    refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (Set.toFinite _)))
      (h1.trans (hsize'.trans ?_))
    · rintro i ⟨h2, h3⟩
      exact ⟨(prim_mem_Ioc hD hFu hFv _).mpr ⟨h2.1.lt_of_ne (xu i).symm, h2.2.le⟩, h3⟩
    · have := Real.sqrt_nonneg (N n)
      change ϑ/3*√(N n) ≤ ϑ*√(N n)
      gcongr; linarith

end OracleCount.CLT
