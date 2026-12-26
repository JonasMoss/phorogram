module

public import TwoNormal.OuterZone
import TameBins.SureWindow
import Mathlib.Tactic

/-!
# The bins in a window, for all twins at once

`window_same`: a compact window inside of a curved piece of `h` is divided into finitely many zones
of `h`, which do not depend on `n`. In each of them the number of units tends to infinity, and the
error in `Tools.zone` is `o(n)`. So in the window the bins of all best cores of all twins of `h` are
one statistic of the data there, up to `η √n`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TwoNormal.Out
open TameBins
open TameBins.Zone (IsZone units unit fuzz)
open TameBins.Zone.Parts (Err obs)

variable {h : ℝ → ℝ} {K : ℕ} {J : Fin K → Set ℝ} {φ s a b u w C K₀ : ℝ}

theorem tendsto_unit (φ s : ℝ) : Tendsto (fun n : ℕ => unit n φ s) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => φ / s ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 := h1.rpow_const (p := (1 / 3 : ℝ)) (.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at h2
  refine h2.congr fun n => ?_
  simp only [Zone.unit]
  rw [div_div, mul_comm]

theorem tendsto_units (hφ : 0 < φ) (hs : 0 < s) (hab : a < b) :
    Tendsto (fun n : ℕ => units n φ s a b) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => unit n φ s) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_unit φ s, by
      filter_upwards [eventually_gt_atTop 0] with n hn using Zone.unit_pos hn hφ hs⟩
  simp only [units, div_eq_mul_inv]
  exact (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (sub_pos.2 hab)

/-- The error on a fixed zone is small. -/
theorem tendsto_fuzz (hφ : 0 < φ) (hs : 0 < s) (hab : a < b) :
    Tendsto (fun n : ℕ => fuzz n φ s a b) atTop (𝓝 0) := by
  set G : ℝ → ℝ := fun x => φ * (b - a) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) +
    φ * (b - a) ^ (1 / 4 : ℝ) * (2 / φ ^ (1 / 2 : ℝ)) * x ^ (1 / 4 : ℝ)
  have hG : Tendsto (fun n : ℕ => G (unit n φ s)) atTop (𝓝 0) := by
    have k : ContinuousAt G 0 := by
      have k1 := Real.continuousAt_rpow_const (0 : ℝ) (3 / 4 : ℝ) (.inr (by norm_num))
      have k2 := Real.continuousAt_rpow_const (0 : ℝ) (1 / 4 : ℝ) (.inr (by norm_num))
      exact (k1.const_mul _).add (k2.const_mul _)
    have k0 : G 0 = 0 := by simp [G]
    exact k0 ▸ k.tendsto.comp (tendsto_unit φ s)
  refine squeeze_zero' ?_ ?_ hG
  all_goals filter_upwards [eventually_gt_atTop 0] with n hn
  all_goals
    have hl := Zone.unit_pos hn hφ hs
    have hL := sub_pos.2 hab
    have hu : 0 < units n φ s a b := div_pos hL hl
    have hp := Real.posLog_nonneg (x := 1 / (φ * unit n φ s))
  · unfold fuzz; positivity
  · set x := unit n φ s
    have k1 : Real.posLog (1 / (φ * x)) ≤ 2 / φ ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ) := by
      have h1 := Real.log_le_rpow_div (x := 1 / (φ * x)) (by positivity) (ε := 1 / 2) (by norm_num)
      have h2 : (1 / (φ * x)) ^ (1 / 2 : ℝ) / (1 / 2) = 2 / φ ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ) := by
        rw [Real.div_rpow one_pos.le (by positivity), Real.one_rpow,
          Real.mul_rpow hφ.le hl.le]
        field_simp
      exact max_le (by positivity) (h2 ▸ h1)
    have e1 : x * ((b - a) / x) ^ (1 / 4 : ℝ) = (b - a) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by
      rw [Real.div_rpow hL.le hl.le]
      have : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
        rw [← Real.rpow_add hl]; norm_num
      rw [mul_div_assoc', div_eq_iff (by positivity)]
      linear_combination (-(b - a) ^ (1 / 4 : ℝ)) * this
    have e2 : x ^ (3 / 4 : ℝ) = x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hl]; norm_num
    calc fuzz n φ s a b = φ * (x * ((b - a) / x) ^ (1 / 4 : ℝ)) *
          (1 + Real.posLog (1 / (φ * x))) := by rw [fuzz, units]; ring
      _ ≤ φ * ((b - a) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) *
          (1 + 2 / φ ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ)) := by rw [e1]; gcongr
      _ = _ := by simp only [G]; rw [e2]; field_simp

/-- A window is divided into finitely many zones. -/
theorem window_zones (hc : Curved h a b) (ha : a < u) (hw : w < b) (huw : u < w) :
    ∃ m : ℕ, 0 < m ∧ (w - u) / m ≤ 1 / 4 ∧ ∃ φ s : ℕ → ℝ, ∀ i < m,
      IsZone h (φ i) (s i) (u + i * ((w - u) / m)) (u + (i + 1 : ℕ) * ((w - u) / m)) := by
  set I := Icc u w
  have hsub : I ⊆ Ioo a b := fun x hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hw⟩
  have hI : IsCompact I := isCompact_Icc
  have hn : I.Nonempty := ⟨u, le_rfl, huw.le⟩
  have hs : ContDiffOn ℝ 1 h (Ioo a b) := hc.smooth.of_le (by norm_num)
  have c1 : ContinuousOn h I := hs.continuousOn.mono hsub
  have c2 : ContinuousOn (deriv h) I :=
    (hs.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub
  obtain ⟨x₀, m0, i0⟩ := hI.exists_isMinOn hn c1
  obtain ⟨x₂, m2, i2⟩ := hI.exists_isMinOn hn c2.abs
  have lo0 := hc.pos x₀ (hsub m0)
  have d0 := abs_pos.2 (hc.slope x₂ (hsub m2))
  obtain ⟨δ₁, hδ₁, e1⟩ := Metric.uniformContinuousOn_iff_le.1
    (hI.uniformContinuousOn_of_continuous c1) (h x₀ / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, e2⟩ := Metric.uniformContinuousOn_iff_le.1
    (hI.uniformContinuousOn_of_continuous c2) (|deriv h x₂| / 2) (by positivity)
  have hδ : 0 < min (1 / 4) (min δ₁ δ₂) := by positivity
  have hL := sub_pos.2 huw
  obtain ⟨m, hm⟩ := exists_nat_gt ((w - u) / min (1 / 4) (min δ₁ δ₂))
  have hm' : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hle : (w - u) / m ≤ min (1 / 4) (min δ₁ δ₂) := by
    rw [div_lt_iff₀ hδ] at hm
    rw [div_le_iff₀ hm']; linarith
  have l1 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l2 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  set d := (w - u) / m
  have hd : 0 < d := by positivity
  have hmd : m * d = w - u := by simp only [d]; field_simp
  refine ⟨m, by exact_mod_cast hm', hle.trans (min_le_left _ _),
    fun i => 2 * h (u + i * d), fun i => |deriv h (u + i * d)| / 2, fun i hi => ?_⟩
  have e : u + (i + 1 : ℕ) * d = u + i * d + d := by push_cast; ring
  have hS : Icc (u + i * d) (u + (i + 1 : ℕ) * d) ⊆ I := by
    have h0 : ((i + 1 : ℕ) : ℝ) * d ≤ m * d := by gcongr; exact_mod_cast hi
    exact Icc_subset_Icc (le_add_of_nonneg_right (by positivity)) (by linarith)
  rw [e] at hS ⊢
  have hx₀ : u + i * d ∈ Icc (u + i * d) (u + i * d + d) := ⟨le_rfl, by linarith⟩
  have hdist {x : ℝ} (hx : x ∈ Icc (u + i * d) (u + i * d + d)) : Dist.dist x (u + i * d) ≤ d := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  refine Sure.short_zone (by linarith) lo0 d0 (c1.mono hS)
    (((hs.differentiableOn one_ne_zero).mono hsub).mono (Ioo_subset_Icc_self.trans hS))
    (isMinOn_iff.1 i0 _ (hS hx₀)) (isMinOn_iff.1 i2 _ (hS hx₀)) (fun x hx => ?_) fun x hx => ?_
  · rw [← Real.dist_eq]; exact e1 x (hS hx) _ (hS hx₀) ((hdist hx).trans l1)
  · rw [← Real.dist_eq]; exact e2 x (hS hx) _ (hS hx₀) ((hdist hx).trans l2)

theorem curved_mono {a' b' : ℝ} (hc : Curved h a b) (hs : Icc a' b' ⊆ Ioo a b) :
    Curved h a' b' := by
  replace hs := Ioo_subset_Icc_self.trans hs
  exact ⟨fun x hx => hc.pos x (hs hx), hc.smooth.mono hs, fun x hx => hc.slope x (hs hx),
    hc.convex.imp (·.subset hs (convex_Ioo _ _)) (·.subset hs (convex_Ioo _ _))⟩

/-- **A window.** -/
theorem window_same (hT : ∀ᶠ n : ℕ in atTop, Tools n C K₀) (hh : Density h) (hC : 0 < C)
    (h2 : ∀ x, h x ≤ 2) (hc : Curved h a b) (ha : a < u) (hw : w < b) (huw : u < w)
    (hJ : Icc u w ⊆ off J) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Same h J n (Icc u w) (η * √n) := by
  obtain ⟨m, hm, hd, φ, s, hZ⟩ := window_zones hc ha hw huw
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set d := (w - u) / m
  have hL := sub_pos.2 huw
  have hd0 : 0 < d := by positivity
  have hmd : m * d = w - u := by simp only [d]; field_simp
  set P : ℕ → ℝ := fun i => u + i * d
  have hP : StrictMono P := fun i j hij => by simp only [P]; gcongr
  have hPm : P m = w := by simp only [P]; linarith
  have hP0 : P 0 = u := by simp [P]
  have hsub (i) (hi : i < m) : Icc (P i) (P (i + 1)) ⊆ Icc u w :=
    Icc_subset_Icc (hP0 ▸ hP.monotone (Nat.zero_le i)) (hPm ▸ hP.monotone hi)
  have hin : Icc u w ⊆ Ioo a b := fun x hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hw⟩
  have hroot : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hη' : 0 < η / (2 * m) := by positivity
  have k1 : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range m, K₀ ≤ units n (φ i) (s i) (P i) (P (i + 1)) ∧
      fuzz n (φ i) (s i) (P i) (P (i + 1)) ≤ (η / (2 * m)) ^ 2 / C :=
    (Finset.eventually_all _).2 fun i hi => by
      have hZ := hZ i (Finset.mem_range.1 hi)
      exact ((tendsto_units hZ.pos hZ.slope_pos hZ.lt).eventually_ge_atTop K₀).and
        ((tendsto_fuzz hZ.pos hZ.slope_pos hZ.lt).eventually_le_const (by positivity))
  filter_upwards [hT, k1, hroot.eventually_ge_atTop (2 / (η / (2 * m)))] with n hT k1 k2
  rw [div_le_iff₀ hη'] at k2
  have cells : ∀ i ∈ Finset.range m,
      SameCell h J n (P i) (P (i + 1)) (η / (2 * m) * √n + 2) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    have hZ := hZ i hi'
    refine zone_twin hT hh hZ (curved_mono hc ((hsub i hi').trans hin))
      ((hsub i hi').trans hJ) ?_ (k1 i hi).1
      (by positivity) ?_
    · refine (Zone.Cell.law_le hZ.lt.le two_pos.le fun x _ => h2 x).trans ?_
      have : P (i + 1) - P i = d := by simp only [P]; push_cast; ring
      change 2 * (P (i + 1) - P i) ≤ _
      rw [this]; linarith
    · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have := (k1 i hi).2
      rw [le_div_iff₀ hC] at this
      gcongr
      rw [mul_comm]; exact this
  have hcov (g) (hg : Twin h J g) : ∀ᵐ X ∂samples g n, ∀ k, X k ∈ Icc u w →
      X k ∈ (∅ : Set ℝ) ∨ ∃ i ∈ Finset.range m, X k ∈ Ioo (P i) (P (i + 1)) := by
    refine ae_samples hg.density n (P := fun x => x ∈ Icc u w → x ∈ (∅ : Set ℝ) ∨
      ∃ i ∈ Finset.range m, x ∈ Ioo (P i) (P (i + 1))) ?_
    filter_upwards [compl_mem_ae_iff.2 ((countable_range P).measure_zero volume)] with x hx _ hxI
    have hq : 0 ≤ (x - u) / d := div_nonneg (sub_nonneg.2 hxI.1) hd0.le
    have k3 : P ⌊(x - u) / d⌋₊ ≤ x := by
      have := (le_div_iff₀ hd0).1 (Nat.floor_le hq)
      simp only [P]; linarith
    have k4 : x < P (⌊(x - u) / d⌋₊ + 1) := by
      have := (div_lt_iff₀ hd0).1 (Nat.lt_floor_add_one ((x - u) / d))
      simp only [P]; push_cast; linarith
    have k5 : P ⌊(x - u) / d⌋₊ < x := k3.lt_of_ne fun e => hx ⟨_, e⟩
    refine .inr ⟨_, Finset.mem_range.2 (hP.lt_iff_lt.1 (k5.trans_le ?_)), k5, k4⟩
    rw [hPm]; exact hxI.2
  have hdis : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≠ j →
      Disjoint (Ioo (P i) (P (i + 1))) (Ioo (P j) (P (j + 1))) :=
    fun i _ j _ hij => disjoint_left.2 fun x hx hx' => hij (by
      have q1 := hP.lt_iff_lt.1 (hx.1.trans hx'.2)
      have q2 := hP.lt_iff_lt.1 (hx'.1.trans hx.2)
      omega)
  obtain ⟨Y, y1, y2⟩ := sum_same (A := Icc u w) (V := ∅) (r₀ := 0) ordConnected_Icc
    (fun i hi => hsub i (Finset.mem_range.1 hi)) hdis
    (fun i _ => by positivity) le_rfl cells (fun g _ => by simpa [obs] using Err.zero) hcov
  refine ⟨Y, y1, fun g hg => (y2 g hg).imp fun E hE => ⟨hE.1.mono ?_, hE.2⟩⟩
  rw [zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc m * (η / (2 * m) * √n + 2) ≤ m * (η / (2 * m) * √n + √n * (η / (2 * m))) := by gcongr
    _ = _ := by field_simp; ring

end TwoNormal.Out
