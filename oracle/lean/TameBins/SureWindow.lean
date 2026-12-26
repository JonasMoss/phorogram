module

public import TameBins.SureBlocks
public import TameBins.SureChord
public import TameBins.SureRest
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# The blocks of a window, and the flat intervals

A window with `f' ≠ 0` is cut into about `n ^ (1/12)` blocks of equal length. Each block is a zone with
at least `n ^ (1/24)` units, and the sizes of the blocks have the sum `A n ^ (2/3)`: `window_blocks`.
A flat interval meets few bins: `flat_few`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open Zone (IsZone units unit logs unit_pos unit_cube units_eight)

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ}

theorem scal_eq (n : ℕ) : scal n ^ 3 = (n : ℝ) ^ 2 := by
  rw [scal, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

theorem root_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- The size of an envelope, in the form that shows the density of the bins. -/
theorem esize_le' (hn : 0 < n) {φ S a b : ℝ} (hφ : 0 < φ) (hS : 0 < S) (hab : a < b) :
    esize n φ S a b ≤ √(n * φ * (b - a)) + (φ * S) ^ (1 / 3 : ℝ) * (b - a) * scal n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < b - a := sub_pos.2 hab
  have e1 := root_cube (show 0 ≤ n * φ * (b - a) by positivity)
  have e2 := root_cube (show 0 ≤ S * (b - a) / φ by positivity)
  have h := esize_le hn hφ hS hab (x := (n * φ * (b - a)) ^ (1 / 3 : ℝ))
    (y := (S * (b - a) / φ) ^ (1 / 3 : ℝ)) (by positivity) (by positivity) e1.symm (by
      rw [e2]; field_simp)
  rw [e1] at h
  refine h.trans (add_le_add_right (le_of_eq ?_) _)
  refine (pow_left_inj₀ (by positivity) (mul_nonneg (by positivity) (scal_pos hn).le)
    three_ne_zero).1 ?_
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, e1, e2, scal_eq,
    root_cube (by positivity)]
  field_simp

/-- The number of blocks, and what holds for blocks of this length. -/
theorem block_orders {φ₀ φ₁ s₀ s₁ w δ : ℝ} (hφ₀ : 0 < φ₀) (hφ : φ₀ ≤ φ₁) (hs₀ : 0 < s₀)
    (hs : s₀ ≤ s₁) (hw : 0 < w) (hδ : 0 < δ) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧
      w / m < δ ∧ φ₁ * (w / m) ≤ 1 / 2 ∧ ∀ φ s a b : ℝ, φ₀ ≤ φ → φ ≤ φ₁ → s₀ ≤ s → s ≤ s₁ →
        b - a = w / m → (n : ℝ) ^ (1 / 24 : ℝ) ≤ units n φ s a b ∧ logs n φ s ≤ n ∧
          esize n φ (8 * s) a b ≤ (n : ℝ) ^ (-(1 / 24) : ℝ) * scal n ∧
          esize n φ (8 * s) a b ≤ A / m * scal n := by
  have hφ1 : 0 < φ₁ := hφ₀.trans_le hφ
  have hs1 : 0 < s₁ := hs₀.trans_le hs
  set A := 1 + (φ₁ * (8 * s₁)) ^ (1 / 3 : ℝ) * w with hA
  have hA0 : 0 < A := by positivity
  set δ' := min (δ / 2) (1 / (2 * φ₁))
  have hδ' : 0 < δ' := by positivity
  set B := 1 / (φ₀ * (φ₀ / s₁ ^ 2) ^ (1 / 3 : ℝ)) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨A, hA0, ?_⟩
  have ev {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) : ∀ᶠ n : ℕ in atTop, P n :=
    tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [ev (rpow_dom (show (0 : ℝ) < 1 / 12 by norm_num) w hδ'),
    ev (rpow_dom (show (3 / 8 : ℝ) < 1 by norm_num) (8 * φ₁ / (s₀ ^ 2 * w ^ 3)) one_pos),
    ev (rpow_dom (show (13 / 12 : ℝ) < 4 / 3 by norm_num) (2 * φ₁ * w) one_pos),
    ev (rpow_dom (show (0 : ℝ) < 1 / 24 by norm_num) A one_pos),
    ev (rpow_dom (show (1 / 3 : ℝ) < 1 by norm_num) B (show (0 : ℝ) < 1 / 2 by norm_num)),
    eventually_ge_atTop 2] with n h1 h2 h3 h4 h5 hn2
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  rw [Real.rpow_zero, mul_one] at h1 h4
  rw [one_mul] at h2 h3 h4
  rw [Real.rpow_one] at h2 h5
  set t := (n : ℝ) ^ (1 / 12 : ℝ) with ht
  have t1 : 1 ≤ t := Real.one_le_rpow (by linarith) (by norm_num)
  have k1 := Nat.le_ceil t
  have k2 := Nat.ceil_lt_add_one (show 0 ≤ t by linarith)
  set m := ⌈t⌉₊
  have hm : 0 < m := Nat.ceil_pos.2 (by linarith)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2 : (m : ℝ) ≤ 2 * t := by linarith
  have w1 : w / m ≤ δ' := by
    rw [div_le_iff₀ hm']; exact h1.trans (by gcongr)
  have hT := scal_pos hn
  refine ⟨m, hm, by linarith [w1.trans (min_le_left _ _)], ?_, fun φ s a b f1 f2 g1 g2 hab => ?_⟩
  · have := w1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have φ0 : 0 < φ := hφ₀.trans_le f1
  have s0 : 0 < s := hs₀.trans_le g1
  have hU := unit_pos hn φ0 s0
  have hU3 : unit n φ s ^ 3 = φ / (n * s ^ 2) := by
    rw [eq_div_iff (by positivity)]; linarith [unit_cube hn φ0 s0]
  have hlt : a < b := by have : 0 < w / m := by positivity
                         linarith
  have main : esize n φ (8 * s) a b ≤ A / m * scal n := by
    refine (esize_le' hn φ0 (by positivity) hlt).trans ?_
    rw [hab]
    have q1 : √(n * φ * (w / m)) ≤ 1 / m * scal n := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have e1 : scal n ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [scal, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
      have e2 : (n : ℝ) ^ (13 / 12 : ℝ) = n * t := by
        rw [ht, ← Real.rpow_one_add' hn'.le (by norm_num)]; norm_num
      have e3 : (m : ℝ) * (n * φ * w) ≤ scal n ^ 2 := by
        rw [e1]
        calc _ ≤ 2 * t * (n * φ₁ * w) := by gcongr
          _ = 2 * φ₁ * w * (n * t) := by ring
          _ ≤ _ := by rw [← e2]; exact h3
      rw [mul_pow, div_pow, one_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      calc _ = (m : ℝ) * (n * φ * w) := by field_simp
        _ ≤ _ := e3
    have q2 : (φ * (8 * s)) ^ (1 / 3 : ℝ) * (w / m) * scal n ≤
        (φ₁ * (8 * s₁)) ^ (1 / 3 : ℝ) * (w / m) * scal n := by gcongr
    refine (add_le_add q1 q2).trans (le_of_eq ?_)
    rw [hA]; ring
  refine ⟨?_, ?_, main.trans ?_, main⟩
  · rw [units, hab, le_div_iff₀ hU]
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rw [mul_pow, hU3, div_pow]
    have e1 : ((n : ℝ) ^ (1 / 24 : ℝ)) ^ 3 = (n : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    have e2 : t ^ 3 = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    have e3 : (n : ℝ) ^ (3 / 8 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn']; norm_num
    rw [e1]
    have e4 : (m : ℝ) ^ 3 ≤ 8 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← e2]; calc _ ≤ (2 * t) ^ 3 := by gcongr
        _ = _ := by ring
    rw [e3, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) * φ₁ * (8 * (n : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ = 8 * φ₁ * ((n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ n * (s₀ ^ 2 * w ^ 3) := h2
      _ ≤ n * (s ^ 2 * w ^ 3) := by gcongr
      _ = _ := by ring
  · have e1 : 1 / (φ * unit n φ s) ≤ B * (n : ℝ) ^ (1 / 3 : ℝ) := by
      have e2 : (φ₀ / s₁ ^ 2) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) ≤ unit n φ s := by
        rw [← Real.div_rpow (by positivity) hn'.le]
        change _ ≤ (φ / (n * s ^ 2)) ^ (1 / 3 : ℝ)
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        rw [div_div]
        gcongr ?_ / ?_
        rw [mul_comm]; gcongr
      have p : 0 < (φ₀ / s₁ ^ 2) ^ (1 / 3 : ℝ) := by positivity
      have p' : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
      calc _ ≤ 1 / (φ₀ * ((φ₀ / s₁ ^ 2) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ))) := by gcongr
        _ = _ := by rw [hB]; field_simp
    have e3 : 0 ≤ 1 / (φ * unit n φ s) := by positivity
    have e4 : Real.posLog (1 / (φ * unit n φ s)) ≤ 1 / (φ * unit n φ s) :=
      max_le e3 (Real.log_le_self e3)
    rw [logs]; linarith
  · rw [Real.rpow_neg hn'.le]
    refine mul_le_mul_of_nonneg_right ?_ hT.le
    have p : 0 < (n : ℝ) ^ (1 / 24 : ℝ) := by positivity
    have e : t = (n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) := by
      rw [ht, ← Real.rpow_add hn']; norm_num
    rw [div_le_iff₀ hm', ← div_eq_inv_mul, le_div_iff₀ p]
    calc _ ≤ (n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) := by gcongr
      _ ≤ m := by rw [← e]; exact k1

/-- A short interval inside a window is a zone. -/
theorem short_zone {a b lo d : ℝ} (hab : a < b) (hlo : 0 < lo) (hd : 0 < d)
    (hc : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b)) (h1 : lo ≤ f a)
    (h2 : d ≤ |deriv f a|) (h3 : ∀ x ∈ Icc a b, |f x - f a| ≤ lo / 2)
    (h4 : ∀ x ∈ Icc a b, |deriv f x - deriv f a| ≤ d / 2) :
    IsZone f (2 * f a) (|deriv f a| / 2) a b := by
  have hs : 0 < |deriv f a| / 2 := by linarith
  refine ⟨hab, hs, fun x hx => by linarith [(abs_le.1 (h3 x hx)).1],
    fun x hx => by linarith [(abs_le.1 (h3 x hx)).2], ?_⟩
  have hdiff' : DifferentiableOn ℝ f (interior (Icc a b)) := by rwa [interior_Icc]
  rcases abs_cases (deriv f a) with ⟨e, -⟩ | ⟨e, -⟩
  · left
    rw [e] at h2 ⊢
    refine fun x hx y hy hxy => ⟨(convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hc hdiff'
      (fun z hz => ?_) x hx y hy hxy, (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hc hdiff'
      (fun z hz => ?_) x hx y hy hxy⟩ <;>
    · have := abs_le.1 (h4 z (interior_subset hz)); linarith [this.1, this.2]
  · right
    rw [e] at h2 ⊢
    refine fun x hx y hy hxy => ?_
    have k1 := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (C := 8 * (deriv f a / 2)) hc hdiff'
      (fun z hz => by have := abs_le.1 (h4 z (interior_subset hz)); linarith [this.1, this.2])
      x hx y hy hxy
    have k2 := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le (C := deriv f a / 2) hc hdiff'
      (fun z hz => by have := abs_le.1 (h4 z (interior_subset hz)); linarith [this.1, this.2])
      x hx y hy hxy
    constructor <;> linarith

/-- **The blocks of a window.** -/
theorem window_blocks (hf : Density f) {u w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ)
    (hs : ContDiffOn ℝ 1 f (Ioo (u - ρ) (u + w + ρ)))
    (hp : ∀ x ∈ Ioo (u - ρ) (u + w + ρ), 0 < f x ∧ deriv f x ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ ∃ φ s : ℕ → ℝ,
      (∀ j < m, Blk f n (1 / 24) (φ j) (s j) (u + j * (w / m)) (u + j * (w / m) + w / m) ∧
        esize n (φ j) (8 * s j) (u + j * (w / m)) (u + j * (w / m) + w / m) ≤
          (n : ℝ) ^ (-(1 / 24) : ℝ) * scal n) ∧
      ∑ j ∈ Finset.range m, esize n (φ j) (8 * s j) (u + j * (w / m)) (u + j * (w / m) + w / m) ≤
        A * scal n := by
  set J := Icc u (u + w) with hJ
  have hsub : J ⊆ Ioo (u - ρ) (u + w + ρ) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hJc : IsCompact J := isCompact_Icc
  have hJn : J.Nonempty := ⟨u, le_rfl, by linarith⟩
  have c1 : ContinuousOn f J := hs.continuousOn.mono hsub
  have c2 : ContinuousOn (deriv f) J :=
    (hs.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub
  obtain ⟨x₀, m0, i0⟩ := hJc.exists_isMinOn hJn c1
  obtain ⟨x₁, m1, i1⟩ := hJc.exists_isMaxOn hJn c1
  obtain ⟨x₂, m2, i2⟩ := hJc.exists_isMinOn hJn c2.abs
  obtain ⟨x₃, m3, i3⟩ := hJc.exists_isMaxOn hJn c2.abs
  have lo0 := (hp x₀ (hsub m0)).1
  have d0 := abs_pos.2 (hp x₂ (hsub m2)).2
  obtain ⟨δ₁, hδ₁, e1⟩ := Metric.uniformContinuousOn_iff_le.1
    (hJc.uniformContinuousOn_of_continuous c1) (f x₀ / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, e2⟩ := Metric.uniformContinuousOn_iff_le.1
    (hJc.uniformContinuousOn_of_continuous c2) (|deriv f x₂| / 2) (by positivity)
  obtain ⟨A, hA, h⟩ := block_orders (φ₀ := 2 * f x₀) (φ₁ := 2 * f x₁) (s₀ := |deriv f x₂| / 2)
    (s₁ := |deriv f x₃| / 2) (w := w) (δ := min δ₁ δ₂) (by positivity)
    (by linarith [isMinOn_iff.1 i0 x₁ m1]) (by positivity) (by linarith [isMinOn_iff.1 i2 x₃ m3]) hw
    (lt_min hδ₁ hδ₂)
  refine ⟨A, hA, h.mono fun n ⟨m, hm, o1, o2, o3⟩ => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : 0 < w / m := by positivity
  have hsubj {j : ℕ} (hj : j < m) : Icc (u + j * (w / m)) (u + j * (w / m) + w / m) ⊆ J := by
    have h0 : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hj
    have h3 := mul_le_mul_of_nonneg_right h0 hl.le
    rw [mul_div_cancel₀ _ hm'.ne'] at h3
    exact Icc_subset_Icc (le_add_of_nonneg_right (by positivity)) (by linarith)
  have hj {j : ℕ} (hj : j < m) : (Blk f n (1 / 24) (2 * f (u + j * (w / m)))
      (|deriv f (u + j * (w / m))| / 2) (u + j * (w / m)) (u + j * (w / m) + w / m) ∧
      esize n (2 * f (u + j * (w / m))) (8 * (|deriv f (u + j * (w / m))| / 2)) (u + j * (w / m))
        (u + j * (w / m) + w / m) ≤ (n : ℝ) ^ (-(1 / 24) : ℝ) * scal n) ∧
      esize n (2 * f (u + j * (w / m))) (8 * (|deriv f (u + j * (w / m))| / 2)) (u + j * (w / m))
        (u + j * (w / m) + w / m) ≤ A / m * scal n := by
    have hS := hsubj hj
    set a := u + j * (w / m)
    have ha : a ∈ Icc a (a + w / m) := ⟨le_rfl, by linarith⟩
    have hd {x : ℝ} (hx : x ∈ Icc a (a + w / m)) : Dist.dist x a ≤ w / m := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    have hZ : IsZone f (2 * f a) (|deriv f a| / 2) a (a + w / m) := by
      refine short_zone (by linarith) lo0 d0 (c1.mono hS)
        (((hs.differentiableOn one_ne_zero).mono hsub).mono (Ioo_subset_Icc_self.trans hS))
        (isMinOn_iff.1 i0 a (hS ha)) (isMinOn_iff.1 i2 a (hS ha)) (fun x hx => ?_) fun x hx => ?_
      · rw [← Real.dist_eq]
        exact e1 x (hS hx) a (hS ha) ((hd hx).trans (o1.le.trans (min_le_left _ _)))
      · rw [← Real.dist_eq]
        exact e2 x (hS hx) a (hS ha) ((hd hx).trans (o1.le.trans (min_le_right _ _)))
    obtain ⟨k1, k2, k3, k4⟩ := o3 (2 * f a) (|deriv f a| / 2) a (a + w / m)
      (by linarith [isMinOn_iff.1 i0 a (hS ha)]) (by linarith [isMaxOn_iff.1 i1 a (hS ha)])
      (by linarith [isMinOn_iff.1 i2 a (hS ha)]) (by linarith [isMaxOn_iff.1 i3 a (hS ha)])
      (by ring)
    refine ⟨⟨⟨hZ, ?_, k1, k2⟩, k3⟩, k4⟩
    refine (Few.law_le (m := 2 * f x₁) hf measurableSet_Icc subset_rfl fun x hx =>
      (hZ.top x hx).trans (by linarith [isMaxOn_iff.1 i1 a (hS ha)])).trans ?_
    rwa [Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left]
  refine ⟨m, hm, _, _, fun j h => (hj h).1, ?_⟩
  refine (Finset.sum_le_sum fun j h => (hj (Finset.mem_range.1 h)).2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

end TameBins.Sure
