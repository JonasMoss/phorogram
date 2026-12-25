module

public import TameBins.LongMain
public import TameBins.GapWindow
import Mathlib.Tactic

/-!
# Best histograms have no long bins in a curved window

`short_likely`: with a probability that tends to one, all best cores have a knot in every interval of
length `n^(-3/10)` that starts in a compact window inside a curved piece. This is `Long.noLongBin` for
the intervals of a grid.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Base
open FreeCuts (Knot)
open Gap (IsBest curved_deriv curved_cont)
open OracleCount.LineCount (LWHP)

variable {f : ℝ → ℝ} {D : Set ℝ} {a b u w : ℝ} {n : ℕ}

/-- `n^(1/10)`. -/
def ten (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 10 : ℝ)

theorem ten_pow (n : ℕ) : ten n ^ 10 = n := by
  rw [ten, ← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num

theorem ten_atTop : Tendsto ten atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop

theorem ten_sqrt (n : ℕ) : √(n : ℝ) = ten n ^ 5 := by
  have h0 : 0 ≤ ten n := by unfold ten; positivity
  rw [← ten_pow n, show ten n ^ 10 = (ten n ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- The length of the bins, `n^(-3/10)`. -/
def len (n : ℕ) : ℝ := (ten n ^ 3)⁻¹

theorem len_zero : Tendsto len atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num)).comp ten_atTop)

/-- A curved piece is a stretch, with fixed constants in a compact window. -/
theorem exists_stretch (h : Curved f a b) (hu : a < u) (huw : u < w) (hw : w < b) :
    ∃ φ s : ℝ, 0 < φ ∧ 0 < s ∧ ∀ α β, u ≤ α → α < β → β ≤ w → Long.Stretch f α β φ s := by
  have sub : Icc u w ⊆ Ioo a b := fun x hx => ⟨hu.trans_le hx.1, hx.2.trans_lt hw⟩
  have hne : (Icc u w).Nonempty := nonempty_Icc.2 huw.le
  obtain ⟨d1, d2, -, d4, -⟩ := curved_deriv h
  have hc := (curved_cont h).mono sub
  have hd : ContinuousOn (deriv f) (Icc u w) := fun x hx =>
    (d2 x (sub hx)).continuousAt.continuousWithinAt
  obtain ⟨x₁, h1, h1'⟩ := isCompact_Icc.exists_isMaxOn hne hc
  obtain ⟨x₂, h2, h2'⟩ := isCompact_Icc.exists_isMinOn hne hd.abs
  refine ⟨f x₁, |deriv f x₂|, h.pos _ (sub h1), abs_pos.2 (h.slope _ (sub h2)),
    fun α β hα hαβ hβ => ?_⟩
  have sub' : Icc α β ⊆ Icc u w := Icc_subset_Icc hα hβ
  have hi : interior (Icc α β) ⊆ Icc u w := interior_subset.trans sub'
  have hdiff : DifferentiableOn ℝ f (interior (Icc α β)) := fun x hx =>
    (d1 x (sub (hi hx))).differentiableAt.differentiableWithinAt
  refine ⟨hαβ, abs_pos.2 (h.slope _ (sub h2)), fun x hx => h1' (sub' hx), ?_⟩
  have low {x : ℝ} (hx : x ∈ Icc u w) : |deriv f x₂| ≤ |deriv f x| := h2' hx
  refine d4.imp (fun d4 x hx y hy hxy => ?_) fun d4 x hx y hy hxy => ?_
  · refine (convex_Icc α β).mul_sub_le_image_sub_of_le_deriv (hc.mono sub') hdiff (fun z hz => ?_)
      x hx y hy hxy
    have := low (hi hz)
    rwa [abs_of_pos (d4 z (sub (hi hz)))] at this
  · have := (convex_Icc α β).image_sub_le_mul_sub_of_deriv_le (C := -|deriv f x₂|)
      (hc.mono sub') hdiff (fun z hz => by
        have := low (hi hz)
        rw [abs_of_neg (d4 z (sub (hi hz)))] at this
        linarith) x hx y hy hxy
    linarith

/-- **No long bins in a window.** -/
theorem short_likely (hf : Density f) (hD : IsDomain f D) (h : Curved f a b) (hu : a < u)
    (huw : u < w) (hw : w < b) : LWHP f fun n X => ∀ s, IsBest f D X s → ∀ y ∈ Icc u w,
      ∃ z ∈ s, z.1 ∈ Ioo y (y + len n) := by
  obtain ⟨C, c, hC, hc, H⟩ := Long.noLongBin
  set w' := (w + b) / 2 with hw'
  obtain ⟨φ, s, hφ, hs, hst⟩ := exists_stretch h hu (w := w') (by linarith) (by linarith)
  set A := 2 * (w - u) + 2 with hA
  have A0 : 0 < A := by linarith
  set κ := c * (s ^ 2 / (8 * φ)) with hκ
  have κ0 : 0 < κ := by positivity
  set g : ℕ → ℝ := fun n => A * (C * (1 + 2 / φ)) * (ten n ^ 6 * Real.exp (-(κ * ten n))) with hg
  have g0 : Tendsto g atTop (𝓝 0) := by
    have k1 : Tendsto (fun x : ℝ => x ^ 6 * Real.exp (-(κ * x))) atTop (𝓝 0) := by
      have k2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp
        (tendsto_id.const_mul_atTop κ0)
      have k3 := k2.const_mul (κ ^ 6)⁻¹
      rw [mul_zero] at k3
      refine k3.congr fun x => ?_
      simp only [Function.comp, id]
      field_simp
    simpa using (k1.comp ten_atTop).const_mul (A * (C * (1 + 2 / φ)))
  have g1 : Tendsto (fun n => ENNReal.ofReal (g n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal g0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g1 (.of_forall fun _ => zero_le) ?_
  filter_upwards [ten_atTop.eventually_ge_atTop 1,
    len_zero.eventually_lt_const (show 0 < w' - w by linarith)] with n hx hl
  set x := ten n with hxd
  have x0 : 0 < x := by linarith
  set l := len n / 2 with hld
  have l0 : 0 < l := by rw [hld, len, ← hxd]; positivity
  have hlx : l = 1 / (2 * x ^ 3) := by rw [hld, len, ← hxd]; field_simp
  set M := ⌈(w - u) / l⌉₊ with hM
  have hMl : (M : ℝ) * l ≤ w - u + l := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ (w - u) / l by
      exact div_nonneg (by linarith) l0.le)).le
    calc (M : ℝ) * l ≤ ((w - u) / l + 1) * l := by gcongr
      _ = _ := by field_simp
  have hstr (i : ℕ) (hi : i ≤ M) : Long.Stretch f (u + i * l) (u + i * l + l) φ s := by
    have : (i : ℝ) * l ≤ M * l := by gcongr
    exact hst _ _ (by have : 0 ≤ (i : ℝ) * l := by positivity
                      linarith) (by linarith) (by linarith)
  choose! Bad m1 m2 m3 using fun i (hi : i ≤ M) => H f _ _ φ s hf (hstr i hi) n
  have hsub : {X : Fin n → ℝ | ¬ ∀ s, IsBest f D X s → ∀ y ∈ Icc u w,
      ∃ z ∈ s, z.1 ∈ Ioo y (y + len n)} ⊆ ⋃ i ∈ Finset.range (M + 1), Bad i := by
    intro X hX
    by_contra hno
    simp only [mem_iUnion, not_exists, Finset.mem_range] at hno
    refine hX fun t ht y hy => ?_
    set i := ⌈(y - u) / l⌉₊
    have i1 : y - u ≤ i * l := (div_le_iff₀ l0).1 (Nat.le_ceil _)
    have i2 : (i : ℝ) * l < y - u + l := by
      have := Nat.ceil_lt_add_one (show 0 ≤ (y - u) / l from div_nonneg (by linarith [hy.1]) l0.le)
      calc (i : ℝ) * l < ((y - u) / l + 1) * l := by gcongr
        _ = _ := by field_simp
    have i3 : i ≤ M := Nat.ceil_mono (by gcongr; exact hy.2)
    have k := hstr i i3
    have hroom : 0 < Long.room (u + i * l) (u + i * l + l) s := by
      unfold Long.room; rw [add_sub_cancel_left]; positivity
    obtain ⟨z, hz, z1, z2⟩ := (m3 i i3 X (hno i (by omega))).best hroom hD.interval
      (k.subset hf hD) ht
    exact ⟨z, hz, by linarith, by rw [hld] at i2 z2; linarith⟩
  have one (i : ℕ) (hi : i ≤ M) : samples f n (Bad i) ≤
      ENNReal.ofReal (C * (1 + 2 / φ) * x ^ 3 * Real.exp (-(κ * x))) := by
    refine (m2 i hi).trans (ENNReal.ofReal_le_ofReal ?_)
    have k1 : Long.cube n (u + i * l) (u + i * l + l) φ s = s ^ 2 / (8 * φ) * x := by
      rw [Long.cube, add_sub_cancel_left, hlx, ← ten_pow n, ← hxd]; field_simp; ring
    have k2 : 1 / (φ * (u + i * l + l - (u + i * l))) = 2 / φ * x ^ 3 := by
      rw [add_sub_cancel_left, hlx]; field_simp
    have k3 : Real.posLog (2 / φ * x ^ 3) ≤ 2 / φ * x ^ 3 :=
      max_le (by positivity) (Real.log_le_self (by positivity))
    have k4 : 1 ≤ x ^ 3 := one_le_pow₀ hx
    rw [k1, k2, hκ, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc C * (1 + Real.posLog (2 / φ * x ^ 3)) ≤ C * (x ^ 3 + 2 / φ * x ^ 3) := by gcongr
      _ = _ := by ring
  change samples f n _ ≤ _
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑ i ∈ Finset.range (M + 1), samples f n (Bad i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range (M + 1),
        ENNReal.ofReal (C * (1 + 2 / φ) * x ^ 3 * Real.exp (-(κ * x))) :=
      Finset.sum_le_sum fun i hi => one i (by have := Finset.mem_range.1 hi; omega)
    _ = ENNReal.ofReal ((M + 1 : ℕ) * (C * (1 + 2 / φ) * x ^ 3 * Real.exp (-(κ * x)))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, 
        ENNReal.ofReal_mul (p := ((M + 1 : ℕ) : ℝ)) (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (g n) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have k1 : ((M + 1 : ℕ) : ℝ) ≤ A * x ^ 3 := by
        have : (M : ℝ) ≤ (w - u) * (2 * x ^ 3) + 1 := by
          have h3 : (M : ℝ) = M * l * (2 * x ^ 3) := by rw [hlx]; field_simp
          have h4 : l * (2 * x ^ 3) = 1 := by rw [hlx]; field_simp
          rw [h3]
          calc _ ≤ (w - u + l) * (2 * x ^ 3) := by gcongr
            _ = _ := by rw [add_mul, h4]
        have k4 : 1 ≤ x ^ 3 := one_le_pow₀ hx
        push_cast
        rw [hA]; nlinarith
      calc _ ≤ A * x ^ 3 * (C * (1 + 2 / φ) * x ^ 3 * Real.exp (-(κ * x))) := by gcongr
        _ = _ := by simp only [hg]; ring

end TameBins.Base
