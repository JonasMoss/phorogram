module

public import JumpRisk.Weights.Top
import Mathlib.Algebra.Order.Chebyshev

/-! # From the Hellinger distance to squared error

`exists_peak`: a density of bounded variation is at least 9/10 of its essential supremum on some
interval. `clip_pt`: after subtracting θ and clipping, squared error is at most a multiple of the
Hellinger distance. `bad_small`: the event where the cap is wrong does not matter. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.Weights
open GeneralPilot

variable {f : ℝ → ℝ} {θ c M : ℝ}

theorem exists_peak (s : Setup f θ c M) (hv : BoundedVariationOn f (Icc 0 1)) :
    ∃ m > 0, m ≤ M ∧ (∀ᵐ x ∂unitVol, f x ≤ m) ∧
      ∃ u v, u < v ∧ 0 ≤ u ∧ v ≤ 1 ∧ ∀ x ∈ Ioo u v, 9/10 * m ≤ f x := by
  set S : Set ℝ := {y | ∀ᵐ x ∂unitVol, f x ≤ y} with hS
  have low : ∀ y ∈ S, 1 ≤ y := fun y hy => by
    have := integral_mono_ae s.f_int (integrable_const y) hy
    simpa [s.mass] using this
  have hM : M ∈ S := ae_of_all _ s.le
  have hbd : BddBelow S := ⟨1, low⟩
  set m := sInf S
  have h1 : 1 ≤ m := le_csInf ⟨M, hM⟩ low
  have h2 : ∀ᵐ x ∂unitVol, f x ≤ m := by
    have h3 : ∀ k : ℕ, ∀ᵐ x ∂unitVol, f x ≤ m + 1 / ((k:ℝ) + 1) := fun k => by
      obtain ⟨y, hy, hlt⟩ := exists_lt_of_csInf_lt ⟨M, hM⟩
        (lt_add_of_pos_right m (by positivity : 0 < 1 / ((k:ℝ) + 1)))
      exact hy.mono fun x hx => hx.trans hlt.le
    filter_upwards [ae_all_iff.2 h3] with x hx
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add m
    rw [add_zero] at this
    exact ge_of_tendsto' this hx
  refine ⟨m, by linarith, csInf_le hbd hM, h2, ?_⟩
  have h4 : ¬ ∀ᵐ x ∂unitVol, f x ≤ 9/10 * m := fun h => by
    have := csInf_le hbd (show 9/10 * m ∈ S from h)
    have : m ≤ 9/10 * m := this
    linarith
  have h5 : ∀ᵐ x ∂unitVol, x ∈ Ioo (0:ℝ) 1 ∧ DifferentiableWithinAt ℝ f (Icc 0 1) x := by
    have a1 : ∀ᵐ x ∂unitVol, x ≠ 1 := ae_restrict_of_ae (by simp [ae_iff])
    have a2 := ae_restrict_of_ae (s := Ioc (0:ℝ) 1)
      hv.locallyBoundedVariationOn.ae_differentiableWithinAt_of_mem
    filter_upwards [unit_ae, a1, a2] with x p1 p2 p3
    exact ⟨⟨p1.1, lt_of_le_of_ne p1.2 p2⟩, p3 (Ioc_subset_Icc_self p1)⟩
  obtain ⟨x, hx, hx1, hd⟩ := (Filter.not_eventually.1 h4 |>.and_eventually h5).exists
  have hcont : ContinuousAt f x := hd.continuousWithinAt.continuousAt (Icc_mem_nhds hx1.1 hx1.2)
  have h6 := (hcont.eventually_const_lt (not_le.1 hx)).and (Ioo_mem_nhds hx1.1 hx1.2)
  obtain ⟨u, v, huv, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h6
  have hlt := huv.1.trans huv.2
  have h7 : Ioo u v ⊆ Ioo 0 1 := fun y hy => (hsub hy).2
  have h8 := (Ioo_subset_Ioo_iff hlt).1 h7
  exact ⟨u, v, hlt, h8.1, h8.2, fun y hy => (hsub hy).1.le⟩

/-- Clipping an estimate z of the mixture h = (1-θ)y+θ. -/
theorem clip_pt {z y b : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hz : 0 ≤ z) (hy : 0 ≤ y) (hyb : y ≤ b)
    (hb : b ≤ 4 * M) : (min b (max 0 ((z - θ) / (1-θ))) - y) ^ 2 ≤
      4 * (4 * M + 1) / (1-θ) ^ 2 * (√z - √((1-θ) * y + θ)) ^ 2 := by
  have h1 : 0 < 1 - θ := sub_pos.2 hθ1
  set h := (1-θ) * y + θ with hh
  set T := (1-θ) * b + θ with hT
  have hh0 : 0 ≤ h := by positivity
  have hhT : h ≤ T := by rw [hh, hT]; gcongr
  have hTM : T ≤ 4 * M + 1 := by rw [hT]; nlinarith
  set z' := min z T
  have hz' : 0 ≤ z' := le_min hz (hh0.trans hhT)
  have e1 : min b (max 0 ((z - θ) / (1-θ))) = max 0 ((z' - θ) / (1-θ)) := by
    have e2 : (T - θ) / (1-θ) = b := by rw [hT]; field_simp; ring
    rcases le_total z T with p | p
    · have : z' = z := min_eq_left p
      rw [this, min_eq_right]
      refine max_le (hy.trans hyb) ?_
      rw [← e2]; gcongr
    · have : z' = T := min_eq_right p
      rw [this, e2, max_eq_right (hy.trans hyb), min_eq_left]
      refine le_max_of_le_right ?_
      rw [← e2]; gcongr
  have a1 : |max 0 ((z' - θ) / (1-θ)) - y| ≤ |z' - h| / (1-θ) := by
    have e2 : (z' - θ) / (1-θ) - y = (z' - h) / (1-θ) := by rw [hh]; field_simp; ring
    rw [← abs_of_pos h1, ← abs_div, abs_of_pos h1, ← e2]
    rcases le_total 0 ((z' - θ) / (1-θ)) with p | p
    · rw [max_eq_right p]
    · rw [max_eq_left p, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have a2 : (√z' - √h) ^ 2 ≤ (√z - √h) ^ 2 := by
    rcases le_total z T with p | p
    · rw [show z' = z from min_eq_left p]
    · rw [show z' = T from min_eq_right p]
      have := Real.sqrt_le_sqrt hhT
      have := Real.sqrt_le_sqrt p
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have a3 : (z' - h) ^ 2 ≤ 4 * (4 * M + 1) * (√z' - √h) ^ 2 := by
    have q1 := Real.sq_sqrt hz'
    have q2 := Real.sq_sqrt hh0
    have q3 : z' ≤ 4 * M + 1 := (min_le_right _ _).trans hTM
    have e3 : (z' - h) ^ 2 = (√z' + √h) ^ 2 * (√z' - √h) ^ 2 := by
      rw [← mul_pow]; congr 1; nlinarith
    rw [e3]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (√z' - √h)]
  have a4 := pow_le_pow_left₀ (abs_nonneg _) a1 2
  rw [sq_abs, div_pow, sq_abs] at a4
  rw [e1]
  refine a4.trans ?_
  rw [div_mul_eq_mul_div]
  gcongr
  exact a3.trans (mul_le_mul_of_nonneg_left a2 (by linarith [hh0.trans (hhT.trans hTM)]))

/-- The squared Hellinger distance to an average. -/
theorem average_pt {S : ℕ} (hS : 0 < S) {z : Fin S → ℝ} (hz : ∀ i, 0 ≤ z i) {b : ℝ} (hb : 0 ≤ b) :
    (√((∑ i, z i) / S) - √b) ^ 2 ≤ (∑ i, (√(z i) - √b) ^ 2) / S := by
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have h0 : 0 ≤ (∑ i, z i) / S := div_nonneg (Finset.sum_nonneg fun i _ => hz i) hS'.le
  have h1 : (∑ i, √(z i)) / S ≤ √((∑ i, z i) / S) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin S))) (f := fun i => √(z i))
    simp only [Real.sq_sqrt (hz _), Finset.card_univ, Fintype.card_fin] at this
    rw [div_pow, div_le_div_iff₀ (by positivity) hS']
    nlinarith
  have e : (∑ i, (√(z i) - √b) ^ 2) / S =
      (∑ i, z i) / S - 2 * √b * ((∑ i, √(z i)) / S) + b := by
    have : ∀ i, (√(z i) - √b) ^ 2 = z i - 2 * √b * √(z i) + b := fun i => by
      rw [sub_sq, Real.sq_sqrt (hz i), Real.sq_sqrt hb]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp; field_simp
  rw [e, sub_sq, Real.sq_sqrt h0, Real.sq_sqrt hb]
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg b)]

theorem bins_le {n : ℕ} (hn : 0 < n) : (n:ℝ) ^ (3/4:ℝ) ≤ bins n ∧
    (bins n : ℝ) ≤ 2 * (n:ℝ) ^ (3/4:ℝ) := by
  have h1 : (1:ℝ) ≤ (n:ℝ) ^ (3/4:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  exact ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ) ^ (3/4:ℝ)),
    show ((bins n : ℕ):ℝ) = (⌈(n:ℝ) ^ (3/4:ℝ)⌉₊ : ℝ) from rfl]⟩

/-- **The bad event does not matter.** -/
theorem bad_small {m : ℝ} (hM : 0 < M) (hm : 0 < m) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ (2/3:ℝ) * ((2 * bins n + M) ^ 2 *
      (bins n * Real.exp (-(n * (M / bins n) / 4)) + Real.exp (-(n * (m / bins n) / 20)))))
      atTop (𝓝 0) := by
  set b := min (M/8) (m/40)
  have hb : 0 < b := by positivity
  have hy : Tendsto (fun n : ℕ => b * (n:ℝ) ^ (1/4:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hb
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 16).comp hy).const_mul
    ((4 + M) ^ 2 * 3 / b ^ 16)
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨k1, k2⟩ := bins_le hn
  set y := (n:ℝ) ^ (1/4:ℝ) with hyd
  have hy1 : 1 ≤ y := Real.one_le_rpow hn1 (by norm_num)
  have e1 : (n:ℝ) = y ^ 4 := by
    rw [hyd, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have e2 : (n:ℝ) ^ (3/4:ℝ) = y ^ 3 := by
    rw [hyd, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have e3 : (n:ℝ) ^ (2/3:ℝ) ≤ y ^ 4 := by
    rw [← e1]
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans_eq (Real.rpow_one _)
  rw [e2] at k1 k2
  have hK0 : (0:ℝ) < bins n := lt_of_lt_of_le (by positivity) k1
  set K : ℝ := ((bins n : ℕ) : ℝ)
  have hr : y / 2 ≤ n / K := by
    rw [div_le_div_iff₀ two_pos hK0, e1]
    calc y * K ≤ y * (2 * y ^ 3) := by gcongr
      _ = _ := by ring
  have x1 : Real.exp (-(n * (M / K) / 4)) ≤ Real.exp (-(b * y)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc b * y ≤ M/8 * y := by gcongr; exact min_le_left _ _
      _ = M / 4 * (y / 2) := by ring
      _ ≤ M / 4 * (n / K) := by gcongr
      _ = _ := by ring
  have x2 : Real.exp (-(n * (m / K) / 20)) ≤ Real.exp (-(b * y)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc b * y ≤ m/40 * y := by gcongr; exact min_le_right _ _
      _ = m / 20 * (y / 2) := by ring
      _ ≤ m / 20 * (n / K) := by gcongr
      _ = _ := by ring
  have hy3 : 1 ≤ y ^ 3 := one_le_pow₀ hy1
  have x3 : 2 * K + M ≤ (4 + M) * y ^ 3 := by nlinarith
  have x4 : K + 1 ≤ 3 * y ^ 3 := by linarith
  simp only [Function.comp_apply]
  calc _ ≤ y ^ 4 * (((4 + M) * y ^ 3) ^ 2 * (K * Real.exp (-(b * y)) + Real.exp (-(b * y)))) := by
        gcongr
    _ = y ^ 4 * (((4 + M) * y ^ 3) ^ 2 * ((K + 1) * Real.exp (-(b * y)))) := by ring
    _ ≤ y ^ 4 * (((4 + M) * y ^ 3) ^ 2 * ((3 * y ^ 3) * Real.exp (-(b * y)))) := by gcongr
    _ = (4 + M) ^ 2 * 3 * (y ^ 13 * Real.exp (-(b * y))) := by ring
    _ ≤ (4 + M) ^ 2 * 3 * (y ^ 16 * Real.exp (-(b * y))) := by
        gcongr
        norm_num
    _ = _ := by rw [← hyd]; field_simp

end OracleCount.JumpRisk.Weights
