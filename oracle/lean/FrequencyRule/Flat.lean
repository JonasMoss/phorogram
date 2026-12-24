module

public import FrequencyRule.Cut
public import Intrinsic.Sobolev

/-! # One bin: the loss, the slope and the count errors

If a density is well approximated by a constant on an interval of length w, then w² ∫ f'² is small
there (`slope_le_loss`). So long bins with a small loss lie where f is nearly flat. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {D : ℝ → ℝ} {w v : ℝ} {p : ℝ × ℝ}

theorem dens_memLp (h : Dens f g) : MemLp g 2 unitVol :=
  (memLp_two_iff_integrable_sq
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (h.int 0 1)).aestronglyMeasurable).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (h.sq 0 1))

/-- **The slope in terms of the loss.** For all constants a and c. -/
theorem slope_le_loss (hD : Dens f g) (hp : p.1 < p.2) (a c : ℝ) :
    (p.2 - p.1) ^ 2 * ∫ x in p.1..p.2, g x ^ 2 ≤ 48 * (∫ x in p.1..p.2, (f x - c) ^ 2) +
      50 * ((p.2 - p.1) ^ 2 * ∫ x in p.1..p.2, (g x - a) ^ 2) := by
  have hl := sub_pos.mpr hp
  set ℓ := p.2 - p.1 with hℓ
  have ha2 : IntervalIntegrable (fun x => (g x - a) ^ 2) volume p.1 p.2 := by
    have e : (fun x => (g x - a) ^ 2) = fun x => g x ^ 2 - 2 * a * g x + a ^ 2 := by
      funext x; ring
    rw [e]
    exact ((hD.sq _ _).sub ((hD.int _ _).const_mul _)).add intervalIntegrable_const
  have hf2 : IntervalIntegrable (fun x => (f x - c) ^ 2) volume p.1 p.2 :=
    ((hD.cont.sub continuous_const).pow 2).intervalIntegrable _ _
  set J := ∫ x in p.1..p.2, (g x - a) ^ 2
  set K := ∫ x in p.1..p.2, (f x - c) ^ 2
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hp.le fun _ _ => sq_nonneg _
  -- The deviation from a line.
  have h1 (x : ℝ) (hx : x ∈ Icc p.1 p.2) : (f x - f p.1 - a * (x - p.1)) ^ 2 ≤ ℓ * J := by
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0]; simp only [sub_self, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true]; positivity
    have e : f x - f p.1 - a * (x - p.1) = ∫ t in p.1..x, (g t - a) := by
      rw [intervalIntegral.integral_sub (hD.int _ _) intervalIntegrable_const, ← hD.ftc,
        intervalIntegral.integral_const, smul_eq_mul]; ring
    have hs : uIcc p.1 x ⊆ uIcc p.1 p.2 := by
      rw [uIcc_of_le hx.1, uIcc_of_le hp.le]; exact Icc_subset_Icc_right hx.2
    rw [e]
    refine (integral_cauchy h0 ((hD.int _ _).sub intervalIntegrable_const)
      (ha2.mono_set hs)).trans (mul_le_mul (by linarith [hx.2]) ?_ ?_ hl.le)
    · exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (ae_of_all _ fun _ => sq_nonneg _) ha2
    · exact intervalIntegral.integral_nonneg hx.1 fun _ _ => sq_nonneg _
  -- The line itself is not constant.
  have h2 : a ^ 2 * ℓ ^ 3 / 12 ≤ ∫ x in p.1..p.2, (a * (x - p.1) + (f p.1 - c)) ^ 2 := by
    set b := f p.1 - c
    have e : ∫ x in p.1..p.2, (a * (x - p.1) + b) ^ 2 = a ^ 2 * ℓ ^ 3 / 3 + a * b * ℓ ^ 2 +
        b ^ 2 * ℓ := by
      have hd (x : ℝ) : HasDerivAt (fun x => a ^ 2 * (x - p.1) ^ 3 / 3 + a * b * (x - p.1) ^ 2 +
          b ^ 2 * (x - p.1)) ((a * (x - p.1) + b) ^ 2) x := by
        have h0 := (hasDerivAt_id x).sub_const p.1
        refine ((((h0.pow 3).const_mul (a^2)).div_const 3).add ((h0.pow 2).const_mul (a*b))).add
          (h0.const_mul (b^2)) |>.congr_deriv ?_
        simp only [id_eq, Nat.cast_ofNat]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((by fun_prop : Continuous fun x => (a * (x - p.1) + b) ^ 2).intervalIntegrable _ _)]
      simp only [sub_self]; ring
    rw [e]
    have := mul_nonneg hl.le (sq_nonneg (a * ℓ / 2 + b))
    nlinarith
  have h3 : ∫ x in p.1..p.2, (a * (x - p.1) + (f p.1 - c)) ^ 2 ≤ 2 * K + 2 * ℓ ^ 2 * J := by
    have e : 2 * K + 2 * ℓ ^ 2 * J = ∫ x in p.1..p.2, (2 * (f x - c) ^ 2 + 2 * (ℓ * J)) := by
      rw [intervalIntegral.integral_add (hf2.const_mul 2) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [e]
    refine intervalIntegral.integral_mono_on hp.le
      ((by fun_prop : Continuous fun x => (a * (x - p.1) + (f p.1 - c)) ^ 2).intervalIntegrable _ _)
      ((hf2.const_mul 2).add intervalIntegrable_const) fun x hx => ?_
    nlinarith [h1 x hx, sq_nonneg ((f x - c) + (f x - f p.1 - a * (x - p.1)))]
  have h4 : ∫ x in p.1..p.2, g x ^ 2 ≤ 2 * J + 2 * (ℓ * a ^ 2) := by
    have e : 2 * J + 2 * (ℓ * a ^ 2) = ∫ x in p.1..p.2, (2 * (g x - a) ^ 2 + 2 * a ^ 2) := by
      rw [intervalIntegral.integral_add (ha2.const_mul 2) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [e]
    refine intervalIntegral.integral_mono_on hp.le (hD.sq _ _)
      ((ha2.const_mul 2).add intervalIntegrable_const) fun x _ => ?_
    nlinarith [sq_nonneg (g x - 2 * a)]
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg ℓ)
  nlinarith

/-- Short bins: the slope is nearly constant on all of them at once. -/
theorem slope_flat (hD : Dens f g) {κ : ℝ} (hκ : 0 < κ) : ∃ (a : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
    ∀ (w : ℝ) (B : Bins), w < δ → Short w B →
      (∀ e ∈ B, IntervalIntegrable (fun x => (g x - a e.1) ^ 2) volume e.1 e.2) ∧
      ∑ e ∈ B, ∫ x in e.1..e.2, (g x - a e.1) ^ 2 ≤ κ := by
  obtain ⟨u, E, δ, hδ, -, hE, hEκ, hu⟩ := Intrinsic.slope_budget (dens_memLp hD) hκ
  refine ⟨u, δ, hδ, fun w B hw hB => ?_⟩
  have hi (e : ℝ × ℝ) : IntervalIntegrable (fun x => (g x - u e.1) ^ 2) volume e.1 e.2 := by
    have e' : (fun x => (g x - u e.1) ^ 2) = fun x => g x ^ 2 - 2 * u e.1 * g x + u e.1 ^ 2 := by
      funext x; ring
    rw [e']
    exact ((hD.sq _ _).sub ((hD.int _ _).const_mul _)).add intervalIntegrable_const
  refine ⟨fun e _ => hi e, ?_⟩
  refine (Finset.sum_le_sum fun e he => ?_).trans ((bins_sum hB.1 hE).le.trans hEκ)
  obtain ⟨h0, h1, h2⟩ := hB.1.proper e he
  refine intervalIntegral.integral_mono_on h1.le (hi e) (bin_int hB.1 he hE) fun x hx =>
    hu e.1 ⟨h0, h1.le.trans h2⟩ x ⟨h0.trans hx.1, hx.2.trans h2⟩ ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
  linarith [hB.2 e he, hx.2]

/-- The loss on a bin of length between v/2 and v. -/
theorem piece_loss (hD : ErrBound f X v D) (hD2 : MemLp D 2 unitVol)
    (h0 : 0 ≤ p.1) (hp : p.1 < p.2) (h1 : p.2 ≤ 1) (hv : v/2 ≤ p.2 - p.1) (hv1 : p.2 - p.1 ≤ v)
    (hv0 : 0 < v) (hg : Dens (ext f) g) :
    binLossOf (ext f) X p.1 p.2 ≤ v ^ 2 * (∫ x in p.1..p.2, g x ^ 2) +
      4 / v ^ 2 * ∫ x in p.1..p.2, D x ^ 2 := by
  have hl := sub_pos.mpr hp
  have hs : uIcc p.1 p.2 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hp.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc h0 h1
  refine (hg.loss_le hp).trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hv1 2) ?_
    exact intervalIntegral.integral_nonneg hp.le fun _ _ => sq_nonneg _
  set G := massErr (ext f) X p.1 p.2
  have h3 : (p.2 - p.1) * G ^ 2 ≤ ∫ x in p.1..p.2, D x ^ 2 := by
    have e : (p.2 - p.1) * G ^ 2 = ∫ x in p.1..p.2, G ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [e]
    refine intervalIntegral.integral_mono_on hp.le intervalIntegrable_const
      ((memLp_sq_int hD2).mono_set hs) fun x hx => ?_
    have := hD x p.1 p.2 h0 hp.le h1 (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
    exact sq_le_sq' (by linarith [(abs_le.mp this).1]) (abs_le.mp this).2
  have h4 : G ^ 2 / (p.2 - p.1) = 1 / (p.2 - p.1) ^ 2 * ((p.2 - p.1) * G ^ 2) := by field_simp
  rw [h4]
  refine mul_le_mul ?_ h3 (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end OracleCount.FrequencyRule
