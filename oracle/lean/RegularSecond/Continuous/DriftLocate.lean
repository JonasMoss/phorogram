module
public import RegularSecond.Continuous.Error
public import RegularSecond.LineSpline.Assemble
public import RegularSecond.LineFormula.Risk

/-! # Localization of the loss and the real-grid criterion

The diagonal is allowed to contribute its full size here. In the window
the error is negligible compared with the gain. Outside it the smooth
risk gap dominates both the slow and the linear terms in the error. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline
open Spline (Ord ord_small)
variable {U : Set ℝ} {f v : ℝ → ℝ} {C c h : ℝ} {n : ℕ}

/-- Size of the multiplier of the diagonal's L¹ bound. -/
theorem diag_ord {k p : ℝ} (O : Nums v c n) (hm : Ord n h k (-p)) :
    Ord n (7*h/(gap4 c n)^2/n) (7 * k * c⁻¹ ^ 2) (-p - 1/2) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hi : Ord n (n:ℝ)⁻¹ 1 (-1) := by simpa using Ord.inv hn one_pos (x := (n:ℝ)) (a := 1) (by simp)
  have H := (((Ord.const (N := (n:ℝ)) (K := 7) (by norm_num)).mul hn hm).mul hn (O.di.pow hn 2)).mul hn hi
  rw [mul_one] at H
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  exact H.mono hn1 (by push_cast; linarith)

private theorem residual_ord {k p r : ℝ} (O : Nums v c n) (hp : p ≤ 1/3) (hm : Ord n h k (-p))
    (hr : |r| ≤ 5*(n:ℝ)^(-(17/20):ℝ) + 7*h/(gap4 c n)^2/n * 2) :
    Ord n (2*|r|) (2*(5 + 7*k*c⁻¹^2*2)) (-p-1/2) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have ho : Ord n (5*(n:ℝ)^(-(17/20):ℝ)) 5 (-(17/20)) := ⟨by positivity, le_rfl⟩
  have ht : Ord (n:ℝ) 2 2 0 := Ord.const (by norm_num)
  have H := ho.add hn1 ((diag_ord O hm).mul hn ht) (c := -p-1/2) (by linarith) (by linarith)
  exact ⟨by positivity, (mul_le_mul_of_nonneg_left hr (by norm_num)).trans
    ((ht.mul hn H).mono hn1 (by linarith)).2⟩

theorem window_half (hA : 0 < slopeEnergy (LineSpline.pr v)) :
    ∀ᶠ n : ℕ in atTop, lineCount v n ^ (3/4+1/20:ℝ) ≤ lineCount v n / 2 := by
  filter_upwards [(tendsto_bestCount_rpow hA (by norm_num : (0:ℝ) < 1/5)).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with n h₁ hn
  have hM := bestCount_pos hA hn
  rw [← pr_count, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq
    (by rw [← rpow_add hM]; norm_num)

private theorem scale_bound (D : LineSpline.Dens U f v C) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, (1+K) * lineScale f v n ≤ lineCount v n ^ (3/5:ℝ) / (4*n) := by
  let A := |1+K| * √(∫ x, f x ^ 2) + 1
  have ha : 0 < A := by unfold A; positivity
  have hb := ((isLittleO_log_rpow_rpow_atTop (1/2) (by norm_num : (0:ℝ) < 1/10)).comp_tendsto
    (tendsto_bestCount D.energy_pos)).def (show 0 < 1/(4*A) by positivity)
  filter_upwards [hb, eventually_ge_atTop 1] with n h₁ hn
  have hM := bestCount_pos D.energy_pos hn
  simp only [Function.comp_apply, Real.norm_eq_abs, ← sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (rpow_nonneg hM.le _)] at h₁
  have han : (1+K)*√(∫ x, f x ^ 2) ≤ A :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sqrt_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)
  rw [lineScale, ← pr_count, sqrt_mul hM.le]
  set M := bestCount (LineSpline.pr v) n
  calc _ = ((1+K) * √(∫ x, f x ^ 2)) * (√M * √(log M)) / n := by ring
    _ ≤ A * (√M * (1/(4*A) * M ^ (1/10:ℝ))) / n := by gcongr
    _ = (M ^ (1/2:ℝ) * M ^ (1/10:ℝ)) / (4*n) := by rw [sqrt_eq_rpow]; field_simp
    _ = _ := by rw [← rpow_add hM]; norm_num

private theorem linear_small {M b x : ℝ} (hn : (0:ℝ) < n) (hM : 0 < M)
    (hx : 0 ≤ x) (hx' : x ≤ M ^ (3/4+1/20:ℝ)) (hb : M*b ≤ M ^ (7/10:ℝ)/n) :
    b*x ≤ √M/n := by
  refine le_of_mul_le_mul_left ?_ hM
  calc _ = M*b*x := by ring
    _ ≤ M ^ (7/10:ℝ)/n * M ^ (3/4+1/20:ℝ) := by gcongr
    _ = M * (√M/n) := by
      rw [div_mul_eq_mul_div, ← rpow_add hM, sqrt_eq_rpow, ← mul_div_assoc, ← rpow_one_add' hM.le (by norm_num)]
      norm_num

private theorem linear_large {M b x : ℝ} (hn : (0:ℝ) < n) (hM : 1 ≤ M)
    (hx : M ^ (3/4+1/20:ℝ) ≤ x) (hb : M*(4*b) ≤ M ^ (7/10:ℝ)/n) :
    M ^ (3/5:ℝ) / (4*n) + b*x ≤ x^2 / (2*M*n) := by
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hxp : 0 ≤ x := (by positivity : 0 ≤ M ^ (3/4+1/20:ℝ)).trans hx
  have h₁ : M ^ (3/5:ℝ) / (4*n) ≤ x^2 / (4*M*n) := by
    calc _ = (M ^ (3/4+1/20:ℝ))^2 / (4*M*n) := by
              rw [← rpow_natCast, ← rpow_mul hMp.le,
                  show (3/4+1/20:ℝ)*(2:ℕ) = 1+3/5 by norm_num, rpow_one_add' hMp.le (by norm_num)]
              field_simp
      _ ≤ _ := by gcongr
  have h₂ : b*x ≤ x^2 / (4*M*n) := by
    have hl : M ^ (7/10:ℝ) ≤ x := (rpow_le_rpow_of_exponent_le hM (by norm_num)).trans hx
    rw [le_div_iff₀ (by positivity)]
    calc _ = M*(4*b)*n*x := by ring
      _ ≤ x*x := mul_le_mul_of_nonneg_right ((le_div_iff₀ hn).mp hb |>.trans hl) hxp
      _ = _ := by ring
  exact (add_le_add h₁ h₂).trans_eq (by ring)

private theorem far_residual {ρ : ℝ} (D : LineSpline.Dens U f v C) (hc : 0 < c) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ {h r : ℝ}, 0 < h → allowed n h →
      |r| ≤ 5*(n:ℝ)^(-(17/20):ℝ) + 7*h/(gap4 c n)^2/n * 2 →
      2*|r| ≤ ρ * (lineCount v n / n) := by
  have hA := D.energy_pos
  let α := (slopeEnergy (LineSpline.pr v)/6) ^ (1/3:ℝ)
  have hα : 0 < α := by unfold α; positivity
  filter_upwards [nums D hc, allowed_ord hc, ord_small (2*(5 + 7*1*c⁻¹^2*2))
    (a := -(1/3-1/100)-1/2) (b := -(2/3)) (ε := ρ * α) (by norm_num) (by positivity)]
    with n O hm hf h r hh hi hr
  have hn : (0:ℝ) < n := by exact_mod_cast O.one
  refine (hf _ (residual_ord O (by norm_num) (hm h hh hi).1 hr)).trans_eq ?_
  rw [← pr_count, bestCount_eq hA, show (-(2/3):ℝ) = 1/3 - 1 by norm_num, rpow_sub_one hn.ne']
  unfold α
  ring

/-- The risk and loss inputs are for a single grid. The conclusion
holds uniformly, so it also applies to data-dependent grids. -/
theorem localize (D : LineSpline.Dens U f v C) (hc : 0 < c) (W K : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ {g d : ℝ → ℝ} {h a : ℝ},
      Err U (gap4 c n) f v g d → nrm d ≤ (n:ℝ)^(-(1/8) + 1/200 : ℝ) →
      0 < h → allowed n h → Aligned U a → ∀ r R L : ℝ,
      |r| ≤ 5*(n:ℝ)^(-(17/20):ℝ) + 7*h/(gap4 c n)^2/n * 2 →
      (|1/h-lineCount v n| ≤ lineCount v n / 2 →
        LineFormula.smooth (lineCount v n) n (1/h) - W*√(lineCount v n)/n ≤ R ∧
        R - K*lineScale f v n ≤ L) →
      (lineCount v n / 2 < |1/h-lineCount v n| → (3/2+ρ)*lineCount v n/n ≤ L) →
      (lineCount v n ^ (3/4+1/20:ℝ) < |1/h-lineCount v n| →
        3/2*lineCount v n/n ≤ L ∧
        3/2*lineCount v n/n ≤ L + exc f v d c (fun x => g x - f x) n h a r) ∧
      (|1/h-lineCount v n| ≤ lineCount v n ^ (3/4+1/20:ℝ) →
        |exc f v d c (fun x => g x - f x) n h a r| ≤ 1/200 * lineScale f v n) := by
  have hA := D.energy_pos
  obtain ⟨B,hB,hE⟩ := exc_near D hc
  let α := (slopeEnergy (LineSpline.pr v)/6) ^ (1/3:ℝ)
  let T := B + 2*(5 + 7*(2*α⁻¹)*c⁻¹^2*2)
  filter_upwards [nums D hc, hE, window_half hA, scale_bound D K,
    Spline.drift_small hA B, Spline.drift_small hA (4*B),
    line_small D (W+T*(√α)⁻¹) one_pos,
    line_small D (T*(√α)⁻¹+1) (by norm_num : (0:ℝ) < 1/200),
    exc_menu D hc (half_pos hρ), far_residual D hc (half_pos hρ),
    (tendsto_bestCount hA).eventually_ge_atTop 1]
    with n O hnear hwin hscale hb₁ hb₂ hs₁ hs₂ hm₁ hm₂ hM₁ g d h a E hd hh hi ha r R L hr hrisk hfar
  have hn : (0:ℝ) < n := by exact_mod_cast O.one
  have he := Spline.five_sixths hA O.one
  rw [pr_count] at he hb₁ hb₂ hs₁ hs₂ hM₁
  set M := lineCount v n
  have hM := zero_lt_one.trans_le hM₁
  set x := |1/h-M|
  set b := B * (n:ℝ)^(-(112/100):ℝ)
  set y := exc f v d c (fun x => g x - f x) n h a r
  have hclose (hx : x ≤ M/2) : |y| ≤ T*(√α)⁻¹*(√M/n) + b*x := by
    have h₁ := hnear E hd hh hi ha hx r
    have h₂ := (residual_ord O le_rfl (near_ord O hh hx) hr).2
    rw [show (-(1/3)-1/2:ℝ) = -(5/6) by norm_num, he] at h₂
    rw [he] at h₁
    unfold T α x y
    linarith only [h₁,h₂]
  constructor
  · intro hx
    suffices hy : 3/2*M/n + |y| ≤ L by
      exact ⟨by linarith only [hy, abs_nonneg y], by linarith only [hy, neg_le_abs y]⟩
    rw [mul_div_assoc]
    rcases le_or_gt x (M/2) with h | h
    · obtain ⟨hr₁,hr₂⟩ := hrisk h
      rw [mul_div_assoc] at hr₁
      have hs := (LineFormula.smooth_near (show 0 < n from O.one) hM h).1
      rw [← sq_abs] at hs
      change 3/2*(M/n) + x^2/(2*M*n) ≤ _ at hs
      rw [show 4*B*(n:ℝ)^(-(112/100):ℝ) = 4*b by unfold b; ring] at hb₂
      have hl := linear_large hn hM₁ hx.le hb₂
      linarith only [hclose h, hs₁, hscale, hr₁, hr₂, hs, hl]
    · have h₁ := hm₁ E hd hh hi ha r
      have h₂ := hm₂ hh hi hr
      have h₃ := hfar h
      rw [mul_div_assoc] at h₃
      unfold y
      linarith only [h₁, h₂, h₃]
  · intro hx
    have hl := linear_small hn hM (abs_nonneg _) hx hb₁
    linarith only [hclose (hx.trans hwin), hs₂, hl]

end OracleCount.RegularSecond.Continuous
