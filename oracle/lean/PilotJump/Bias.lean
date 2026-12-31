import PilotJump.Tiles

/-! # The bias term of the bins without a jump

On a bin without a jump inside, the density is close to its mean. So the bias term of `risk_drop`
is of smaller order than b there (`gap_smooth`). -/

open MeasureTheory Set Filter
noncomputable section
namespace OracleCount.PilotJump
open KernelSlope GeneralPilot

variable {b L M x y : ℝ} {f ψ : ℝ → ℝ} {Θ : Finset ℝ} {B : Bins} {e : ℝ × ℝ}

/-- The mean of f over a bin. -/
def binMean (f : ℝ → ℝ) (e : ℝ × ℝ) : ℝ := (∫ x, ind e x * f x ∂unitVol) * (e.2-e.1)⁻¹

/-- The bias term of one bin. -/
def binGap (f : ℝ → ℝ) (b : ℝ) (e : ℝ × ℝ) : ℝ :=
  ∫ x, ind e x * ((binMean f e - sm b f x)^2 - (sm b f x - f x)^2) ∂unitVol

theorem ind_int {g : ℝ → ℝ} (hg : Integrable g unitVol) (e : ℝ × ℝ) : Integrable (fun x => ind e x * g x) unitVol :=
  hg.bdd_mul (c := 1) (ind_meas e).aestronglyMeasurable (ae_of_all _ fun x => ind_abs e x)

/-- The Cauchy-Schwarz inequality on an interval. -/
theorem cs_Ioc {g : ℝ → ℝ} (h1 : Integrable g) (h2 : Integrable fun x => g x ^ 2) (hxy : x ≤ y) :
    (∫ t in Ioc x y, g t)^2 ≤ (y-x) * ∫ t in Ioc x y, g t ^ 2 := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  set A := ∫ t in Ioc x y, g t
  set w := y - x with hw
  have w0 : 0 < w := by linarith
  have i1 : IntegrableOn g (Ioc x y) := h1.integrableOn
  have i2 : IntegrableOn (fun t => g t ^ 2) (Ioc x y) := h2.integrableOn
  have i3 : IntegrableOn (fun _ => A^2) (Ioc x y) := integrableOn_const (by simp)
  have h3 : 0 ≤ ∫ t in Ioc x y, (w^2 * g t ^ 2 - 2*w*A*g t + A^2) := integral_nonneg fun t => by
    have : w^2 * g t ^ 2 - 2*w*A*g t + A^2 = (w*g t - A)^2 := by ring
    simp only [Pi.zero_apply, this]; positivity
  have i4 : IntegrableOn (fun t => w^2 * g t ^ 2) (Ioc x y) := i2.const_mul _
  have i5 : IntegrableOn (fun t => 2*w*A*g t) (Ioc x y) := i1.const_mul _
  have i6 : IntegrableOn (fun t => w^2 * g t ^ 2 - 2*w*A*g t) (Ioc x y) := i4.sub i5
  rw [integral_add i6 i3, integral_sub i4 i5,
    integral_const_mul, integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le hxy, smul_eq_mul] at h3
  have h4 : w * A^2 ≤ w * (w * ∫ t in Ioc x y, g t ^ 2) := by
    change 0 ≤ w^2 * (∫ t in Ioc x y, g t ^ 2) - 2*w*A*A + w*A^2 at h3
    linarith
  exact le_of_mul_le_mul_left h4 w0

theorem Nice.f_ind (h : Nice f ψ Θ M) (e : ℝ × ℝ) : Integrable (fun x => ind e x * f x) unitVol := ind_int h.f_int e

theorem Nice.gap_int (h : Nice f ψ Θ M) (b c : ℝ) :
    Integrable (fun x => (c - sm b f x)^2 - (sm b f x - f x)^2) unitVol := by
  have hs := sm_mem h.meas (fun y => ⟨h.nonneg y, h.le y⟩) b
  have as (x : ℝ) : |sm b f x| ≤ M := by rw [abs_of_nonneg (hs x).1]; exact (hs x).2
  have ms := sm_meas h.meas b
  have i1 : Integrable (fun x => (c - sm b f x)^2) unitVol :=
    unit_bd_int (C := (|c|+M)^2) ((measurable_const.sub ms).pow_const 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add le_rfl (as x))) 2
  have i2 : Integrable (fun x => (sm b f x - f x)^2) unitVol :=
    unit_bd_int (C := (M+M)^2) ((ms.sub h.meas).pow_const 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (as x) (h.abs_bd x))) 2
  exact i1.sub i2

theorem Nice.barF_eq (h : Nice f ψ Θ M) (hB : FreePartition B) (he : e ∈ B) (hx : x ∈ Ico e.1 e.2) :
    barF f B x = binMean f e := by
  have hs (t : ℝ) : barK B x t = ind e t * (e.2-e.1)⁻¹ := by
    rw [← barK_eq hB he hx t]
    unfold barK
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [indicator_apply]; split_ifs <;> rfl
  simp only [barF, hs, h.law, binMean]
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun t => by ring)

/-- The bias term is a sum over the bins. -/
theorem Nice.gap_sum (h : Nice f ψ Θ M) (hB : FreePartition B) (b : ℝ) :
    biasGap f b B = ∑ e ∈ B, binGap f b e := by
  have h1 : ∀ᵐ t ∂unitVol, t ≠ 1 := ae_restrict_of_ae (Measure.ae_ne volume 1)
  unfold biasGap binGap
  rw [← integral_finsetSum _ fun e _ => ind_int (h.gap_int b _) e]
  refine integral_congr_ae ?_
  filter_upwards [unit_ae, h1] with t ht ht1
  obtain ⟨e, he, hte⟩ := hB.covers t ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩
  rw [sum_bins hB he hte fun e => (binMean f e - sm b f t)^2 - (sm b f t - f t)^2, h.barF_eq hB he hte]

theorem ind_ae (e : ℝ × ℝ) {p : ℝ → Prop} (h : ∀ x ∈ Ioo e.1 e.2, p x) : ∀ᵐ x ∂unitVol, ind e x = 1 ∧ p x ∨ ind e x = 0 := by
  have h1 : ∀ᵐ t ∂unitVol, t ≠ e.1 := ae_restrict_of_ae (Measure.ae_ne volume e.1)
  filter_upwards [h1] with x hx
  by_cases hm : x ∈ Ico e.1 e.2
  · exact Or.inl ⟨indicator_of_mem hm _, h x ⟨lt_of_le_of_ne hm.1 (Ne.symm hx), hm.2⟩⟩
  · exact Or.inr (indicator_of_notMem hm _)

/-- The mean is within o of f if f moves by at most o. -/
theorem Nice.mean_near (h : Nice f ψ Θ M) (h0 : 0 ≤ e.1) (h1 : e.1 < e.2) (h2 : e.2 ≤ 1) {o c : ℝ}
    (ho : ∀ y ∈ Ioo e.1 e.2, |f y - c| ≤ o) : |binMean f e - c| ≤ o := by
  have := unitVol_isProb
  have hw : 0 < e.2 - e.1 := by linarith
  have e1 : (∫ y, ind e y * f y ∂unitVol) - c*(e.2-e.1) = ∫ y, ind e y * (f y - c) ∂unitVol := by
    rw [← unit_Ico h0 h1.le h2, ← integral_const_mul, ← integral_sub (h.f_ind e)
      ((unit_bd_int (ind_meas e) (ind_abs e)).const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  have e2 : |∫ y, ind e y * (f y - c) ∂unitVol| ≤ ∫ y, ind e y * o ∂unitVol := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      (ind_int (h.f_int.sub (integrable_const c)) e).abs (ind_int (integrable_const o) e) ?_)
    filter_upwards [ind_ae e ho] with y hy
    rcases hy with ⟨hy, hy'⟩ | hy
    · rw [hy, one_mul, one_mul]; exact hy'
    · simp [hy]
  rw [integral_mul_const, unit_Ico h0 h1.le h2, ← e1] at e2
  have e3 : binMean f e - c = ((∫ y, ind e y * f y ∂unitVol) - c*(e.2-e.1)) * (e.2-e.1)⁻¹ := by
    unfold binMean; field_simp
  rw [e3, abs_mul, abs_of_pos (inv_pos.2 hw), ← div_eq_mul_inv, div_le_iff₀ hw]
  linarith

/-- **One bin without a jump.** -/
theorem Nice.gap_one (h : Nice f ψ Θ M) (h0 : 0 ≤ e.1) (h1 : e.1 < e.2) (h2 : e.2 ≤ 1) (hL : e.2 - e.1 ≤ L)
    (hf : ∀ θ ∈ Θ, θ ∉ Ioo e.1 e.2) (b : ℝ) :
    binGap f b e ≤ L^2 * (∫ x, ind e x * ψ x ^ 2 ∂unitVol) +
      2*√(L * ∫ x, ψ x ^ 2) * ∫ x, ind e x * |sm b f x - f x| ∂unitVol := by
  have := unitVol_isProb
  set w := e.2 - e.1 with hw
  have w0 : 0 < w := by linarith
  have hψ2 : Integrable (fun x => ψ x ^ 2) unitVol := h.slope_sq.mono_measure Measure.restrict_le_self
  set q := ∫ x, ind e x * ψ x ^ 2 ∂unitVol with hq
  have eq : q = ∫ x in Ico e.1 e.2, ψ x ^ 2 := by
    rw [hq, unitVol, ← integral_indicator measurableSet_Ico,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    by_cases a2 : x ∈ Ico e.1 e.2
    · have a1 : x ∈ Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne (h0.trans a2.1) (Ne.symm hx), a2.2.le.trans h2⟩
      rw [indicator_of_mem a1, indicator_of_mem a2, ind, indicator_of_mem a2, one_mul]
    · rw [indicator_of_notMem a2]
      refine indicator_apply_eq_zero.2 fun _ => ?_
      rw [ind, indicator_of_notMem a2, zero_mul]
  have q0 : 0 ≤ q := integral_nonneg fun x => mul_nonneg (ind_mem e x).1 (sq_nonneg _)
  have qQ : q ≤ ∫ x, ψ x ^ 2 := by
    rw [eq]; exact setIntegral_le_integral h.slope_sq (ae_of_all _ fun x => sq_nonneg _)
  set o := √(w*q) with ho
  have o0 : 0 ≤ o := Real.sqrt_nonneg _
  have o2 : o^2 = w*q := Real.sq_sqrt (by positivity)
  have ord {x y : ℝ} (hx : x ∈ Ioo e.1 e.2) (hy : y ∈ Ioo e.1 e.2) (hxy : x ≤ y) : |f y - f x| ≤ o := by
    have k1 := h.move x y (h0.trans hx.1.le) hxy (hy.2.le.trans h2) fun θ hθ h3 =>
      hf θ hθ ⟨hx.1.trans_le h3.1, h3.2.trans_lt hy.2⟩
    refine k1.trans (Real.le_sqrt_of_sq_le ((cs_Ioc h.slope_int h.slope_sq hxy).trans ?_))
    rw [eq]
    refine mul_le_mul (by linarith [hx.1, hy.2]) ?_ (integral_nonneg fun _ => sq_nonneg _) w0.le
    exact setIntegral_mono_set h.slope_sq.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall fun t ht => ⟨(hx.1.trans ht.1).le, ht.2.trans_lt hy.2⟩)
  have near (x : ℝ) (hx : x ∈ Ioo e.1 e.2) : |binMean f e - f x| ≤ o :=
    h.mean_near h0 h1 h2 fun y hy => by
      rcases le_total x y with hxy | hxy
      · exact ord hx hy hxy
      · rw [abs_sub_comm]; exact ord hy hx hxy
  have oL : o ≤ √(L * ∫ x, ψ x ^ 2) := Real.sqrt_le_sqrt (mul_le_mul hL qQ q0 (w0.le.trans hL))
  have hs := sm_mem h.meas (fun y => ⟨h.nonneg y, h.le y⟩) b
  have ds : Integrable (fun x => |sm b f x - f x|) unitVol := by
    refine (Integrable.sub (unit_bd_int (C := M) (sm_meas h.meas b) fun x => ?_) h.f_int).abs
    rw [abs_of_nonneg (hs x).1]; exact (hs x).2
  have io2 : Integrable (fun x => ind e x * o^2) unitVol := ind_int (integrable_const _) e
  have main : binGap f b e ≤ ∫ x, (ind e x * o^2 + 2*o*(ind e x * |sm b f x - f x|)) ∂unitVol := by
    refine integral_mono_ae (ind_int (h.gap_int b _) e) (io2.add ((ind_int ds e).const_mul _)) ?_
    filter_upwards [ind_ae e near] with x hx
    rcases hx with ⟨hx, hx'⟩ | hx
    · simp only [hx, one_mul]
      have k1 : (binMean f e - f x)^2 ≤ o^2 := sq_le_sq' (abs_le.1 hx').1 (abs_le.1 hx').2
      have k2 : |(binMean f e - f x) * (sm b f x - f x)| ≤ o * |sm b f x - f x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx' (abs_nonneg _)
      have k3 := (abs_le.1 k2).1
      nlinarith
    · simp [hx]
  refine main.trans ?_
  rw [integral_add io2 ((ind_int ds e).const_mul _), integral_mul_const, unit_Ico h0 h1.le h2,
    integral_const_mul, o2]
  have t0 : 0 ≤ ∫ x, ind e x * |sm b f x - f x| ∂unitVol :=
    integral_nonneg fun x => mul_nonneg (ind_mem e x).1 (abs_nonneg _)
  have t1 : w^2 ≤ L^2 := pow_le_pow_left₀ w0.le hL 2
  have t2 := mul_le_mul_of_nonneg_right t1 q0
  have t3 := mul_le_mul_of_nonneg_right oL t0
  change w * (w*q) + _ ≤ _
  linarith

/-- **All bins without a jump.** -/
theorem Nice.gap_smooth (h : Nice f ψ Θ M) (hb : 0 < b) (hB : FreePartition B) {A : Bins} (hA : A ⊆ B)
    (hL : ∀ e ∈ A, e.2 - e.1 ≤ L) (hf : ∀ e ∈ A, ∀ θ ∈ Θ, θ ∉ Ioo e.1 e.2) :
    ∑ e ∈ A, binGap f b e ≤ L^2 * (∫ x, ψ x ^ 2) + 2*√(L * ∫ x, ψ x ^ 2) * (h.cS * b) := by
  have hψ2 : Integrable (fun x => ψ x ^ 2) unitVol := h.slope_sq.mono_measure Measure.restrict_le_self
  have hs := sm_mem h.meas (fun y => ⟨h.nonneg y, h.le y⟩) b
  have ds : Integrable (fun x => |sm b f x - f x|) unitVol := by
    refine (Integrable.sub (unit_bd_int (C := M) (sm_meas h.meas b) fun x => ?_) h.f_int).abs
    rw [abs_of_nonneg (hs x).1]; exact (hs x).2
  have sub {g : ℝ → ℝ} (hg : Integrable g unitVol) (h0 : ∀ x, 0 ≤ g x) :
      ∑ e ∈ A, ∫ x, ind e x * g x ∂unitVol ≤ ∫ x, g x ∂unitVol := by
    rw [← int_bins hB hg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hA fun e _ _ =>
      integral_nonneg fun x => mul_nonneg (ind_mem e x).1 (h0 x)
  have h1 := sub hψ2 fun x => sq_nonneg _
  have h2 := (sub ds fun x => abs_nonneg _).trans (h.sm_error hb)
  have h3 : ∫ x, ψ x ^ 2 ∂unitVol ≤ ∫ x, ψ x ^ 2 := setIntegral_le_integral h.slope_sq (ae_of_all _ fun x => sq_nonneg _)
  refine (Finset.sum_le_sum fun e he => ?_ : _ ≤ ∑ e ∈ A, (L^2 * (∫ x, ind e x * ψ x ^ 2 ∂unitVol) +
      2*√(L * ∫ x, ψ x ^ 2) * ∫ x, ind e x * |sm b f x - f x| ∂unitVol)).trans ?_
  · obtain ⟨p0, p1, p2⟩ := hB.proper e (hA he)
    exact h.gap_one p0 p1 p2 (hL e he) (hf e he) b
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    gcongr
    exact h1.trans h3

end OracleCount.PilotJump
