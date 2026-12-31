import PilotJump.Bias

/-! # The bin across a jump

For the bin from θ - b to θ + b the bias term is at most -d² b/10 for a jump of size d, up to terms
of smaller order (`gap_jump`). The kernel estimate rises too slowly across the jump, and one bin with
the mean height is closer to it than f is. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace OracleCount.PilotJump
open KernelSlope GeneralPilot

variable {b M θ ρ η u v r : ℝ} {f ψ : ℝ → ℝ} {Θ : Finset ℝ}

/-- f is within η of u to the left of θ, and within η of v to the right, up to distance ρ. -/
structure Step (f : ℝ → ℝ) (θ ρ η u v : ℝ) : Prop where
  left : ∀ y ∈ Ioo (θ-ρ) θ, |f y - u| ≤ η
  right : ∀ y ∈ Ioo θ (θ+ρ), |f y - v| ≤ η
  zero_le : 0 ≤ θ - ρ
  le_one : θ + ρ ≤ 1

theorem bin_interval {g : ℝ → ℝ} (h0 : 0 ≤ θ - b) (hb : 0 ≤ b) (h1 : θ + b ≤ 1)
    (hg : Integrable g unitVol) :
    ∫ x, ind (θ-b, θ+b) x * g x ∂unitVol = ∫ r in (0:ℝ)..b, (g (θ+r) + g (θ-r)) := by
  have hii : IntervalIntegrable g volume (θ-b) (θ+b) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact IntegrableOn.mono_set hg (Ioc_subset_Ioc h0 h1)
  have e1 : ∫ x, ind (θ-b, θ+b) x * g x ∂unitVol = ∫ x in (θ-b)..(θ+b), g x := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc, unitVol,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (θ-b), Measure.ae_ne volume (θ+b)] with x hx hx'
    by_cases a2 : x ∈ Ioo (θ-b) (θ+b)
    · have a1 : x ∈ Ioc (0:ℝ) 1 := ⟨h0.trans_lt a2.1, a2.2.le.trans h1⟩
      have a3 : x ∈ Ico (θ-b) (θ+b) := ⟨a2.1.le, a2.2⟩
      have a4 : x ∈ Ioc (θ-b) (θ+b) := ⟨a2.1, a2.2.le⟩
      rw [indicator_of_mem a1, indicator_of_mem a4, ind, indicator_of_mem a3, one_mul]
    · have a3 : x ∉ Ico (θ-b) (θ+b) := fun h => a2 ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩
      have a4 : x ∉ Ioc (θ-b) (θ+b) := fun h => a2 ⟨h.1, lt_of_le_of_ne h.2 hx'⟩
      rw [indicator_of_notMem a4]
      refine indicator_apply_eq_zero.2 fun _ => ?_
      rw [ind, indicator_of_notMem a3, zero_mul]
  have hs1 : IntervalIntegrable g volume (θ-b) θ := hii.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith))
  have hs2 : IntervalIntegrable g volume θ (θ+b) := hii.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl)
  have r1 : IntervalIntegrable (fun r => g (θ+r)) volume 0 b := by
    have := hs2.comp_add_left θ; simpa using this
  have r2 : IntervalIntegrable (fun r => g (θ-r)) volume 0 b := by
    have := (hs1.comp_sub_left θ).symm; simpa using this
  rw [e1, intervalIntegral.integral_add r1 r2, intervalIntegral.integral_comp_add_left g θ,
    intervalIntegral.integral_comp_sub_left g θ, ← intervalIntegral.integral_add_adjacent_intervals hs1 hs2]
  simp only [add_zero, sub_zero]; ring

/-- The rise of the smoothed density across the jump. -/
theorem Nice.rise (h : Nice f ψ Θ M) (hs : Step f θ ρ η u v) (hη : 0 ≤ η) (hd : |v - u| ≤ M) (hb : 0 < b)
    (hbρ : b < ρ) (hr : 0 ≤ r) (hrb : r ≤ b) :
    (v-u) * (sm b f (θ+r) - sm b f (θ-r)) ≤ 0.8*(v-u)^2*(r/b) + 2*η*M + M^2*(b/(ρ-b)) := by
  have hM := h.M_nonneg
  set d := v - u with hdd
  have i (x : ℝ) := sm_int h.meas h.abs_bd b x
  let S : Set ℝ := {z | |z| ≤ r/b}
  let T : Set ℝ := {z | (ρ-b)/b ≤ |z|}
  have mS : MeasurableSet S := measurableSet_le continuous_abs.measurable measurable_const
  have mT : MeasurableSet T := measurableSet_le measurable_const continuous_abs.measurable
  have iS : Integrable (S.indicator fun _ => d^2) stdNormal := (integrable_const _).indicator mS
  have iT : Integrable (T.indicator fun _ => M^2) stdNormal := (integrable_const _).indicator mT
  have e1 : d * (sm b f (θ+r) - sm b f (θ-r)) =
      ∫ z, d * (f (fold (θ+r-b*z)) - f (fold (θ-r-b*z))) ∂stdNormal := by
    rw [integral_const_mul, integral_sub (i _) (i _)]; rfl
  have hna : NullSingletonClass stdNormal := nullSingletonClass_gaussianReal one_ne_zero
  have dbd (x : ℝ) (hx : |x| ≤ 2*η) : d * x ≤ 2*η*M := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul hd hx (abs_nonneg _) hM).trans_eq (by ring)
  have ptw : ∀ᵐ z ∂stdNormal, d * (f (fold (θ+r-b*z)) - f (fold (θ-r-b*z))) ≤
      S.indicator (fun _ => d^2) z + T.indicator (fun _ => M^2) z + 2*η*M := by
    filter_upwards [Measure.ae_ne stdNormal (r/b), Measure.ae_ne stdNormal (-(r/b))] with z z1 z2
    have nS : 0 ≤ S.indicator (fun _ => d^2) z := indicator_nonneg (fun _ _ => sq_nonneg _) _
    have nT : 0 ≤ T.indicator (fun _ => M^2) z := indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hηM : 0 ≤ 2*η*M := by positivity
    by_cases hz : z ∈ T
    · have : T.indicator (fun _ => M^2) z = M^2 := indicator_of_mem hz _
      have h3 : d * (f (fold (θ+r-b*z)) - f (fold (θ-r-b*z))) ≤ M^2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, sq]
        exact mul_le_mul hd (h.diff_le _ _) (abs_nonneg _) hM
      linarith
    · have hz' : |z| < (ρ-b)/b := not_le.1 hz
      rw [lt_div_iff₀ hb] at hz'
      have h4 : |b*z| < ρ - b := by rw [abs_mul, abs_of_pos hb]; linarith
      rw [abs_lt] at h4
      have fid (x : ℝ) (h1 : θ - ρ ≤ x) (h2 : x ≤ θ + ρ) : fold x = x :=
        fold_id ⟨hs.zero_le.trans h1, h2.trans hs.le_one⟩
      rw [fid (θ+r-b*z) (by linarith) (by linarith), fid (θ-r-b*z) (by linarith) (by linarith)]
      by_cases hzS : z ∈ S
      · have : S.indicator (fun _ => d^2) z = d^2 := indicator_of_mem hzS _
        have h5 : |z| < r/b := lt_of_le_of_ne hzS fun he => by
          rcases abs_choice z with h | h <;> rw [h] at he
          · exact z1 he
          · exact z2 (by linarith)
        rw [lt_div_iff₀ hb] at h5
        have h6 : |b*z| < r := by rw [abs_mul, abs_of_pos hb]; linarith
        rw [abs_lt] at h6
        have a1 := abs_le.1 (hs.right (θ+r-b*z) ⟨by linarith, by linarith⟩)
        have a2 := abs_le.1 (hs.left (θ-r-b*z) ⟨by linarith, by linarith⟩)
        have a3 := dbd (f (θ+r-b*z) - f (θ-r-b*z) - d) (by rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
        have : d * (f (θ+r-b*z) - f (θ-r-b*z)) = d*(f (θ+r-b*z) - f (θ-r-b*z) - d) + d^2 := by ring
        linarith
      · have h5 : r/b < |z| := not_le.1 hzS
        rw [div_lt_iff₀ hb] at h5
        have h6 : r < |b*z| := by rw [abs_mul, abs_of_pos hb]; linarith
        have h7 := dbd (f (θ+r-b*z) - f (θ-r-b*z)) (by
          rcases lt_abs.1 h6 with h7 | h7
          · have a1 := abs_le.1 (hs.left (θ+r-b*z) ⟨by linarith, by linarith⟩)
            have a2 := abs_le.1 (hs.left (θ-r-b*z) ⟨by linarith, by linarith⟩)
            rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
          · have a1 := abs_le.1 (hs.right (θ+r-b*z) ⟨by linarith, by linarith⟩)
            have a2 := abs_le.1 (hs.right (θ-r-b*z) ⟨by linarith, by linarith⟩)
            rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
        linarith
  rw [e1]
  refine (integral_mono_ae (((i _).sub (i _)).const_mul d) ((iS.add iT).add (integrable_const _)) ptw).trans ?_
  have iST : Integrable (fun z => S.indicator (fun _ => d^2) z + T.indicator (fun _ => M^2) z) stdNormal := iS.add iT
  change ∫ z, (S.indicator (fun _ => d^2) z + T.indicator (fun _ => M^2) z + 2*η*M) ∂stdNormal ≤ _
  rw [integral_add iST (integrable_const _), integral_add iS iT, integral_indicator_const _ mS,
    integral_indicator_const _ mT]
  simp only [smul_eq_mul, integral_const, probReal_univ, one_mul]
  have n1 := mul_le_mul_of_nonneg_right (normal_near (s := r/b) (by positivity)) (sq_nonneg d)
  have n2 := mul_le_mul_of_nonneg_right (normal_far (s := (ρ-b)/b) (div_pos (by linarith) hb)) (sq_nonneg M)
  rw [one_div_div] at n2
  linarith

/-- **The bin across a jump.** -/
theorem Nice.gap_jump (h : Nice f ψ Θ M) (hs : Step f θ ρ η u v) (hη : 0 ≤ η) (hd : |v - u| ≤ M) (hb : 0 < b)
    (hbρ : b < ρ) :
    binGap f b (θ-b, θ+b) ≤ b * (-(v-u)^2/10 + 12*η*M + M^2*(b/(ρ-b))) := by
  have hM := h.M_nonneg
  have h0 : 0 ≤ θ - b := by linarith [hs.zero_le]
  have h1 : θ + b ≤ 1 := by linarith [hs.le_one]
  set d := v - u with hdd
  set m := binMean f (θ-b, θ+b) with hm
  -- the mean
  have hfi : IntervalIntegrable (fun r => f (θ+r) + f (θ-r)) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    have : IsFiniteMeasure (volume.restrict (Ioc 0 b)) := ⟨by simp⟩
    refine Integrable.of_bound (C := M+M) ?_ (ae_of_all _ fun r => (norm_add_le _ _).trans (add_le_add (h.abs_bd _) (h.abs_bd _)))
    exact ((h.meas.comp (measurable_const.add measurable_id)).add (h.meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hmn : |m - (u+v)/2| ≤ η := by
    have e1 : m = (∫ r in (0:ℝ)..b, (f (θ+r) + f (θ-r))) * (2*b)⁻¹ := by
      rw [hm, binMean, bin_interval h0 hb.le h1 h.f_int]
      congr 2; ring
    have key : ∀ r ∈ Ioo 0 b, u + v - 2*η ≤ f (θ+r) + f (θ-r) ∧ f (θ+r) + f (θ-r) ≤ u + v + 2*η := by
      intro r hr
      have a1 := abs_le.1 (hs.right (θ+r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      have a2 := abs_le.1 (hs.left (θ-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have k1 := intervalIntegral.integral_mono_on_of_le_Ioo hb.le (_root_.intervalIntegrable_const (c := u+v-2*η)) hfi fun r hr => (key r hr).1
    have k2 := intervalIntegral.integral_mono_on_of_le_Ioo hb.le hfi (_root_.intervalIntegrable_const (c := u+v+2*η)) fun r hr => (key r hr).2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at k1 k2
    rw [e1, ← div_eq_mul_inv, abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  have hsm := sm_mem h.meas (fun y => ⟨h.nonneg y, h.le y⟩) b
  have hmM : m ∈ Icc 0 M := by
    have := h.mean_near (e := (θ-b,θ+b)) h0 (by simp only; linarith) h1 (o := M/2) (c := M/2) fun y _ => by
      rw [abs_le]; constructor <;> linarith [h.nonneg y, h.le y]
    rw [abs_le] at this
    constructor <;> linarith [this.1, this.2]
  unfold binGap
  rw [bin_interval h0 hb.le h1 (h.gap_int b _), ← hm]
  -- one pair of points
  have pt : ∀ r ∈ Ioo 0 b, ((m - sm b f (θ+r))^2 - (sm b f (θ+r) - f (θ+r))^2) +
      ((m - sm b f (θ-r))^2 - (sm b f (θ-r) - f (θ-r))^2) ≤
      (0.8*d^2/b) * r + (-d^2/2 + 12*η*M + M^2*(b/(ρ-b))) := by
    intro r hr
    have hR := h.rise hs hη hd hb hbρ hr.1.le hr.2.le
    have a1 := abs_le.1 (hs.right (θ+r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    have a2 := abs_le.1 (hs.left (θ-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
    have a3 := abs_le.1 hmn
    set F := f (θ+r); set G := f (θ-r); set P := sm b f (θ+r); set Q := sm b f (θ-r)
    have pr {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : x*y ≤ X*Y :=
      (le_abs_self _).trans ((abs_mul x y).trans_le (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)))
    have b1 : |m - F + d/2| ≤ 2*η := by rw [abs_le]; constructor <;> linarith
    have b2 : |m - G - d/2| ≤ 2*η := by rw [abs_le]; constructor <;> linarith
    have c1 : |m + F - 2*P| ≤ 2*M := by
      rw [abs_le]; constructor <;> linarith [hmM.1, hmM.2, h.nonneg (θ+r), h.le (θ+r), (hsm (θ+r)).1, (hsm (θ+r)).2]
    have c2 : |m + G - 2*Q| ≤ 2*M := by
      rw [abs_le]; constructor <;> linarith [hmM.1, hmM.2, h.nonneg (θ-r), h.le (θ-r), (hsm (θ-r)).1, (hsm (θ-r)).2]
    have c3 : |G - F + d| ≤ 2*η := by rw [abs_le]; constructor <;> linarith
    have hd2 : |d/2| ≤ M/2 := by rw [abs_div, abs_two]; linarith
    have q1 := pr b1 c1
    have q2 := pr b2 c2
    have q3 := pr hd2 c3
    have e : ((m - P)^2 - (P - F)^2) + ((m - Q)^2 - (Q - G)^2) =
        (m - F + d/2)*(m + F - 2*P) + (m - G - d/2)*(m + G - 2*Q) + d/2*(G - F + d) - d^2/2 + d*(P - Q) := by ring
    have e2 : 0.8*d^2/b*r = 0.8*d^2*(r/b) := by ring
    have : 0 ≤ η*M := by positivity
    rw [e, e2]; linarith
  have gi := h.gap_int b m
  have li : IntervalIntegrable (fun r => (0.8*d^2/b) * r + (-d^2/2 + 12*η*M + M^2*(b/(ρ-b)))) volume 0 b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have gp : IntervalIntegrable (fun r => ((m - sm b f (θ+r))^2 - (sm b f (θ+r) - f (θ+r))^2) +
      ((m - sm b f (θ-r))^2 - (sm b f (θ-r) - f (θ-r))^2)) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    have : IsFiniteMeasure (volume.restrict (Ioc 0 b)) := ⟨by simp⟩
    have ms := sm_meas h.meas b
    have mg : Measurable fun x => (m - sm b f x)^2 - (sm b f x - f x)^2 :=
      ((measurable_const.sub ms).pow_const 2).sub ((ms.sub h.meas).pow_const 2)
    have bg (x : ℝ) : ‖(m - sm b f x)^2 - (sm b f x - f x)^2‖ ≤ M^2 := by
      have s1 : (m - sm b f x)^2 ≤ M^2 := sq_le_sq' (by linarith [hmM.1, (hsm x).2]) (by linarith [hmM.2, (hsm x).1])
      have s2 : (sm b f x - f x)^2 ≤ M^2 := sq_le_sq' (by linarith [h.le x, (hsm x).1]) (by linarith [h.nonneg x, (hsm x).2])
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [sq_nonneg (m - sm b f x), sq_nonneg (sm b f x - f x)]
    refine Integrable.of_bound (C := M^2+M^2) ?_ (ae_of_all _ fun r => (norm_add_le _ _).trans (add_le_add (bg _) (bg _)))
    exact ((mg.comp (measurable_const.add measurable_id)).add (mg.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  refine (intervalIntegral.integral_mono_on_of_le_Ioo hb.le gp li pt).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add (by exact (by fun_prop : Continuous _).intervalIntegrable _ _)
    (_root_.intervalIntegrable_const), intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp
  ring

end OracleCount.PilotJump
