import RandomCuts.Samples
import RandomCuts.Main

/-! # The constant of random candidates holds for samples

Greedy splitting with M random candidates per bin, started from equal bins of width n^{-1/3} times a
slowly growing factor, has the mean loss C_M J n^{-2/3}, for every density in H¹[0,1]. The constant
C_M is that of the Brownian model. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts
open SharpRisk GeneralPilot

variable {f g : ℝ → ℝ} {x L α β A : ℝ} {n k M : ℕ}

theorem mean_linear (hM : 1 ≤ M) : ∃ K, 0 < K ∧ ∀ l, 0 < l → meanCost M l ≤ K*(1+l) := by
  have h := (greedyConst_spec hM).2.eventually_lt_const (lt_add_one _)
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  have hc : 0 < greedyConst M hM := by linarith [(greedyConst_spec hM).1]
  set Y := max X 1
  have hY : 1 ≤ Y := le_max_right _ _
  refine ⟨(greedyConst M hM + 1) + (Y^3/12+1), by positivity, fun l hl => ?_⟩
  have hY3 : 0 ≤ Y^3/12 := by positivity
  rcases le_total Y l with h1 | h1
  · have h2 := (div_lt_iff₀ hl).mp (hX l ((le_max_left _ _).trans h1))
    nlinarith
  · have h2 : meanCost M l ≤ l^3/12+1 := by
      rw [(mean_ok hl).1]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_ok hl).2
    have h3 : l^3 ≤ Y^3 := by gcongr
    nlinarith

/-- The slope at which the local interval has length A ρ. -/
def rho (b v : ℝ) : ℝ := (b^2/v)^(1/3:ℝ)

theorem rho_cube {b v : ℝ} (hv : 0 < v) : rho b v^3 = b^2/v := by
  rw [rho, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem rho_mul {b v : ℝ} (hv : 0 < v) : v * rho b v = (v*|b|)^(2/3:ℝ) := by
  have h0 : 0 ≤ v * rho b v := mul_nonneg hv.le (Real.rpow_nonneg (by positivity) _)
  have h1 : (v*rho b v)^3 = (v*|b|)^2 := by
    rw [mul_pow, rho_cube hv, mul_pow, sq_abs]; field_simp
  have h2 : (v*|b|)^(2/3:ℝ) = ((v*|b|)^2)^(1/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [h2, ← h1, ← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num

/-- One point of the density, starting from bins of width A. -/
theorem model_eq {b v : ℝ} (hA : 0 < A) (hv : 0 < v) (hb : b ≠ 0) :
    1/A * modelCost M (A^3*b^2) v = (v*|b|)^(2/3:ℝ) * (meanCost M (A*rho b v) / (A*rho b v)) := by
  have hr : 0 < rho b v := Real.rpow_pos_of_pos (by positivity) _
  rw [modelCost_eq (l := A*rho b v) (by positivity) hv (by rw [mul_pow, rho_cube hv]; field_simp), ← rho_mul hv]
  field_simp

theorem model_zero {b v : ℝ} (hA : 0 < A) (hv : 0 ≤ v) (h : b = 0 ∨ v = 0) (h' : v = 0 → b = 0) :
    0 ≤ 1/A * modelCost M (A^3*b^2) v ∧ 1/A * modelCost M (A^3*b^2) v ≤ v/A ∧ (v*|b|)^(2/3:ℝ) = 0 := by
  have hb : b = 0 := h.elim id h'
  have := modelCost_mem (M := M) (α := A^3*b^2) (β := v) (by positivity) hv
  refine ⟨mul_nonneg (by positivity) this.1, ?_, by rw [hb]; simp⟩
  have h2 := mul_le_mul_of_nonneg_left this.2 (show 0 ≤ 1/A by positivity)
  refine h2.trans_eq ?_
  rw [hb]; ring

theorem slope_zero (hD : Dens f g) (hd : HasDerivAt f (g x) x) (h : f x = 0) : g x = 0 := by
  have hm : IsLocalMin f x := Eventually.of_forall fun y => by rw [h]; exact hD.nonneg y
  exact hm.hasDerivAt_eq_zero hd

/-- The limit of the mean loss when the starting bins have width A n^{-1/3}. -/
def startLimit (M : ℕ) (f g : ℝ → ℝ) (A : ℝ) : ℝ := 1/A * ∫ x in (0:ℝ)..1, modelCost M (A^3*g x^2) (f x)

theorem startLimit_tendsto (hD : Dens f g) (hM : 1 ≤ M) (hg : Measurable g) :
    Tendsto (startLimit M f g) atTop (𝓝 (greedyConst M hM * ∫ x in (0:ℝ)..1, (f x*|g x|)^(2/3:ℝ))) := by
  obtain ⟨K, hK, hKl⟩ := mean_linear hM
  have hC := (greedyConst_spec hM).2
  have hf : Integrable f unitVol := ((hD.cont.intervalIntegrable 0 1).1 : IntegrableOn f (Ioc 0 1) volume)
  have hg2 : Integrable (fun x => g x ^ 2) unitVol :=
    ((hD.sq 0 1).1 : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) volume)
  have hf2 : Integrable (fun x => f x ^ 2) unitVol :=
    (((hD.cont.pow 2).intervalIntegrable 0 1).1 : IntegrableOn (fun x => f x ^ 2) (Ioc 0 1) volume)
  have hJ : Integrable (fun x => (f x*|g x|)^(2/3:ℝ)) unitVol := by
    refine ((integrable_const (1:ℝ)).add (hf2.add hg2)).mono'
      ((hD.cont.measurable.mul (continuous_abs.measurable.comp hg)).pow_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h0 : 0 ≤ f x*|g x| := mul_nonneg (hD.nonneg x) (abs_nonneg _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
    have h1 : (f x*|g x|)^(2/3:ℝ) ≤ 1 + f x*|g x| := by
      rcases le_total (f x*|g x|) 1 with h | h
      · linarith [Real.rpow_le_one h0 h (by norm_num : (0:ℝ) ≤ 2/3)]
      · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2/3:ℝ) ≤ 1)
        rw [Real.rpow_one] at this; linarith
    refine h1.trans ?_
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f x - |g x|), sq_abs (g x), sq_nonneg (f x), sq_nonneg (g x)]
  have mm (A : ℝ) : Measurable fun x => modelCost M (A^3*g x^2) (f x) := by
    have h1 : Measurable fun q : (ℝ × Tree (Fin M → ℝ)) × Penalised.Local.Path =>
        lastCost (mix (A^3*g q.1.1^2) (f q.1.1) q.2) q.1.2 0 1 := by
      refine lastCost_joint (K := fun q : (ℝ × Tree (Fin M → ℝ)) × Penalised.Local.Path =>
        mix (A^3*g q.1.1^2) (f q.1.1) q.2) (fun u v hu hv => ?_) (measurable_snd.comp measurable_fst) 0 1
      have ev {φ : (ℝ × Tree (Fin M → ℝ)) × Penalised.Local.Path → ℝ} (h : Measurable φ) :
          Measurable fun o : (ℝ × Tree (Fin M → ℝ)) × Penalised.Local.Path => o.2 (φ o) := BrownianRange.eval_joint.comp (h.prodMk measurable_snd)
      have a1 : Measurable fun q : (ℝ × Tree (Fin M → ℝ)) × Penalised.Local.Path => g q.1.1 :=
        hg.comp (measurable_fst.comp measurable_fst)
      have a2 : Measurable fun q : (ℝ × Tree (Fin M → ℝ)) × Penalised.Local.Path => f q.1.1 :=
        hD.cont.measurable.comp (measurable_fst.comp measurable_fst)
      exact (((((a1.pow_const 2).const_mul _).mul ((hv.sub hu).pow_const 3))).div_const 12).add
        ((a2.mul (((ev hv).sub (ev hu)).pow_const 2)).div (hv.sub hu))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right' (ν := cutLaw M)).measurable
  have e (A : ℝ) : startLimit M f g A = ∫ x, 1/A * modelCost M (A^3*g x^2) (f x) ∂unitVol := by
    rw [startLimit, intervalIntegral.integral_of_le zero_le_one, integral_const_mul]; rfl
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  change Tendsto _ _ (𝓝 (∫ x, greedyConst M hM * (f x*|g x|)^(2/3:ℝ) ∂unitVol))
  refine Tendsto.congr (fun A => (e A).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => K*(f x*|g x|)^(2/3:ℝ) + (K+1)*f x) (Eventually.of_forall fun A => ((mm A).const_mul _).aestronglyMeasurable)
    ?_ ((hJ.const_mul K).add (hf.const_mul (K+1))) ?_
  · filter_upwards [eventually_ge_atTop 1] with A hA
    filter_upwards [ae_hasDeriv hD] with x hx
    have hA0 : 0 < A := by linarith
    have hJ0 : 0 ≤ (f x*|g x|)^(2/3:ℝ) := Real.rpow_nonneg (mul_nonneg (hD.nonneg x) (abs_nonneg _)) _
    have hm := (modelCost_mem (M := M) (α := A^3*g x^2) (β := f x) (by positivity) (hD.nonneg x)).1
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hm)]
    have hv := hD.nonneg x
    by_cases h : g x = 0 ∨ f x = 0
    · have h1 := (model_zero (M := M) hA0 hv h (slope_zero hD hx.2.1)).2.1
      have h2 : f x/A ≤ f x := div_le_self hv hA
      nlinarith [mul_nonneg hK.le hJ0, mul_nonneg hK.le hv]
    · push Not at h
      have hv' := lt_of_le_of_ne hv (Ne.symm h.2)
      have hr : 0 < rho (g x) (f x) := Real.rpow_pos_of_pos (by have := h.1; positivity) _
      rw [modelCost_eq (l := A*rho (g x) (f x)) (by positivity) hv' (by rw [mul_pow, rho_cube hv']; field_simp),
        ← rho_mul hv']
      have h1 := hKl (A*rho (g x) (f x)) (by positivity)
      calc 1/A*(f x*meanCost M (A*rho (g x) (f x))) ≤ 1/A*(f x*(K*(1+A*rho (g x) (f x)))) := by gcongr
        _ = K*(f x/A) + K*(f x*rho (g x) (f x)) := by field_simp
        _ ≤ K*f x + K*(f x*rho (g x) (f x)) := by gcongr; exact div_le_self hv hA
        _ ≤ _ := by linarith
  · filter_upwards [ae_hasDeriv hD] with x hx
    have hv := hD.nonneg x
    by_cases h : g x = 0 ∨ f x = 0
    · rw [(model_zero (M := M) one_pos hv h (slope_zero hD hx.2.1)).2.2, mul_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun A : ℝ => f x/A) atTop (𝓝 0)) ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with A hA
        exact (model_zero (M := M) hA hv h (slope_zero hD hx.2.1)).1
      · filter_upwards [eventually_gt_atTop 0] with A hA
        exact (model_zero (M := M) hA hv h (slope_zero hD hx.2.1)).2.1
    · push Not at h
      have hv' := lt_of_le_of_ne hv (Ne.symm h.2)
      have hr : 0 < rho (g x) (f x) := Real.rpow_pos_of_pos (by have := h.1; positivity) _
      have h1 := (hC.comp (tendsto_id.atTop_mul_const hr)).const_mul ((f x*|g x|)^(2/3:ℝ))
      rw [mul_comm (_^(2/3:ℝ)) (greedyConst M hM)] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with A hA
      exact (model_eq hA hv' h.1).symm

/-- The mean loss from k equal bins of width about A n^{-1/3}. -/
theorem start_at (hD : Dens f g) {k : ℕ → ℕ} (hk : ∀ n, 0 < k n) (hA : 0 < A)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)/k n) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * startRisk M f n (k n)) atTop (𝓝 (startLimit M f g A)) := by
  have hroot : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (k n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 (1/A)) := by
    have := h.inv₀ hA.ne'
    simpa only [inv_div, one_div] using this
  have hkR : Tendsto (fun n => (k n:ℝ)) atTop atTop := by
    refine (hinv.pos_mul_atTop (by positivity) hroot).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    field_simp
  have hk' : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.mp hkR
  have hc : Tendsto (fun n : ℕ => (n:ℝ)/(k n:ℝ)^3) atTop (𝓝 (A^3)) := by
    refine (h.pow 3).congr fun n => ?_
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  refine (hinv.mul (startRisk_limit (M := M) hD hk (pow_pos hA 3) hk' hc)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (0:ℝ) < k n := by exact_mod_cast hk n
  have h2 : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  have h3 : (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) = n := by rw [← Real.rpow_add hn']; norm_num
  have h4 : (k n:ℝ)/(n:ℝ)^(1/3:ℝ) * (n*startRisk M f n (k n)/k n) = n*startRisk M f n (k n)/(n:ℝ)^(1/3:ℝ) := by
    field_simp
  rw [h4, div_eq_iff h2.ne', mul_right_comm, h3]

end OracleCount.RandomCuts
