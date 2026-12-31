import LossWeight.Density

/-! # Weights without flat parts

If v f takes no positive value on a set of positive measure, then G* has no corners
(`priceW_deriv`). For a general weight v this can fail, as for v = 1/f. But then v (1 + c x) has the
property for all c outside a countable set, since the level sets for two values of c share at most
one point (`exists_generic`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.LossWeight
open GeneralPilot SharpRisk Budget

variable {v f g : ℝ → ℝ} {a b t x l : ℝ}

/-- No positive value of v f has positive measure. -/
def Generic (v f : ℝ → ℝ) : Prop := ∀ y : ℝ, 0 < y → unitVol {x | v x * f x = y} = 0

/-- The weight v (1 + c x), constant in x outside [0,1] apart from v. -/
def tilt (v : ℝ → ℝ) (c x : ℝ) : ℝ := v x * (1 + c * max 0 (min x 1))

theorem tilt_bounds {c : ℝ} (hc : 0 ≤ c) (hv : Weight v a b) (x : ℝ) :
    v x ≤ tilt v c x ∧ tilt v c x ≤ (1+c) * v x := by
  have h1 := clip_mem x
  have h2 := hv.pos' x
  have h3 : 0 ≤ c * max 0 (min x 1) := mul_nonneg hc h1.1
  have h4 : c * max 0 (min x 1) ≤ c := mul_le_of_le_one_right hc h1.2
  unfold tilt
  constructor <;> nlinarith

theorem tilt_weight {c : ℝ} (hc : 0 ≤ c) (hv : Weight v a b) :
    Weight (tilt v c) a ((1+c)*b) where
  cont := hv.cont.mul (by fun_prop)
  pos := hv.pos
  ge x := (hv.ge x).trans (tilt_bounds hc hv x).1
  le x := (tilt_bounds hc hv x).2.trans (mul_le_mul_of_nonneg_left (hv.le x) (by linarith))

theorem exists_generic (hv : Weight v a b) (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c, 0 < c ∧ c < δ ∧ Generic (tilt v c) f := by
  by_contra! hno
  have h1 (c : Ioo 0 δ) : ∃ y : ℝ, 0 < y ∧ 0 < unitVol {x | tilt v c x * f x = y} := by
    have h := hno c c.2.1 c.2.2
    unfold Generic at h
    push Not at h
    obtain ⟨y, hy, h2⟩ := h
    exact ⟨y, hy, pos_iff_ne_zero.2 h2⟩
  choose y hy hpos using h1
  have hcont (c : ℝ) : Continuous (tilt v c) := hv.cont.mul (by fun_prop)
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := unitVol)
    (As := fun c : Ioo 0 δ => {x | tilt v c x * f x = y c})
    (fun c => (measurableSet_eq_fun ((hcont c).mul hf).measurable
      measurable_const).nullMeasurableSet) (fun c d hcd => by
      have hcd' : (c:ℝ) ≠ d := fun h => hcd (Subtype.ext h)
      change unitVol _ = 0
      rw [← nonpos_iff_eq_zero]
      have hne : (c:ℝ) * y d - d * y c ≠ 0 ∨ y c ≠ y d := by
        by_contra! h
        obtain ⟨h1, h2⟩ := h
        rw [← h2, ← sub_mul] at h1
        exact (mul_ne_zero (sub_ne_zero.2 hcd') (hy c).ne') h1
      have hsub : ∀ᵐ x ∂unitVol, x ∉ ({x | tilt v c x * f x = y c} ∩
          {x | tilt v d x * f x = y d}) := by
        have h0 : ∀ᵐ x ∂unitVol, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
        filter_upwards [h0, ae_restrict_of_ae (Measure.ae_ne volume
          ((y c - y d) / (c * y d - d * y c)))] with x hx hx1 ⟨h1, h2⟩
        have hx2 : max 0 (min x 1) = x := by rw [min_eq_left hx.2, max_eq_right hx.1.le]
        simp only [mem_ofPred_eq, tilt, hx2] at h1 h2
        have h3 : x * (c * y d - d * y c) = y c - y d := by
          rw [← h1, ← h2]
          ring
        by_cases h4 : (c:ℝ) * y d - d * y c = 0
        · rw [h4, mul_zero] at h3
          exact hne.elim (fun h => h h4) fun h => h (sub_eq_zero.1 h3.symm)
        · exact hx1 (by rw [← h3, mul_div_cancel_right₀ _ h4])
      exact (measure_eq_zero_iff_ae_notMem.2 hsub).le)
  have h2 : (Ioo 0 δ).Countable := by
    rw [← countable_coe_iff, ← countable_univ_iff]
    exact hc.mono fun c _ => hpos c
  have h3 := h2.measure_zero volume
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h3
  linarith

/-- The integral of `dW` is differentiable at each positive price, if v f has no flat parts. -/
theorem dW_deriv (hv : Weight v a b) (hD : Dens f g) (hg : Generic v f) (ht : 0 < t) :
    DifferentiableAt ℝ (fun s => ∫ x, dW v f g s x ∂unitVol) t := by
  let S : Set ℝ := {x ∈ Ioi (0:ℝ) | ¬ DifferentiableAt ℝ priceP x}
  have hS : S.Countable := concave_corners priceP_concave
  have h0 : ∀ᵐ x ∂unitVol, ∀ s ∈ S, v x * f x ≠ t/s :=
    (ae_ball_iff hS).2 fun s hs => measure_eq_zero_iff_ae_notMem.1 (hg (t/s) (div_pos ht hs.1))
  have hdiff : ∀ᵐ x ∂unitVol, DifferentiableAt ℝ (fun s => dW v f g s x) t := by
    filter_upwards [h0, GridGeneral.level_one hD 0] with x h1 h2
    rcases (hD.nonneg x).eq_or_lt with h3 | h3
    · have h4 : (fun s => dW v f g s x) = fun _ => 0 := by
        funext s
        rw [dW, priceD, h2 h3.symm, abs_zero, mul_zero, Real.zero_rpow (by norm_num), zero_mul,
          mul_zero]
      rw [h4]
      exact differentiableAt_const _
    have hp := hv.pos' x
    have h4 : DifferentiableAt ℝ priceP (t / v x / f x) := by
      by_contra h5
      have h6 : v x * f x = t / (t / v x / f x) := by
        rw [div_div, div_div_eq_mul_div, mul_div_cancel_left₀ _ ht.ne']
      exact h1 _ ⟨div_pos (div_pos ht hp) h3, h5⟩ h6
    have h6 : HasDerivAt (fun s : ℝ => s / v x / f x) (1 / v x / f x) t :=
      ((hasDerivAt_id t).div_const _).div_const _
    have h7 := (h4.hasDerivAt.comp t h6).differentiableAt
    exact (h7.const_mul _).const_mul _
  have hd : ∀ᵐ x ∂unitVol, HasDerivAt (fun s => dW v f g s x)
      (deriv (fun s => dW v f g s x) t) t := hdiff.mono fun x hx => hx.hasDerivAt
  have hint {s : ℝ} (hs : 0 ≤ s) := dW_integrable hv hD hs
  have h2t : (0:ℝ) ≤ 2*t := by positivity
  have hlim : Tendsto (fun k : ℕ => t + 1/((k:ℝ)+1)) atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
    · have : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
      exact ne_of_gt (lt_add_of_pos_right t this)
  have hmeas : AEStronglyMeasurable (fun x => deriv (fun s => dW v f g s x) t) unitVol := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (k : ℕ) x => slope (fun s => dW v f g s x) t (t + 1/((k:ℝ)+1))) (fun k => ?_)
      (hd.mono fun x hx => (hasDerivAt_iff_tendsto_slope.mp hx).comp hlim)
    have hk : (0:ℝ) ≤ t + 1/((k:ℝ)+1) := by positivity
    simp only [slope_def_field]
    exact (((hint hk).sub (hint ht.le)).div_const _).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_lip (μ := unitVol)
    (F := fun s x => dW v f g s x) (s := Ioo (t/2) (2*t))
    (bound := fun x => dW v f g (2*t) x / (t/2))
    (Ioo_mem_nhds (half_lt_self ht) (by linarith))
    (by filter_upwards [Ioi_mem_nhds ht] with s hs using
      (hint (le_of_lt hs)).aestronglyMeasurable) (hint ht.le) hmeas
    (ae_of_all _ fun x => by
      have hb : 0 ≤ dW v f g (2*t) x / (t/2) :=
        div_nonneg (dW_nonneg hv hD h2t x) (half_pos ht).le
      refine LipschitzOnWith.of_dist_le_mul fun r hr s hs => ?_
      rw [Real.coe_nnabs, abs_of_nonneg hb, Real.dist_eq, Real.dist_eq]
      have hc {r s : ℝ} (hr : r ∈ Ioo (t/2) (2*t)) (hs : s ∈ Ioo (t/2) (2*t)) (hrs : r ≤ s) :=
        concave_chord (dW_concave hv hD x) (dW_mono hv hD x) (dW_nonneg hv hD le_rfl x) ht
          hr hs hrs
      rcases le_total r s with h1 | h1
      · rw [abs_sub_comm, abs_sub_comm r s]; exact hc hr hs h1
      · exact hc hs hr h1)
    ((hint h2t).div_const _) hd
  exact key.2.differentiableAt

/-- **G* is differentiable** at each positive price, if v f has no flat parts. -/
theorem priceW_deriv (hv : Weight v a b) (h : H1Density f) (hg : Generic v (ext f)) (ht : 0 < t) :
    DifferentiableAt ℝ (priceW v f) t := dW_deriv hv h.dens hg ht

/-- At a positive maximizer of G*(t) - l t the derivative of G* is l. -/
theorem priceW_slope (hv : Weight v a b) (h : H1Density f) (hg : Generic v (ext f)) (ht : 0 < t)
    (hm : ∀ s, 0 ≤ s → priceW v f s - l*s ≤ priceW v f t - l*t) : HasDerivAt (priceW v f) l t := by
  have h1 := (priceW_deriv hv h hg ht).hasDerivAt
  have h2 : HasDerivAt (fun s => priceW v f s - l*s) (deriv (priceW v f) t - l) t := by
    have h3 := h1.sub ((hasDerivAt_id t).const_mul l)
    rw [mul_one] at h3
    exact h3
  have h3 : IsLocalMax (fun s => priceW v f s - l*s) t := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hm s (le_of_lt hs)
  have h4 := h3.hasDerivAt_eq_zero h2
  rwa [sub_eq_zero.mp h4] at h1

end OracleCount.LossWeight
