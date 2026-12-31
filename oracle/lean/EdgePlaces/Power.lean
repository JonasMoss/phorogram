module

public import ScoreWeight.Base
import Mathlib.Tactic

/-! # The best density of edges when the excess is a power

Let θ = (f'²/f)^(1/3), and let l ρ be the number of edges per unit of length. There are r = l ρ/θ of
them per natural length. `powerLoss` is ∫ θ f r^(-p), with values in [0,∞]: it is infinite where
θ > 0 and ρ = 0, and there is no cost where θ = 0.

* `edges_lower`: no ρ has a smaller loss than l^(-p) (∫ |f'|^(2/3) f^(1/(1+p)-1/3))^(1+p).
* `best_edges`: if the integral is finite and f is not uniform, exactly one ρ attains this.
* `edgeInt_le_two`, `edgeInt_of_pos`: the integral is finite if p ≤ 2 or if f is bounded below.

The proof is a tangent line at each point, y^(-p) + p y ≥ 1 + p, instead of Hölder's inequality. It
gives the case of equality too. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EdgePlaces
open GeneralPilot SharpRisk GridGeneral ScoreWeight
variable {f ρ : ℝ → ℝ} {p l a b s k : ℝ}

/-- θ, the number of natural lengths per unit of length, divided by n^{1/3}. -/
def theta (f : ℝ → ℝ) (x : ℝ) : ℝ := (|deriv f x|^2 / f x)^(1/3:ℝ)

/-- ∫ θ f r^(-p) with r = l ρ/θ. -/
def powerLoss (f : ℝ → ℝ) (p l : ℝ) (ρ : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (theta f x * f x) * ENNReal.ofReal (l * ρ x / theta f x)^(-p) ∂unitVol

/-- |f'|^(2/3) f^(1/(1+p) - 1/3). -/
def edgeW (f : ℝ → ℝ) (p x : ℝ) : ℝ := |deriv f x|^(2/3:ℝ) * (f x)^(1/(1+p) - 1/3)

/-- Its integral, in [0,∞]. -/
def edgeInt (f : ℝ → ℝ) (p : ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (edgeW f p x) ∂unitVol

/-! ### One point -/

/-- The tangent line of y^(-p) at 1. -/
theorem tangent {y : ℝ} (hp : 0 < p) (hy : 0 < y) :
    1 + p ≤ y^(-p) + p*y ∧ (y^(-p) + p*y = 1 + p → y = 1) := by
  have h1 : 1 - p * Real.log y ≤ y^(-p) := by
    rw [Real.rpow_def_of_pos hy]
    linarith [Real.add_one_le_exp (Real.log y * -p)]
  refine ⟨by linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) hp.le],
    fun h => ?_⟩
  by_contra h2
  linarith [mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hy h2) hp]

/-- Cost plus price for real numbers. -/
theorem real_split (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hs : 0 < s) :
    a*b*(s/a)^(-p) + p*k^(-(1+p))*s = k^(-p)*(a*b^(1/(1+p))) *
      ((s/(k*(a*b^(1/(1+p)))))^(-p) + p*(s/(k*(a*b^(1/(1+p)))))) := by
  set v := b^(1/(1+p)) with hv
  have hv0 : 0 < v := by positivity
  have hb' : b * v^(-p) = v := by
    rw [hv, ← Real.rpow_mul hb.le]
    nth_rw 1 [← Real.rpow_one b]
    rw [← Real.rpow_add hb]
    congr 1; field_simp; ring
  have h1 : (s/a)^(-p) = k^(-p) * v^(-p) * (s/(k*(a*v)))^(-p) := by
    rw [← Real.mul_rpow hk.le hv0.le, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  have h2 : k^(-(1+p)) = k^(-p) / k := by
    rw [show -(1+p) = -p - 1 by ring, Real.rpow_sub_one hk.ne']
  rw [h1, h2]
  calc _ = k^(-p) * a * (b*v^(-p)) * (s/(k*(a*v)))^(-p) + p*(k^(-p)/k)*s := by ring
    _ = _ := by rw [hb']; field_simp

/-- **One point.** The cost at s edges per length plus the price of these edges. -/
theorem point_split (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) (hk : 0 < k)
    (hs : 0 ≤ s) :
    ENNReal.ofReal ((1+p)*k^(-p) * (a*b^(1/(1+p)))) ≤
      ENNReal.ofReal (a*b) * ENNReal.ofReal (s/a)^(-p) + ENNReal.ofReal (p*k^(-(1+p))*s) ∧
    (ENNReal.ofReal ((1+p)*k^(-p) * (a*b^(1/(1+p)))) =
      ENNReal.ofReal (a*b) * ENNReal.ofReal (s/a)^(-p) + ENNReal.ofReal (p*k^(-(1+p))*s) ↔
        s = k*(a*b^(1/(1+p)))) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp only [zero_mul, mul_zero, ENNReal.ofReal_zero, zero_add, zero_le, true_and]
    rw [eq_comm, ENNReal.ofReal_eq_zero]
    have : 0 < p*k^(-(1+p)) := by positivity
    exact ⟨fun h => le_antisymm (nonpos_of_mul_nonpos_right h this) hs, fun h => by rw [h, mul_zero]⟩
  have hb := hb.lt_of_ne fun h => ha.ne' (hab h.symm)
  rcases hs.eq_or_lt with rfl | hs
  · have h1 : ENNReal.ofReal (a*b) * ENNReal.ofReal (0/a)^(-p) = ⊤ := by
      rw [zero_div, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hp)]
      exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [h1, top_add]
    refine ⟨le_top, fun h => absurd h ENNReal.ofReal_ne_top, fun h => ?_⟩
    have : 0 < k*(a*b^(1/(1+p))) := by positivity
    exact absurd h this.ne
  have hw : 0 < k*(a*b^(1/(1+p))) := by positivity
  have hy := div_pos hs hw
  have hc : 0 < k^(-p)*(a*b^(1/(1+p))) := by positivity
  obtain ⟨h1, h2⟩ := tangent hp hy
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), real_split hp ha hb hk hs,
    show (1+p)*k^(-p) * (a*b^(1/(1+p))) = k^(-p)*(a*b^(1/(1+p))) * (1+p) by ring]
  refine ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 hc.le), fun h => ?_, fun h => ?_⟩
  · rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h
    have := h2 (mul_left_cancel₀ hc.ne' h).symm
    rwa [div_eq_one_iff_eq hw.ne'] at this
  · rw [h, div_self hw.ne', Real.one_rpow, mul_one]

/-! ### The density f -/

theorem theta_nonneg (h : H1Density f) : ∀ᵐ x ∂unitVol, 0 ≤ theta f x :=
  (h1_ae h).mono fun _ hx => Real.rpow_nonneg (div_nonneg (sq_nonneg _) hx.1) _

theorem theta_zero {x : ℝ} (h : f x = 0) : theta f x = 0 := by
  rw [theta, h, div_zero, Real.zero_rpow (by norm_num)]

/-- θ f^(1/(1+p)) = |f'|^(2/3) f^(1/(1+p) - 1/3). -/
theorem edgeW_eq (h : H1Density f) (p : ℝ) :
    ∀ᵐ x ∂unitVol, edgeW f p x = theta f x * (f x)^(1/(1+p)) := by
  filter_upwards [h1_ae h] with x ⟨h1, h2⟩
  unfold edgeW
  rcases h1.eq_or_lt with h3 | h3
  · rw [theta_zero h3.symm, h2 h3.symm, Real.zero_rpow (by norm_num), zero_mul, zero_mul]
  · rw [theta, Real.div_rpow (sq_nonneg _) h3.le, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      Real.rpow_sub h3]
    norm_num
    ring

theorem edgeW_nonneg (h : H1Density f) (p : ℝ) : ∀ᵐ x ∂unitVol, 0 ≤ edgeW f p x :=
  (h1_ae h).mono fun _ hx => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg hx.1 _)

theorem edgeW_meas (h : H1Density f) (p : ℝ) : AEMeasurable (edgeW f p) unitVol :=
  ((h1_aemeas h).fst.pow_const _).mul ((h1_aemeas h).snd.pow_const _)

theorem theta_meas (h : H1Density f) : AEMeasurable (theta f) unitVol :=
  (((h1_aemeas h).fst.pow_const 2).div (h1_aemeas h).snd).pow_const _

/-- The integral is positive if f is not uniform. -/
theorem edgeInt_pos (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (p : ℝ) :
    edgeInt f p ≠ 0 := by
  intro h0
  rw [edgeInt, lintegral_eq_zero_iff' (edgeW_meas h p).ennreal_ofReal] at h0
  refine not_flat h.dens (fun h1 => hne fun x hx => ?_) ?_
  · rw [← ext_eq (f := f) hx]; exact h1 x hx
  · filter_upwards [h0, h1_ae h, GridGeneral.ext_ae f] with x h1 ⟨h2, h3⟩ h4
    rw [h4.2]
    rcases h2.eq_or_lt with h5 | h5
    · exact abs_eq_zero.mp (h3 h5.symm)
    · by_contra h6
      have : 0 < edgeW f p x := by
        have := abs_pos.mpr h6
        unfold edgeW; positivity
      exact (ENNReal.ofReal_pos.mpr this).ne' h1

/-! ### All densities of edges -/

/-- The loss plus the price of the edges. -/
theorem priced_ge (h : H1Density f) (hp : 0 < p) (hl : 0 < l) (hk : 0 < k) (hρ : Alloc ρ) :
    ENNReal.ofReal ((1+p)*k^(-p)) * edgeInt f p ≤
      powerLoss f p l ρ + ENNReal.ofReal (p*k^(-(1+p))*l) := by
  have hμ : 0 < p*k^(-(1+p)) := by positivity
  rw [← hρ.price hl hμ, edgeInt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, powerLoss,
    ← lintegral_add_right' _ (((hρ.int.aestronglyMeasurable.aemeasurable.const_mul l).const_mul
      _).ennreal_ofReal)]
  refine lintegral_mono_ae ?_
  filter_upwards [edgeW_eq h p, theta_nonneg h, h1_ae h, hρ.nonneg] with x h1 h2 h3 h4
  rw [← ENNReal.ofReal_mul (by positivity), h1]
  exact (point_split hp h2 h3.1 (theta_zero) hk (mul_nonneg hl.le h4)).1

/-- The two sides of the balance at k = l/J. -/
theorem balance {J : ℝ} (hl : 0 < l) (hJ : 0 < J) :
    (1+p)*(l/J)^(-p)*J = l^(-p)*J^(1+p) + p*(l/J)^(-(1+p))*l := by
  have h1 : (l/J)^(-p) = l^(-p) * J^p := by
    rw [Real.div_rpow hl.le hJ.le, Real.rpow_neg hJ.le, div_inv_eq_mul]
  have h2 : (l/J)^(-(1+p)) = l^(-p) * J^p * (J/l) := by
    rw [← h1, show -(1+p) = -p - 1 by ring, Real.rpow_sub_one (by positivity)]; field_simp
  rw [h1, h2, Real.rpow_add hJ, Real.rpow_one]
  field_simp

/-- **No density of edges does better.** The bound may be infinite. -/
theorem edges_lower (h : H1Density f) (hp : 0 < p) (hl : 0 < l) (hρ : Alloc ρ) :
    ENNReal.ofReal (l^(-p)) * edgeInt f p ^ (1+p) ≤ powerLoss f p l ρ := by
  by_cases hI : edgeInt f p = ⊤
  · have h1 := priced_ge h hp hl one_pos hρ
    rw [hI, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', top_le_iff,
      ENNReal.add_eq_top] at h1
    rw [h1.resolve_right ENNReal.ofReal_ne_top]; exact le_top
  · rcases eq_or_ne (edgeInt f p) 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]; exact zero_le
    have hJ := ENNReal.toReal_pos h0 hI
    set J := (edgeInt f p).toReal
    have e : edgeInt f p = ENNReal.ofReal J := (ENNReal.ofReal_toReal hI).symm
    have h1 := priced_ge h hp hl (div_pos hl hJ) hρ
    rw [e, ← ENNReal.ofReal_mul (by positivity), balance hl hJ,
      ENNReal.ofReal_add (by positivity) (by positivity)] at h1
    rw [e, ENNReal.ofReal_rpow_of_pos hJ, ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1

/-- **The best density of edges.** Let p > 0, l > 0, let f in H¹[0,1] be a density that is not
uniform, and let I = ∫ |f'|^(2/3) f^(1/(1+p)-1/3) be finite. Then ρ = |f'|^(2/3) f^(1/(1+p)-1/3)/I
has the loss l^(-p) I^(1+p). No density has a smaller loss, and every density with the same loss
equals ρ almost everywhere. -/
theorem best_edges (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hp : 0 < p) (hl : 0 < l)
    (hI : edgeInt f p ≠ ⊤) :
    Alloc (fun x => edgeW f p x / (edgeInt f p).toReal) ∧
    powerLoss f p l (fun x => edgeW f p x / (edgeInt f p).toReal) =
      ENNReal.ofReal (l^(-p)) * edgeInt f p ^ (1+p) ∧
    ∀ r, Alloc r → powerLoss f p l r = ENNReal.ofReal (l^(-p)) * edgeInt f p ^ (1+p) →
      r =ᵐ[unitVol] fun x => edgeW f p x / (edgeInt f p).toReal := by
  have hJ := ENNReal.toReal_pos (edgeInt_pos h hne p) hI
  set J := (edgeInt f p).toReal with hJdef
  have e : edgeInt f p = ENNReal.ofReal J := (ENNReal.ofReal_toReal hI).symm
  have hWi : Integrable (edgeW f p) unitVol :=
    ⟨(edgeW_meas h p).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (edgeW_nonneg h p)]; exact hI.lt_top⟩
  have hWJ : ∫ x, edgeW f p x ∂unitVol = J :=
    integral_eq_lintegral_of_nonneg_ae (edgeW_nonneg h p) hWi.aestronglyMeasurable
  have hA : Alloc fun x => edgeW f p x / J := ⟨hWi.div_const J, (edgeW_nonneg h p).mono fun x hx =>
    div_nonneg hx hJ.le, by rw [integral_div, hWJ, div_self hJ.ne']⟩
  have hk := div_pos hl hJ
  have hμ : 0 < p*(l/J)^(-(1+p)) := by positivity
  have hv : ENNReal.ofReal (l^(-p)) * edgeInt f p ^ (1+p) = ENNReal.ofReal (l^(-p)*J^(1+p)) := by
    rw [e, ENNReal.ofReal_rpow_of_pos hJ, ← ENNReal.ofReal_mul (by positivity)]
  have hR : ENNReal.ofReal ((1+p)*(l/J)^(-p)) * edgeInt f p =
      ENNReal.ofReal (l^(-p)*J^(1+p)) + ENNReal.ofReal (p*(l/J)^(-(1+p))*l) := by
    rw [e, ← ENNReal.ofReal_mul (by positivity), balance hl hJ,
      ENNReal.ofReal_add (by positivity) (by positivity)]
  have hpr (r : ℝ → ℝ) (hr : Alloc r) := (((hr.int.aestronglyMeasurable.aemeasurable.const_mul
    l).const_mul (p*(l/J)^(-(1+p)))).ennreal_ofReal)
  have hsum (r : ℝ → ℝ) (hr : Alloc r) : powerLoss f p l r + ENNReal.ofReal (p*(l/J)^(-(1+p))*l) =
      ∫⁻ x, (ENNReal.ofReal (theta f x * f x) * ENNReal.ofReal (l * r x / theta f x)^(-p) +
        ENNReal.ofReal (p*(l/J)^(-(1+p)) * (l * r x))) ∂unitVol := by
    rw [lintegral_add_right' _ (hpr r hr), hr.price hl hμ, powerLoss]
  refine ⟨hA, ?_, fun r hr hrl => ?_⟩
  · rw [hv]
    refine (ENNReal.add_left_inj (ENNReal.ofReal_ne_top (r := p*(l/J)^(-(1+p))*l))).1 ?_
    rw [← hR, hsum _ hA, edgeInt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [edgeW_eq h p, theta_nonneg h, h1_ae h, hA.nonneg] with x h1 h2 h3 h4
    rw [← ENNReal.ofReal_mul (by positivity)]
    have h5 := (point_split hp h2 h3.1 (theta_zero) hk (mul_nonneg hl.le h4)).2.2
      (by rw [← h1]; ring)
    rw [← h1] at h5
    exact h5.symm
  · rw [hv] at hrl
    have h0 := hsum r hr
    rw [hrl, ← hR, edgeInt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h0
    have h1 := ae_eq_of_ae_le_of_lintegral_le (μ := unitVol) ?_ ?_ ?_ h0.symm.le
    · filter_upwards [h1, edgeW_eq h p, theta_nonneg h, h1_ae h, hr.nonneg] with x h2 h3 h4 h5 h6
      rw [← ENNReal.ofReal_mul (by positivity), h3] at h2
      have h7 := (point_split hp h4 h5.1 (theta_zero) hk (mul_nonneg hl.le h6)).2.1 h2
      rw [← h3] at h7
      refine mul_left_cancel₀ hl.ne' (h7.trans ?_)
      ring
    · filter_upwards [edgeW_eq h p, theta_nonneg h, h1_ae h, hr.nonneg] with x h1 h2 h3 h4
      rw [← ENNReal.ofReal_mul (by positivity), h1]
      exact (point_split hp h2 h3.1 (theta_zero) hk (mul_nonneg hl.le h4)).1
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI
    · exact ((((theta_meas h).mul (h1_aemeas h).snd).ennreal_ofReal).mul
        ((((hr.int.aestronglyMeasurable.aemeasurable.const_mul l).div
          (theta_meas h)).ennreal_ofReal).pow_const _)).add (hpr r hr)

/-! ### When the integral is finite -/

theorem h1_cont (h : H1Density f) : ContinuousOn f (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using h.ac.continuousOn

theorem slope_int (h : H1Density f) : Integrable (fun x => |deriv f x|^(2/3:ℝ)) unitVol := by
  refine ((integrable_const (1:ℝ)).add (sq_int h)).mono'
    ((h1_aemeas h).fst.pow_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact rpow_two_thirds_le (abs_nonneg _)

theorem edgeInt_bound (h : H1Density f) {K : ℝ} (hK : ∀ x ∈ Icc (0:ℝ) 1, (f x)^(1/(1+p)-1/3) ≤ K) :
    edgeInt f p ≠ ⊤ := by
  refine ((lintegral_mono_ae ?_).trans_lt ((slope_int h).mul_const K).lintegral_lt_top).ne
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hK x (Ioc_subset_Icc_self hx))
    (Real.rpow_nonneg (abs_nonneg _) _))

/-- For p ≤ 2 the power of f is not negative, so the integral is finite. -/
theorem edgeInt_le_two (h : H1Density f) (hp : 0 < p) (hp2 : p ≤ 2) : edgeInt f p ≠ ⊤ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn (h1_cont h)).bddAbove
  refine edgeInt_bound h (K := M^(1/(1+p)-1/3)) fun x hx =>
    Real.rpow_le_rpow (h.nonneg x hx) (hM ⟨x, hx, rfl⟩) ?_
  rw [sub_nonneg]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- The integral is finite if f is bounded below by a positive number. -/
theorem edgeInt_of_pos (h : H1Density f) {c : ℝ} (hc : 0 < c) (hf : ∀ x ∈ Icc (0:ℝ) 1, c ≤ f x) :
    edgeInt f p ≠ ⊤ := by
  have h1 : ContinuousOn (fun x => (f x)^(1/(1+p)-1/3)) (Icc 0 1) :=
    (h1_cont h).rpow_const fun x hx => .inl (hc.trans_le (hf x hx)).ne'
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn h1).bddAbove
  exact edgeInt_bound h fun x hx => hK ⟨x, hx, rfl⟩

/-- θ is integrable if f is bounded below by a positive number. -/
theorem theta_int (h : H1Density f) {c : ℝ} (hc : 0 < c) (hf : ∀ x ∈ Icc (0:ℝ) 1, c ≤ f x) :
    Integrable (theta f) unitVol := by
  refine ((slope_int h).div_const (c^(1/3:ℝ))).mono' (theta_meas h).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have h1 := hf x (Ioc_subset_Icc_self hx)
  have h2 := hc.trans_le h1
  rw [Real.norm_of_nonneg (by unfold theta; positivity), theta, Real.div_rpow (sq_nonneg _) h2.le,
    ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  norm_num
  gcongr

end OracleCount.EdgePlaces
