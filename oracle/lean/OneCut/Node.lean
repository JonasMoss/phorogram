module
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue

/-! # One node of a tree with a little information

A node may be cut, at the price X, or not, at the price a. A rule that sees X and pays 1/θ for each
nat has least mean price ψ(a), the infimum of `cost` over the prior probability q of a cut. Without
information the price is min κ a, where κ is the mean of X. `gain` is the difference.

For noise X like a chi-square with κ degrees of freedom (`Noise`) and θ ≤ 1/4:

* `gain_zero`: the gain is zero if |κ - a| ≥ 4κθ.
* `gain_expand`: for |κ - a| ≤ 4κθ it is (κθ - |κ - a|)₊² / (4κθ) up to a constant times θ². -/
open MeasureTheory Set Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.OneCut

/-- Logarithm of the mean of 1 and exp s with weights 1 - q and q. -/
def lmix (q s : ℝ) : ℝ := log (1-q+q*exp s)

theorem mix_pos {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (s : ℝ) : 0 < 1-q+q*exp s := by
  rcases hq.1.eq_or_lt with h|h
  · simp [← h]
  · have := mul_pos h (exp_pos s); linarith [hq.2]

/-- The tilted weight. -/
def tilt (q s : ℝ) : ℝ := q*exp s/(1-q+q*exp s)

theorem tilt_mem {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (s : ℝ) : tilt q s ∈ Icc (0:ℝ) 1 := by
  have h := mix_pos hq s
  have h1 := mul_nonneg hq.1 (exp_pos s).le
  exact ⟨div_nonneg h1 h.le,(div_le_one h).mpr (by linarith [hq.2])⟩

theorem lmix_deriv {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (s : ℝ) :
    HasDerivAt (lmix q) (tilt q s) s :=
  (((hasDerivAt_exp s).const_mul q).const_add (1-q)).log (mix_pos hq s).ne'

theorem tilt_deriv {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (s : ℝ) :
    HasDerivAt (tilt q) (tilt q s*(1-tilt q s)) s := by
  have h := (mix_pos hq s).ne'
  have := ((hasDerivAt_exp s).const_mul q).div
    (((hasDerivAt_exp s).const_mul q).const_add (1-q)) h
  refine (this.congr_deriv ?_ : HasDerivAt (tilt q) _ s)
  unfold tilt
  field_simp

theorem tilt_zero (q : ℝ) : tilt q 0 = q := by simp [tilt]
theorem lmix_zero (q : ℝ) : lmix q 0 = 0 := by simp [lmix]

/-- A function with derivative at most c between 0 and s changes by at most c|s|. -/
theorem slope_bound {F F' : ℝ → ℝ} {s c : ℝ} (hF : ∀ t, HasDerivAt F (F' t) t)
    (hb : ∀ t, |t| ≤ |s| → |F' t| ≤ c) : |F s-F 0| ≤ c*|s| := by
  have := (convex_uIcc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := F')
    (C := c) (fun t _ => (hF t).hasDerivWithinAt)
    (fun t ht => hb t (by simpa using abs_sub_left_of_mem_uIcc ht)) left_mem_uIcc right_mem_uIcc
  simpa using this

theorem lmix_abs {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (s : ℝ) : |lmix q s| ≤ |s| := by
  have := slope_bound (s := s) (c := 1) (lmix_deriv hq) fun t _ => by
    have := tilt_mem hq t; rw [abs_le]; constructor <;> linarith [this.1,this.2]
  simpa [lmix_zero] using this

/-- The second-order expansion, uniform in q. -/
theorem lmix_expand {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (s : ℝ) :
    |lmix q s-q*s-q*(1-q)*s^2/2| ≤ |s|^3 := by
  have h1 (t : ℝ) : |tilt q t-q| ≤ |t| := by
    have := slope_bound (s := t) (c := 1) (tilt_deriv hq) fun u _ => by
      have := tilt_mem hq u; rw [abs_le]
      constructor <;> nlinarith [this.1,this.2]
    simpa [tilt_zero] using this
  have h2 (t : ℝ) : |tilt q t*(1-tilt q t)-q*(1-q)| ≤ |t| := by
    have e : tilt q t*(1-tilt q t)-q*(1-q) = (tilt q t-q)*(1-tilt q t-q) := by ring
    have h := tilt_mem hq t
    rw [e,abs_mul]
    have : |1-tilt q t-q| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h.1,h.2,hq.1,hq.2]
    exact (mul_le_of_le_one_right (abs_nonneg _) this).trans (h1 t)
  have h3 (t : ℝ) : |tilt q t-q-q*(1-q)*t| ≤ |t|^2 := by
    have := slope_bound (F := fun t => tilt q t-q-q*(1-q)*t) (s := t) (c := |t|)
      (fun u => ((tilt_deriv hq u).sub_const q).sub ((hasDerivAt_id u).const_mul (q*(1-q))))
      fun u hu => by simpa using (h2 u).trans hu
    simpa [tilt_zero,sq] using this
  have := slope_bound (F := fun t => lmix q t-q*t-q*(1-q)*t^2/2) (s := s) (c := |s|^2)
    (F' := fun t => tilt q t-q-q*(1-q)*t)
    (fun u => by
      refine (((lmix_deriv hq u).sub ((hasDerivAt_id u).const_mul q)).sub
        ((((hasDerivAt_pow 2 u).const_mul (q*(1-q))).div_const 2))).congr_deriv ?_
      simp; ring)
    fun u hu => (h3 u).trans (pow_le_pow_left₀ (abs_nonneg _) hu 2)
  simpa [lmix_zero,pow_succ] using this

/-- Noise with the moments and the exponential moments of a chi-square with κ degrees. -/
structure Noise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (κ : ℝ) : Prop where
  pos : 0 < κ
  meas : Measurable X
  int : Integrable X P
  int2 : Integrable (fun ω => X ω^2) P
  int3 : Integrable (fun ω => |X ω|^3) P
  mean : ∫ ω, X ω ∂P = κ
  sq : ∫ ω, X ω^2 ∂P = κ^2+2*κ
  mgf : ∀ t < 1/2, Integrable (fun ω => exp (t*X ω)) P ∧
    ∫ ω, exp (t*X ω) ∂P = exp (-(κ/2)*log (1-2*t))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
  {κ θ a q : ℝ}

/-- Mean price plus information over θ, with prior probability q of a cut. -/
def cost (P : Measure Ω) (X : Ω → ℝ) (θ a q : ℝ) : ℝ :=
  -(1/θ)*∫ ω, log (q*exp (-θ*X ω)+(1-q)*exp (-θ*a)) ∂P

/-- The least price of a node. -/
def psi (P : Measure Ω) (X : Ω → ℝ) (θ a : ℝ) : ℝ := ⨅ q : Icc (0:ℝ) 1, cost P X θ a q

/-- What information saves at a node. -/
def gain (P : Measure Ω) (X : Ω → ℝ) (κ θ a : ℝ) : ℝ := min κ a-psi P X θ a

theorem lmix_int (h : Noise P X κ) (hq : q ∈ Icc (0:ℝ) 1) (θ a : ℝ) :
    Integrable (fun ω => lmix q (-θ*(X ω-a))) P := by
  have hi : Integrable (fun ω => -θ*(X ω-a)) P := (h.int.sub (integrable_const a)).const_mul _
  refine hi.mono ?_ (Eventually.of_forall fun ω => lmix_abs hq _)
  have hc : Continuous (lmix q) := continuous_iff_continuousAt.mpr fun s =>
    (lmix_deriv hq s).continuousAt
  exact (hc.measurable.comp ((h.meas.sub_const a).const_mul _)).aestronglyMeasurable

theorem cost_eq (h : Noise P X κ) (hq : q ∈ Icc (0:ℝ) 1) (hθ : 0 < θ) :
    cost P X θ a q = a-(1/θ)*∫ ω, lmix q (-θ*(X ω-a)) ∂P := by
  have e (ω : Ω) : log (q*exp (-θ*X ω)+(1-q)*exp (-θ*a)) = -θ*a+lmix q (-θ*(X ω-a)) := by
    rw [lmix,← log_exp (-θ*a),← log_mul (exp_pos _).ne' (mix_pos hq _).ne',log_exp]
    congr 1
    rw [show -θ*X ω = -θ*a+-θ*(X ω-a) by ring,exp_add]
    ring
  simp only [cost,e]
  rw [integral_add (integrable_const _) (lmix_int h hq θ a),integral_const]
  simp
  field_simp
  ring

theorem cost_ge (h : Noise P X κ) (hq : q ∈ Icc (0:ℝ) 1) (hθ : 0 < θ) :
    a-∫ ω, |X ω-a| ∂P ≤ cost P X θ a q := by
  rw [cost_eq h hq hθ]
  have hi : Integrable (fun ω => |X ω-a|) P := (h.int.sub (integrable_const a)).abs
  have : ∫ ω, lmix q (-θ*(X ω-a)) ∂P ≤ ∫ ω, θ*|X ω-a| ∂P :=
    integral_mono (lmix_int h hq θ a) (hi.const_mul θ) fun ω => by
      have := (le_abs_self _).trans (lmix_abs hq (-θ*(X ω-a)))
      rwa [abs_mul,abs_neg,abs_of_pos hθ] at this
  rw [integral_const_mul] at this
  have h2 := mul_le_mul_of_nonneg_left this (one_div_pos.mpr hθ).le
  rw [← mul_assoc,one_div_mul_cancel hθ.ne',one_mul] at h2
  linarith

theorem cost_bdd (h : Noise P X κ) (hθ : 0 < θ) :
    BddBelow (range fun q : Icc (0:ℝ) 1 => cost P X θ a q) :=
  ⟨_,forall_mem_range.mpr fun q => cost_ge h q.2 hθ⟩

theorem psi_le (h : Noise P X κ) (hθ : 0 < θ) (hq : q ∈ Icc (0:ℝ) 1) :
    psi P X θ a ≤ cost P X θ a q := ciInf_le (cost_bdd h hθ) ⟨q,hq⟩

theorem cost_zero (h : Noise P X κ) (hθ : 0 < θ) : cost P X θ a 0 = a := by
  rw [cost_eq h ⟨le_rfl,zero_le_one⟩ hθ]; simp [lmix]

theorem cost_one (h : Noise P X κ) (hθ : 0 < θ) : cost P X θ a 1 = κ := by
  rw [cost_eq h ⟨zero_le_one,le_rfl⟩ hθ]
  have : ∀ ω, lmix 1 (-θ*(X ω-a)) = -θ*(X ω-a) := fun ω => by simp [lmix]
  simp only [this]
  rw [integral_const_mul,integral_sub h.int (integrable_const a),h.mean]
  simp
  field_simp
  ring

theorem gain_nonneg (h : Noise P X κ) (hθ : 0 < θ) : 0 ≤ gain P X κ θ a := by
  refine sub_nonneg.mpr (le_min ?_ ?_)
  · exact (psi_le h hθ ⟨zero_le_one,le_rfl⟩).trans_eq (cost_one h hθ)
  · exact (psi_le h hθ ⟨le_rfl,zero_le_one⟩).trans_eq (cost_zero h hθ)

/-- Jensen: if E exp Y ≤ 1 then the mean of log (1 - q + q exp Y) is not positive. -/
theorem jensen_lmix {Y : Ω → ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hi : Integrable (fun ω => lmix q (Y ω)) P)
    (he : Integrable (fun ω => exp (Y ω)) P) (h1 : ∫ ω, exp (Y ω) ∂P ≤ 1) :
    ∫ ω, lmix q (Y ω) ∂P ≤ 0 := by
  have h2 : Integrable (fun ω => q*(exp (Y ω)-1)) P := (he.sub (integrable_const 1)).const_mul q
  refine (integral_mono hi h2 fun ω => ?_).trans ?_
  · have := log_le_sub_one_of_pos (mix_pos hq (Y ω))
    change lmix q (Y ω) ≤ _
    unfold lmix; linarith
  · rw [integral_const_mul,integral_sub he (integrable_const 1),integral_const]
    simp only [probReal_univ,one_smul]
    exact mul_nonpos_of_nonneg_of_nonpos hq.1 (by linarith)

omit [IsProbabilityMeasure P] in
theorem shift_mgf (h : Noise P X κ) {t : ℝ} (ht : t < 1/2) (a : ℝ) :
    Integrable (fun ω => exp (t*(X ω-a))) P ∧
    ∫ ω, exp (t*(X ω-a)) ∂P = exp (-(κ/2)*log (1-2*t)-t*a) := by
  have e (ω : Ω) : exp (t*(X ω-a)) = exp (-t*a)*exp (t*X ω) := by rw [← exp_add]; ring_nf
  simp only [e]
  refine ⟨(h.mgf t ht).1.const_mul _,?_⟩
  rw [integral_const_mul,(h.mgf t ht).2,← exp_add]; ring_nf

/-- Away from a tie information does not help at all. -/
theorem gain_zero (h : Noise P X κ) (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (ha : 4*κ*θ ≤ |κ-a|) :
    gain P X κ θ a = 0 := by
  have hκ := h.pos
  have hne : Nonempty (Icc (0:ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  refine le_antisymm (sub_nonpos.mpr (le_ciInf fun q => ?_)) (gain_nonneg h hθ)
  have hq := q.2
  rw [cost_eq h hq hθ]
  rcases le_total a κ with hl|hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at ha
    refine (min_le_right _ _).trans ?_
    have hm := shift_mgf h (show -θ < 1/2 by linarith) a
    have hlog : 2*θ-(2*θ)^2/2 ≤ log (1+2*θ) := by
      have := le_log_one_add_of_nonneg (show 0 ≤ 2*θ by linarith)
      refine le_trans ?_ this
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_pos hθ 3]
    have := jensen_lmix hq (lmix_int h hq θ a) hm.1 (by
      rw [hm.2,exp_le_one_iff,show 1-2*-θ = 1+2*θ by ring]
      nlinarith [mul_le_mul_of_nonneg_left hlog hκ.le,mul_le_mul_of_nonneg_left ha hθ.le,
        mul_pos hκ (mul_pos hθ hθ)])
    have h2 := mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr hθ).le this
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)] at ha
    refine (min_le_left _ _).trans ?_
    have hq' : 1-(q:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by linarith [hq.2],by linarith [hq.1]⟩
    have hm := shift_mgf h (show θ < 1/2 by linarith) a
    have flip (ω : Ω) : lmix q (-θ*(X ω-a)) = -θ*(X ω-a)+lmix (1-q) (θ*(X ω-a)) := by
      rw [lmix,lmix,← log_exp (-θ*(X ω-a)),← log_mul (exp_pos _).ne' (mix_pos hq' _).ne',log_exp]
      congr 1
      have e0 : exp (-θ*(X ω-a))*exp (θ*(X ω-a)) = 1 := by rw [← exp_add]; simp
      linear_combination (-(1-(q:ℝ)))*e0
    have hi : Integrable (fun ω => lmix (1-q) (θ*(X ω-a))) P := by
      simpa using lmix_int h hq' (-θ) a
    have hlog : -log (1-2*θ) ≤ 2*θ+2*(2*θ)^2 := by
      have h0 : 0 < 1-2*θ := by linarith
      rw [← log_inv]
      refine (log_le_sub_one_of_pos (inv_pos.mpr h0)).trans ?_
      rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ h0]
      nlinarith [mul_nonneg (pow_pos hθ 2).le (show 0 ≤ 1-4*θ by linarith)]
    have := jensen_lmix hq' hi hm.1 (by
      rw [hm.2,exp_le_one_iff]
      nlinarith [mul_le_mul_of_nonneg_left hlog hκ.le,mul_le_mul_of_nonneg_left ha hθ.le])
    simp only [flip]
    have hi1 : Integrable (fun ω => -θ*(X ω-a)) P := (h.int.sub (integrable_const a)).const_mul _
    rw [integral_add hi1 hi,integral_const_mul,
      integral_sub h.int (integrable_const a),h.mean]
    simp only [integral_const,probReal_univ,one_smul]
    have h2 := mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr hθ).le this
    have e : (1/θ)*(-θ*(κ-a)) = -(κ-a) := by field_simp
    rw [mul_add,e]
    linarith

/-- The limit of the gain near a tie. -/
def bump (w v : ℝ) : ℝ := max (w-|v|) 0^2/(4*w)

theorem quad_ge {w v q : ℝ} (hw : 0 < w) (hq : q ∈ Icc (0:ℝ) 1) :
    min v 0-bump w v ≤ q*v-w*q*(1-q) := by
  unfold bump
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  rcases le_total 0 v with hv|hv
  · rw [min_eq_right hv,abs_of_nonneg hv]
    rcases le_total 0 (w-v) with h|h
    · rw [max_eq_left h]; nlinarith [sq_nonneg (2*w*q-(w-v))]
    · rw [max_eq_right h]
      nlinarith [mul_nonneg (mul_nonneg hw.le hq.1) (sub_nonneg.mpr (sub_nonpos.mp h)),
        mul_nonneg (mul_nonneg hw.le hw.le) (sq_nonneg q)]
  · rw [min_eq_left hv,abs_of_nonpos hv]
    rcases le_total 0 (w- -v) with h|h
    · rw [max_eq_left h]; nlinarith [sq_nonneg (2*w*q-(w-v))]
    · rw [max_eq_right h]
      nlinarith [mul_nonneg (mul_nonneg hw.le (sub_nonneg.mpr hq.2)) (sub_nonneg.mpr (sub_nonpos.mp h)),
        mul_nonneg (mul_nonneg hw.le hw.le) (sq_nonneg (1-q))]

theorem quad_eq {w : ℝ} (hw : 0 < w) (v : ℝ) :
    ∃ q ∈ Icc (0:ℝ) 1, q*v-w*q*(1-q) = min v 0-bump w v := by
  unfold bump
  rcases le_total w |v| with h|h
  · rw [max_eq_right (by linarith)]
    rcases le_total 0 v with hv|hv
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [min_eq_right hv]; ring⟩
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,by rw [min_eq_left hv]; ring⟩
  · rw [max_eq_left (by linarith)]
    have h' := abs_le.mp h
    refine ⟨(w-v)/(2*w),⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩,?_⟩
    rcases le_total 0 v with hv|hv
    · rw [min_eq_right hv,abs_of_nonneg hv]; field_simp; ring
    · rw [min_eq_left hv,abs_of_nonpos hv]; field_simp; ring

/-- The mean price to second order in θ, uniformly in q and near a tie. -/
theorem cost_expand (h : Noise P X κ) : ∃ C ≥ 0, ∀ θ, 0 < θ → θ ≤ 1/4 → ∀ a, |κ-a| ≤ 4*κ*θ →
    ∀ q ∈ Icc (0:ℝ) 1, |cost P X θ a q-(a+(q*(κ-a)-κ*θ*q*(1-q)))| ≤ C*θ^2 := by
  have hκ := h.pos
  let M := ∫ ω, |X ω|^3 ∂P
  have hM : 0 ≤ M := integral_nonneg fun ω => by positivity
  refine ⟨4*M+32*κ^3+κ^2,by positivity,fun θ hθ hθ' a ha q hq => ?_⟩
  have ha1 : |κ-a| ≤ κ := ha.trans (by nlinarith)
  have ha2 : |a| ≤ 2*κ := by rw [abs_le] at ha1 ⊢; constructor <;> linarith [ha1.1,ha1.2]
  have i1 : Integrable (fun ω => X ω-a) P := h.int.sub (integrable_const a)
  have e2 (ω : Ω) : (X ω-a)^2 = X ω^2-2*a*X ω+a^2 := by ring
  have i2 : Integrable (fun ω => (X ω-a)^2) P := by
    simp only [e2]
    exact (h.int2.sub (h.int.const_mul (2*a))).add (integrable_const _)
  have m1 : ∫ ω, (X ω-a) ∂P = κ-a := by
    rw [integral_sub h.int (integrable_const a),h.mean]; simp
  have m2 : ∫ ω, (X ω-a)^2 ∂P = 2*κ+(κ-a)^2 := by
    have i : Integrable (fun ω => X ω^2-2*a*X ω) P := h.int2.sub (h.int.const_mul (2*a))
    simp only [e2]
    rw [integral_add i (integrable_const _),integral_sub h.int2 (h.int.const_mul (2*a)),
      integral_const_mul,h.sq,h.mean]
    simp; ring
  have b3 (ω : Ω) : |X ω-a|^3 ≤ 4*|X ω|^3+32*κ^3 := by
    have h1 : |X ω-a| ≤ |X ω|+2*κ := (abs_sub _ _).trans (by linarith)
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 3).trans ?_
    have := abs_nonneg (X ω)
    nlinarith [mul_nonneg (add_nonneg this (show 0 ≤ 2*κ by linarith)) (sq_nonneg (|X ω|-2*κ))]
  have ib : Integrable (fun ω => 4*|X ω|^3+32*κ^3) P := (h.int3.const_mul 4).add (integrable_const _)
  let Z := fun ω => q*(-θ*(X ω-a))+q*(1-q)*(-θ*(X ω-a))^2/2
  have eZ : Z = fun ω => (-θ*q)*(X ω-a)+(q*(1-q)*θ^2/2)*(X ω-a)^2 := by funext ω; unfold Z; ring
  have iZ : Integrable Z P := by rw [eZ]; exact (i1.const_mul _).add (i2.const_mul _)
  have mZ : ∫ ω, Z ω ∂P = (-θ*q)*(κ-a)+(q*(1-q)*θ^2/2)*(2*κ+(κ-a)^2) := by
    rw [eZ,integral_add (i1.const_mul _) (i2.const_mul _),integral_const_mul,integral_const_mul,m1,m2]
  have il := lmix_int h hq θ a
  have hd : |∫ ω, lmix q (-θ*(X ω-a)) ∂P-∫ ω, Z ω ∂P| ≤ θ^3*(4*M+32*κ^3) := by
    rw [← integral_sub il iZ]
    have hb (ω : Ω) : ‖lmix q (-θ*(X ω-a))-Z ω‖ ≤ θ^3*(4*|X ω|^3+32*κ^3) := by
      have := lmix_expand hq (-θ*(X ω-a))
      rw [show |-θ*(X ω-a)|^3 = θ^3*|X ω-a|^3 by rw [abs_mul,abs_neg,abs_of_pos hθ,mul_pow]] at this
      rw [Real.norm_eq_abs,show lmix q (-θ*(X ω-a))-Z ω = lmix q (-θ*(X ω-a))-q*(-θ*(X ω-a))
        -q*(1-q)*(-θ*(X ω-a))^2/2 by unfold Z; ring]
      exact this.trans (mul_le_mul_of_nonneg_left (b3 ω) (pow_pos hθ 3).le)
    have := norm_integral_le_of_norm_le (ib.const_mul (θ^3)) (Eventually.of_forall hb)
    rw [integral_const_mul,integral_add (h.int3.const_mul 4) (integrable_const _),
      integral_const_mul] at this
    simpa using this
  rw [cost_eq h hq hθ]
  have key : a-(1/θ)*∫ ω, lmix q (-θ*(X ω-a)) ∂P-(a+(q*(κ-a)-κ*θ*q*(1-q))) =
      -(1/θ)*(∫ ω, lmix q (-θ*(X ω-a)) ∂P-∫ ω, Z ω ∂P)-q*(1-q)*θ/2*(κ-a)^2 := by
    rw [mZ]; field_simp; ring
  rw [key]
  refine (abs_sub _ _).trans ?_
  have t1 : |-(1/θ)*(∫ ω, lmix q (-θ*(X ω-a)) ∂P-∫ ω, Z ω ∂P)| ≤ θ^2*(4*M+32*κ^3) := by
    rw [abs_mul,abs_neg,abs_of_pos (one_div_pos.mpr hθ)]
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
    field_simp
  have hq4 : q*(1-q) ≤ 1/4 := by nlinarith [sq_nonneg (q-1/2)]
  have hq0 : 0 ≤ q*(1-q) := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  have hv : (κ-a)^2 ≤ (4*κ*θ)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have t2 : |q*(1-q)*θ/2*(κ-a)^2| ≤ κ^2*θ^2 := by
    rw [abs_of_nonneg (by positivity)]
    calc q*(1-q)*θ/2*(κ-a)^2 ≤ (1/4)*θ/2*(4*κ*θ)^2 := by gcongr
      _ = 2*θ*(κ^2*θ^2) := by ring
      _ ≤ κ^2*θ^2 := mul_le_of_le_one_left (by positivity) (by linarith)
  linarith

/-- **The gain near a tie.** -/
theorem gain_expand (h : Noise P X κ) : ∃ C ≥ 0, ∀ θ, 0 < θ → θ ≤ 1/4 → ∀ a, |κ-a| ≤ 4*κ*θ →
    |gain P X κ θ a-bump (κ*θ) (κ-a)| ≤ C*θ^2 := by
  obtain ⟨C,hC,H⟩ := cost_expand h
  refine ⟨C,hC,fun θ hθ hθ' a ha => ?_⟩
  have hw := mul_pos h.pos hθ
  have hne : Nonempty (Icc (0:ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  have em : min κ a = a+min (κ-a) 0 := by rw [← min_add_add_left]; ring_nf
  have lo : a+(min (κ-a) 0-bump (κ*θ) (κ-a))-C*θ^2 ≤ psi P X θ a := le_ciInf fun q => by
    linarith [(abs_le.mp (H θ hθ hθ' a ha q q.2)).1,quad_ge (v := κ-a) hw q.2]
  obtain ⟨q,hq,e⟩ := quad_eq hw (κ-a)
  have up := psi_le (a := a) h hθ hq
  rw [abs_le,gain,em]
  constructor <;> linarith [(abs_le.mp (H θ hθ hθ' a ha q hq)).2]

theorem cost_lip (h : Noise P X κ) (hq : q ∈ Icc (0:ℝ) 1) (hθ : 0 < θ) (a b : ℝ) :
    cost P X θ a q ≤ cost P X θ b q+|a-b| := by
  rw [cost_eq h hq hθ,cost_eq h hq hθ]
  have hp (ω : Ω) : lmix q (-θ*(X ω-b)) ≤ θ*(b-a)+θ*|a-b|+lmix q (-θ*(X ω-a)) := by
    have hab : 0 ≤ θ*(b-a)+θ*|a-b| := by
      rw [← mul_add]; exact mul_nonneg hθ.le (by linarith [neg_abs_le (a-b),le_abs_self (a-b)])
    rw [lmix,lmix,← log_exp (θ*(b-a)+θ*|a-b|),← log_mul (exp_pos _).ne' (mix_pos hq _).ne']
    refine log_le_log (mix_pos hq _) ?_
    have h1 : 1 ≤ exp (θ*(b-a)+θ*|a-b|) := one_le_exp hab
    have h2 : exp (-θ*(X ω-b)) ≤ exp (θ*(b-a)+θ*|a-b|)*exp (-θ*(X ω-a)) := by
      rw [← exp_add,exp_le_exp]; nlinarith [mul_nonneg hθ.le (abs_nonneg (a-b))]
    nlinarith [mul_le_mul_of_nonneg_left h2 hq.1,
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hq.2)]
  have := integral_mono (lmix_int h hq θ b) ((integrable_const _).add (lmix_int h hq θ a)) hp
  simp only [Pi.add_apply] at this
  rw [integral_add (integrable_const _) (lmix_int h hq θ a)] at this
  simp only [integral_const,probReal_univ,one_smul] at this
  have h2 := mul_le_mul_of_nonneg_left this (one_div_pos.mpr hθ).le
  have e : (1/θ)*(θ*(b-a)+θ*|a-b|+∫ ω, lmix q (-θ*(X ω-a)) ∂P) =
      b-a+|a-b|+(1/θ)*∫ ω, lmix q (-θ*(X ω-a)) ∂P := by field_simp
  rw [e] at h2
  linarith

theorem gain_cont (h : Noise P X κ) (hθ : 0 < θ) : Continuous (gain P X κ θ) := by
  have hne : Nonempty (Icc (0:ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  have step (a b : ℝ) : psi P X θ a ≤ psi P X θ b+|a-b| := by
    rw [← sub_le_iff_le_add]
    exact le_ciInf fun q => by linarith [psi_le (a := a) h hθ q.2,cost_lip h q.2 hθ a b]
  have : LipschitzWith 1 (psi P X θ) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,abs_le]
    constructor <;> linarith [step a b,step b a,abs_sub_comm a b]
  exact (continuous_const.min continuous_id).sub this.continuous

end OracleCount.OneCut
