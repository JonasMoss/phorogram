module

public import GeneralPilot.Compact
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # The tail of the oracle loss

For every ϱ the scaled oracle loss is at most a constant plus a random variable with mean at most ϱ.
So the scaled oracle loss is uniformly integrable. The proof uses equal bins and the fourth moments
of the number of observations in a bin. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot

/-! ### The fourth moment of a sum -/

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {Y : ℝ → ℝ} {p : ℝ} {n : ℕ}

/-- The exponential moment of a sum of independent centered variables. -/
theorem sum_exp (hY : Measurable Y) (h1 : ∀ x, |Y x| ≤ 1) (h0 : (∫ x, Y x ∂μ) = 0)
    (hv : (∫ x, Y x ^ 2 ∂μ) ≤ p) {s : ℝ} (hs : |s| ≤ 1) (n : ℕ) :
    Integrable (fun X : Fin n → ℝ => Real.exp (s * ∑ i, Y (X i))) (iidLaw μ n) ∧
      (∫ X, Real.exp (s * ∑ i, Y (X i)) ∂iidLaw μ n) ≤ Real.exp (n*(s^2*p)) := by
  have hsY (x) : |s * Y x| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul hs (h1 x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hi1 : Integrable Y μ := .of_bound hY.aestronglyMeasurable 1 (ae_of_all _ h1)
  have hi2 : Integrable (fun x => Y x ^ 2) μ := .of_bound (hY.pow_const 2).aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h1 x))
  have hiE : Integrable (fun x => Real.exp (s * Y x)) μ :=
    .of_bound (hY.const_mul s).exp.aestronglyMeasurable (Real.exp 1) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hsY x)))
  have hle : (∫ x, Real.exp (s * Y x) ∂μ) ≤ Real.exp (s^2*p) := by
    have hj : Integrable (fun x => 1 + s * Y x + s^2 * Y x ^ 2) μ :=
      ((integrable_const 1).add (hi1.const_mul s)).add (hi2.const_mul _)
    calc _ ≤ ∫ x, (1 + s * Y x + s^2 * Y x ^ 2) ∂μ := integral_mono hiE hj fun x => by
          have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hsY x))).2
          rw [mul_pow] at this
          dsimp only
          linarith
      _ = 1 + s^2 * ∫ x, Y x ^ 2 ∂μ := by
          have e := integral_add (μ := μ) ((integrable_const (1:ℝ)).add (hi1.const_mul s))
            (hi2.const_mul (s^2))
          simp only [Pi.add_apply] at e
          rw [e, integral_add (integrable_const _) (hi1.const_mul s), integral_const_mul,
            integral_const_mul, h0]
          simp
      _ ≤ s^2*p + 1 := by
          have := mul_le_mul_of_nonneg_left hv (sq_nonneg s)
          linarith
      _ ≤ _ := Real.add_one_le_exp _
  have he : (fun X : Fin n → ℝ => Real.exp (s * ∑ i, Y (X i))) =
      fun X => ∏ i, Real.exp (s * Y (X i)) := by
    funext X; rw [Finset.mul_sum, Real.exp_sum]
  rw [he]
  constructor
  · exact Integrable.fintype_prod (f := fun _ x => Real.exp (s * Y x)) fun _ => hiE
  · rw [iidLaw, integral_fintype_prod_eq_prod (fun _ x => Real.exp (s * Y x))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (integral_nonneg fun x => (Real.exp_pos _).le) hle n

theorem sum_fourth (hY : Measurable Y) (h1 : ∀ x, |Y x| ≤ 1) (h0 : (∫ x, Y x ∂μ) = 0)
    (hv : (∫ x, Y x ^ 2 ∂μ) ≤ p) (hp : 0 ≤ p) (n : ℕ) :
    Integrable (fun X : Fin n → ℝ => (∑ i, Y (X i))^4) (iidLaw μ n) ∧
      (∫ X, (∑ i, Y (X i))^4 ∂iidLaw μ n) ≤ 144*(1+n*p)^2 := by
  have hq : 0 < 1+n*p := by positivity
  set s := 1/√(1+n*p) with hs
  have hr : 1 ≤ √(1+n*p) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := (div_le_one (by positivity)).mpr hr
  have hs2 : s^2 = 1/(1+n*p) := by rw [hs, div_pow, Real.sq_sqrt hq.le, one_pow]
  obtain ⟨i1, m1⟩ := sum_exp hY h1 h0 hv (s := s) (by rwa [abs_of_pos hs0]) n
  obtain ⟨i2, m2⟩ := sum_exp hY h1 h0 hv (s := -s) (by rwa [abs_neg, abs_of_pos hs0]) n
  have hexp : Real.exp (n*(s^2*p)) ≤ 3 := by
    refine (Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le
    rw [hs2, ← mul_assoc, mul_one_div, div_mul_eq_mul_div, div_le_one hq]; linarith
  rw [neg_sq] at m2
  have hle (X : Fin n → ℝ) : (∑ i, Y (X i))^4 ≤ 24*(1+n*p)^2*
      (Real.exp (s * ∑ i, Y (X i)) + Real.exp (-s * ∑ i, Y (X i))) := by
    set S := ∑ i, Y (X i)
    have k1 := Real.pow_div_factorial_le_exp (s*|S|) (by positivity) 4
    have k2 : Real.exp (s*|S|) ≤ Real.exp (s*S) + Real.exp (-s*S) := by
      rcases abs_cases S with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    have k3 : (s*|S|)^4 = S^4/(1+n*p)^2 := by
      rw [mul_pow, (by decide : Even 4).pow_abs, show s^4 = (s^2)^2 by ring, hs2]
      field_simp
    rw [k3, div_div, div_le_iff₀ (by positivity)] at k1
    have k4 : ((Nat.factorial 4 : ℕ):ℝ) = 24 := by norm_num [Nat.factorial]
    rw [k4] at k1
    have := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 24*(1+n*p)^2 by positivity)
    linarith
  have hI := (i1.add i2).const_mul (24*(1+n*p)^2)
  have hm : Measurable fun X : Fin n → ℝ => (∑ i, Y (X i))^4 :=
    (Finset.measurable_sum _ fun i _ => hY.comp (measurable_pi_apply i)).pow_const 4
  have hi : Integrable (fun X : Fin n → ℝ => (∑ i, Y (X i))^4) (iidLaw μ n) :=
    hI.mono' hm.aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle X)
  refine ⟨hi, (integral_mono hi hI hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add i1 i2]
  have : 0 ≤ 24*(1+n*p)^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (m1.trans hexp) (m2.trans hexp)) this]

/-! ### The mass error of an interval -/

variable {f g : ℝ → ℝ}

theorem mass_fourth (hD : Dens f g) (hn : 0 < n) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : Integrable (fun X => massErr f X l r ^ 4) (iidLaw (densLaw f) n) ∧
      (∫ X, massErr f X l r ^ 4 ∂iidLaw (densLaw f) n) ≤
        144*(1+n*(prim f r - prim f l))^2/n^4 := by
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let p := prim f r - prim f l
  have hp : 0 ≤ p := sub_nonneg.mpr (hD.mono hlr)
  let I := (Ico l r).indicator (fun _ : ℝ => (1:ℝ))
  have hIi : Integrable I (densLaw f) := (integrable_const 1).indicator measurableSet_Ico
  have hIp : (∫ x, I x ∂densLaw f) = p := by
    unfold I
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, densLaw, withDensity_apply _ measurableSet_Ico,
      Measure.restrict_restrict measurableSet_Ico]
    have h1 : (Ico l r ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] Ioc l r := by
      have h2 : ∀ᵐ x : ℝ, x ≠ l := Measure.ae_ne volume l
      have h3 : ∀ᵐ x : ℝ, x ≠ r := Measure.ae_ne volume r
      filter_upwards [h2, h3] with x hx hx'
      refine ⟨fun h => ⟨h.1.1.lt_of_ne hx.symm, h.1.2.le⟩, fun h => ?_⟩
      exact ⟨⟨h.1.le, h.2.lt_of_ne hx'⟩, hl.trans_lt h.1, h.2.trans hr⟩
    rw [Measure.restrict_congr_set h1, ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall hD.nonneg) hD.cont.aestronglyMeasurable,
      ← intervalIntegral.integral_of_le hlr, ← prim_sub hD.cont]
  have hp1 : p ≤ 1 := by
    have h1 := hD.mono hl
    have h2 := (hD.mono hr).trans_eq hD.prim_one
    rw [prim_zero] at h1
    simp only [p]; linarith
  let Y := fun x => I x - p
  have hYm : Measurable Y := (measurable_const.indicator measurableSet_Ico).sub_const p
  have hI01 (x) : I x = 0 ∨ I x = 1 := by
    unfold I; by_cases h : x ∈ Ico l r <;> simp [h]
  have hY1 (x) : |Y x| ≤ 1 := by
    rw [abs_le]
    rcases hI01 x with h | h <;> simp only [Y, h] <;> constructor <;> linarith
  have hY0 : (∫ x, Y x ∂densLaw f) = 0 := by
    unfold Y; rw [integral_sub hIi (integrable_const _), hIp]; simp
  have hvar : (∫ x, Y x ^ 2 ∂densLaw f) ≤ p := by
    have h1 (x) : Y x ^ 2 = (1-2*p)*I x + p^2 := by
      rcases hI01 x with h | h <;> simp only [Y, h] <;> ring
    simp_rw [h1]
    rw [integral_add (hIi.const_mul _) (integrable_const _), integral_const_mul, hIp]
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg p]
  have hsum (X : Fin n → ℝ) : massErr f X l r = (∑ i, Y (X i))/n := by
    unfold massErr sampleMass Y I
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hn'.ne']
    simp only [indicator_apply, mem_Ico]; rfl
  obtain ⟨h2, h3⟩ := sum_fourth hYm hY1 hY0 hvar hp n
  simp_rw [hsum, div_pow]
  refine ⟨h2.div_const _, ?_⟩
  rw [integral_div]
  exact div_le_div_of_nonneg_right h3 (by positivity)

/-! ### The loss of equal bins -/

theorem dens_loss_tail (hD : Dens f g) {ϱ : ℝ} (hϱ : 0 < ϱ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (T : ℝ), 1 ≤ T → (n:ℝ) = T^3 → ∃ Z : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Z X) ∧
      Integrable Z (iidLaw (densLaw f) n) ∧ (∫ X, Z X ∂iidLaw (densLaw f) n) ≤ ϱ*T ∧
      ∀ X, ∃ C, FreePartition C ∧ (n:ℝ)*lossOf f X C ≤ A*T + Z X := by
  have := hD.prob
  obtain ⟨F₀, hF₀⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hD.cont.continuousOn
  let F := max F₀ 0
  have hF0 : 0 ≤ F := le_max_right _ _
  have hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F := fun x hx => (hF₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  let G := ∫ x in (0:ℝ)..1, g x ^ 2
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  let M := 144*(2+F)^2
  have hM : 0 < M := by positivity
  let A₀ := 2*M/ϱ
  have hA₀ : 0 < A₀ := by positivity
  refine ⟨G + 2*A₀, by positivity, fun n T hT hn => ?_⟩
  have hT0 : 0 < T := by linarith
  have hn' : (0:ℝ) < n := by rw [hn]; positivity
  have hn0 : 0 < n := by exact_mod_cast hn'
  obtain ⟨N, hN⟩ : ∃ N, ⌈T⌉₊ = N+1 := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hT0).ne'
  have hN1 : T ≤ (N+1:ℕ) := by rw [← hN]; exact Nat.le_ceil T
  have hN2 : ((N+1:ℕ):ℝ) ≤ 2*T := by
    rw [← hN]; linarith [Nat.ceil_lt_add_one hT0.le]
  have hNp : (0:ℝ) < (N+1:ℕ) := by linarith
  let w : ℝ := 1/(N+1:ℕ)
  have hw : 0 < w := by positivity
  have e : 0+(N+1:ℕ)*w = 1 := by unfold w; field_simp; simp
  have hcell (i : ℕ) (hi : i ∈ Finset.range (N+1)) :
      0 ≤ 0+(i:ℝ)*w ∧ 0+(i:ℝ)*w ≤ 0+(i+1:ℕ)*w ∧ 0+(i+1:ℕ)*w ≤ 1 := by
    have hi1 : ((i+1:ℕ):ℝ) ≤ (N+1:ℕ) := by exact_mod_cast Finset.mem_range.mp hi
    have h3 : 0 ≤ (i:ℝ)*w := by positivity
    refine ⟨by linarith, by push_cast; nlinarith, ?_⟩
    rw [← e]; have := mul_le_mul_of_nonneg_right hi1 hw.le; linarith
  -- one bin
  let y (i : ℕ) (X : Fin n → ℝ) := n*massErr f X (0+i*w) (0+(i+1:ℕ)*w)^2/w
  have hy0 (i X) : 0 ≤ y i X := by positivity
  have hy2 (i X) : y i X ^ 2 = (n/w)^2*massErr f X (0+i*w) (0+(i+1:ℕ)*w)^4 := by
    simp only [y]; ring
  have hv (i : ℕ) (hi : i ∈ Finset.range (N+1)) :
      Integrable (fun X => y i X ^ 2) (iidLaw (densLaw f) n) ∧
        (∫ X, y i X ^ 2 ∂iidLaw (densLaw f) n) ≤ M := by
    obtain ⟨c1, c2, c3⟩ := hcell i hi
    obtain ⟨k1, k2⟩ := mass_fourth hD hn0 c1 c2 c3
    simp only [hy2]
    refine ⟨k1.const_mul _, ?_⟩
    rw [integral_const_mul]
    have hp : prim f (0+(i+1:ℕ)*w) - prim f (0+i*w) ≤ F*w := by
      rw [prim_sub hD.cont]
      refine (intervalIntegral.integral_mono_on c2 (hD.cont.intervalIntegrable _ _)
        intervalIntegrable_const fun x hx => hF x ⟨c1.trans hx.1, hx.2.trans c3⟩).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    have hp0 : 0 ≤ prim f (0+(i+1:ℕ)*w) - prim f (0+i*w) := sub_nonneg.mpr (hD.mono c2)
    set p := prim f (0+(i+1:ℕ)*w) - prim f (0+i*w)
    have k3 : 1+n*p ≤ (2+F)*(n*w) := by
      have h1 : 1 ≤ 2*(n*w) := by
        have : T ≤ T^3 := le_self_pow₀ hT (by norm_num)
        simp only [w]
        rw [mul_one_div, mul_div_assoc', le_div_iff₀ hNp, hn]; linarith
      have h2 := mul_le_mul_of_nonneg_left hp hn'.le
      linarith
    calc _ ≤ (n/w)^2*(144*(1+n*p)^2/n^4) := by gcongr
      _ ≤ (n/w)^2*(144*((2+F)*(n*w))^2/n^4) := by gcongr
      _ = M := by simp only [M]; field_simp
  let Z (X : Fin n → ℝ) := ∑ i ∈ Finset.range (N+1), y i X ^ 2/A₀
  have hZi : Integrable Z (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun i hi => (hv i hi).1.div_const A₀
  refine ⟨Z, fun X => Finset.sum_nonneg fun i _ => by positivity, hZi, ?_, fun X => ?_⟩
  · simp only [Z]
    rw [integral_finsetSum _ fun i hi => (hv i hi).1.div_const A₀]
    calc _ ≤ ∑ _i ∈ Finset.range (N+1), M/A₀ := Finset.sum_le_sum fun i hi => by
          rw [integral_div]; exact div_le_div_of_nonneg_right (hv i hi).2 hA₀.le
      _ = (N+1:ℕ)*(ϱ/2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          congr 1; simp only [A₀]; field_simp
      _ ≤ 2*T*(ϱ/2) := by gcongr
      _ = _ := by ring
  · obtain ⟨C, hC, -, hl⟩ := hD.equal_patch X 0 hw N
    rw [e] at hC hl
    refine ⟨C, ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩,
      (mul_le_mul_of_nonneg_left hl hn'.le).trans ?_⟩
    have h4 : (n:ℝ)*(w^2*G) ≤ T*G := by
      have h5 : w ≤ 1/T := one_div_le_one_div_of_le hT0 hN1
      calc (n:ℝ)*(w^2*G) ≤ (n:ℝ)*((1/T)^2*G) := by gcongr
        _ = T*G := by rw [hn]; field_simp
    have h6 : (n:ℝ)*∑ i ∈ Finset.range (N+1), massErr f X (0+i*w) (0+(i+1:ℕ)*w)^2/w ≤
        2*T*A₀ + Z X := by
      have h7 (i : ℕ) : y i X ≤ A₀ + y i X^2/A₀ := by
        have h8 : y i X^2/A₀ = y i X*(y i X/A₀) := by ring
        rcases le_or_gt (y i X) A₀ with h9 | h9
        · have : 0 ≤ y i X^2/A₀ := by positivity
          linarith
        · have : 1 ≤ y i X/A₀ := (one_le_div hA₀).mpr h9.le
          rw [h8]; nlinarith [hy0 i X]
      calc _ = ∑ i ∈ Finset.range (N+1), y i X := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [y]; ring
        _ ≤ ∑ i ∈ Finset.range (N+1), (A₀ + y i X^2/A₀) := Finset.sum_le_sum fun i _ => h7 i
        _ = (N+1:ℕ)*A₀ + Z X := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := by gcongr
    rw [mul_add]
    change (n:ℝ)*(w^2*G) + _ ≤ _
    linarith

/-- **The tail of the oracle loss.** -/
theorem oracle_tail {f : ℝ → ℝ} (h : H1Density f) {ϱ : ℝ} (hϱ : 0 < ϱ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ n : ℕ, 0 < n → ∃ Z : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Z X) ∧ Integrable Z (sampleLaw f n) ∧
      (∫ X, Z X ∂sampleLaw f n) ≤ ϱ*(n:ℝ)^(1/3:ℝ) ∧
      ∀ X, n*oracleLoss f X ≤ A*(n:ℝ)^(1/3:ℝ) + Z X := by
  obtain ⟨A, hA, H⟩ := dens_loss_tail h.dens hϱ
  refine ⟨A, hA, fun n hn => ?_⟩
  obtain ⟨-, hn3, -⟩ := cube_scale n
  obtain ⟨Z, h1, h2, h3, h4⟩ := H n ((n:ℝ)^(1/3:ℝ))
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)) hn3
  rw [h.law_ext] at h2 h3
  refine ⟨Z, h1, h2, h3, fun X => ?_⟩
  obtain ⟨C, hC, hl⟩ := h4 X
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) hl
  rw [← hC.histLoss_cont X h.dens.cont, histLoss_ext]
  exact oracleLoss_le f X hC

end OracleCount.SharpCount
