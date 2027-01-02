import NoLog.Kept
import NoLog.Moments

/-! # The risk of one coefficient

`kept_mean`: a small signal is kept by mistake only at a small cost. `node_risk` is Theorem 6 of
`oracle/explore/addresses.md` in the units of counts, for intervals of every mean count x. -/

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace NoLog
open OracleCount SampleTree
open TailCounts (hits)

lemma sinh_le {s : ℝ} (hs : 0 ≤ s) : Real.sinh s ≤ s * Real.cosh s := by
  have h : MonotoneOn (fun s : ℝ => s * Real.cosh s - Real.sinh s) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => ?_
    rw [interior_Ici, mem_Ioi] at ht
    have e : HasDerivAt (fun s : ℝ => s * Real.cosh s - Real.sinh s) (1 * Real.cosh t + t * Real.sinh t - Real.cosh t) t :=
      ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
    rw [e.deriv]
    have := mul_nonneg ht.le (Real.sinh_nonneg_iff.2 ht.le)
    linarith
  have := h (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
  simp at this; linarith

/-- The exponent of a tilted difference is not positive. -/
lemma tilt {s x m : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hm : |m| ≤ x * s / 2) :
    (Real.exp (s - s^2) - 1) * ((x+m)/2) + (Real.exp (-s - s^2) - 1) * ((x-m)/2) ≤ 0 := by
  have e : (Real.exp (s - s^2) - 1) * ((x+m)/2) + (Real.exp (-s - s^2) - 1) * ((x-m)/2) =
      Real.exp (-s^2) * (x * Real.cosh s + m * Real.sinh s) - x := by
    rw [Real.cosh_eq, Real.sinh_eq, show s - s^2 = -s^2 + s by ring, show -s - s^2 = -s^2 + -s by ring, Real.exp_add,
      Real.exp_add]; ring
  have h0 := Real.sinh_nonneg_iff.2 hs
  have hc := Real.cosh_pos s
  have h1 : m * Real.sinh s ≤ x * s / 2 * (s * Real.cosh s) :=
    (mul_le_mul_of_nonneg_right ((le_abs_self m).trans hm) h0).trans
      (mul_le_mul_of_nonneg_left (sinh_le hs) (by positivity))
  have h2 : x * Real.cosh s + m * Real.sinh s ≤ x * Real.exp (s^2) := by
    calc _ ≤ x * (Real.cosh s * (s^2/2 + 1)) := by linarith
      _ ≤ x * (Real.exp (s^2/2) * Real.exp (s^2/2)) := by
        gcongr
        · exact Real.cosh_le_exp_half_sq s
        · exact Real.add_one_le_exp _
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-s^2)).le
  have h4 : Real.exp (-s^2) * (x * Real.exp (s^2)) = x := by
    rw [mul_left_comm, ← Real.exp_add]; simp
  rw [e]; linarith

variable {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {A B : Set ℝ} {θ x m : ℝ}

/-- The coefficient that is used, in the units of counts. -/
def used (θ N D : ℝ) : ℝ := if price θ N * N ≤ D^2 then D else 0

lemma measurable_price (θ : ℝ) : Measurable (price θ) := by
  unfold price
  exact ((Real.continuous_posLog.measurable.comp (measurable_id.div_const θ)).const_add 1).const_mul 192

lemma abs_used_le (θ N D : ℝ) : |used θ N D| ≤ |D| := by unfold used; split_ifs <;> simp

lemma bd_used (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Bd fun X : Fin n → ℝ => used θ (hits X A + hits X B) (hits X A - hits X B) := by
  have bA := bd_hits (n := n) hA; have bB := bd_hits (n := n) hB
  obtain ⟨m1, C, hC⟩ := bA.sub bB
  refine ⟨Measurable.ite (measurableSet_le (((measurable_price θ).comp (bA.add bB).1).mul (bA.add bB).1) (m1.pow_const 2)) m1
    measurable_const, C, fun X => (abs_used_le _ _ _).trans (hC X)⟩

lemma int_four {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {F G H J : Ω → ℝ} (hF : Bd F)
    (hG : Bd G) (hH : Bd H) (hJ : Bd J) (k1 k2 k3 : ℝ) :
    Integrable (fun X => k1 * (F X - 1) + k2 * G X + k3 * (H X + J X)) μ ∧
    ∫ X, (k1 * (F X - 1) + k2 * G X + k3 * (H X + J X)) ∂μ =
      k1 * (∫ X, F X ∂μ - 1) + k2 * ∫ X, G X ∂μ + k3 * (∫ X, H X ∂μ + ∫ X, J X ∂μ) := by
  have b1 := (hF.sub (.const 1)).smul k1
  have b2 := hG.smul k2
  have b3 := (hH.add hJ).smul k3
  refine ⟨((b1.add b2).add b3).integrable _, ?_⟩
  rw [integral_add ((b1.add b2).integrable _) (b3.integrable _), integral_add (b1.integrable _) (b2.integrable _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_sub (hF.integrable _) (integrable_const _),
    integral_add (hH.integrable _) (hJ.integrable _)]
  simp

/-- **A small signal.** -/
theorem kept_mean (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) (hθ : 0 < θ) (hx0 : 0 < x)
    (hx : x = n * ν.real A + n * ν.real B) (hm : m = n * ν.real A - n * ν.real B) (hs : 256 * m^2 ≤ price θ x * x) :
    ∫ X : Fin n → ℝ, used θ (hits X A + hits X B) (hits X A - hits X B) ^ 2 ∂sampleLaw n ν ≤
      160 * x * Real.exp (-price θ x/64) := by
  have t0 := price_ge θ x
  obtain ⟨s, s0, hsx⟩ : ∃ s : ℝ, 0 < s ∧ 64 * s^2 * x = price θ x := by
    refine ⟨√(price θ x / (64*x)), Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have hmx : |m| ≤ x * s / 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [← hsx] at hs; nlinarith
  have bA := bd_hits (n := n) hA; have bB := bd_hits (n := n) hB
  have bN := bA.add bB
  have ea : n * ν.real A = (x+m)/2 := by rw [hx, hm]; ring
  have eb : n * ν.real B = (x-m)/2 := by rw [hx, hm]; ring
  have M := two_moment (n := n) (ν := ν) hA hB hd
  rw [ea, eb] at M
  set E := Real.exp (-price θ x/64) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set c := if price θ x ≤ x then x^2/4 * Real.exp (x/2) else 0 with hc
  have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> positivity
  have m1 := M 1 1
  have m2 := M (-1) (-1)
  have m3 := (M (s - s^2) (-s - s^2)).trans (Real.exp_le_one_iff.2 (tilt s0.le hx0.le hmx))
  have m4 := (M (-s - s^2) (s - s^2)).trans (Real.exp_le_one_iff.2 (by
    have := tilt (m := -m) s0.le hx0.le (by rwa [abs_neg]); rw [← sub_eq_add_neg, sub_neg_eq_add] at this; linarith))
  have hp : ∀ X : Fin n → ℝ, used θ (hits X A + hits X B) (hits X A - hits X B) ^ 2 ≤
      64 * Real.exp (-2*x) * E * (Real.exp (1 * hits X A + 1 * hits X B) - 1) + c * Real.exp ((-1) * hits X A + (-1) * hits X B) +
      32/s^2 * E * (Real.exp ((s - s^2) * hits X A + (-s - s^2) * hits X B) +
        Real.exp ((-s - s^2) * hits X A + (s - s^2) * hits X B)) := fun X => by
    have hA0 := hits_nonneg X A; have hB0 := hits_nonneg X B
    have e1 : 1 * hits X A + 1 * hits X B = hits X A + hits X B := by ring
    have e2 : (-1) * hits X A + (-1) * hits X B = -(hits X A + hits X B) := by ring
    have e3 : (s - s^2) * hits X A + (-s - s^2) * hits X B = s * (hits X A - hits X B) - s^2 * (hits X A + hits X B) := by ring
    have e4 : (-s - s^2) * hits X A + (s - s^2) * hits X B = -s * (hits X A - hits X B) - s^2 * (hits X A + hits X B) := by ring
    rw [e1, e2, e3, e4, used]
    split_ifs with hk
    · exact kept_le hθ hx0 (abs_le.2 ⟨by linarith, by linarith⟩) hk s0 hsx
    · have : 0 ≤ Real.exp (hits X A + hits X B) - 1 := by linarith [Real.one_le_exp (by linarith : 0 ≤ hits X A + hits X B)]
      rw [zero_pow two_ne_zero]; positivity
  have bE : ∀ p q : ℝ, Bd fun X : Fin n → ℝ => Real.exp (p * hits X A + q * hits X B) :=
    fun p q => ((bA.smul p).add (bB.smul q)).exp
  obtain ⟨i1, i2⟩ := int_four (sampleLaw n ν) (bE 1 1) (bE (-1) (-1)) (bE (s - s^2) (-s - s^2)) (bE (-s - s^2) (s - s^2))
    (64 * Real.exp (-2*x) * E) c (32/s^2 * E)
  refine (integral_mono ((bd_used hA hB).sq.integrable _) i1 hp).trans ?_
  rw [i2]
  -- many observations
  have k1 : 64 * Real.exp (-2*x) * E * (∫ X : Fin n → ℝ, Real.exp (1 * hits X A + 1 * hits X B) ∂sampleLaw n ν - 1) ≤ 128 * x * E := by
    have a1 : Real.exp ((Real.exp 1 - 1) * ((x+m)/2) + (Real.exp 1 - 1) * ((x-m)/2)) ≤ Real.exp (2*x) := by
      refine Real.exp_le_exp.2 ?_
      have : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
      nlinarith
    have a2 : Real.exp (-2*x) * Real.exp (2*x) = 1 := by rw [← Real.exp_add]; simp
    have a3 := Real.add_one_le_exp (-2*x)
    calc _ ≤ 64 * Real.exp (-2*x) * E * (Real.exp (2*x) - 1) := by gcongr; exact m1.trans a1
      _ = 64 * E * (Real.exp (-2*x) * Real.exp (2*x) - Real.exp (-2*x)) := by ring
      _ ≤ 64 * E * (2*x) := by rw [a2]; gcongr; linarith
      _ = _ := by ring
  -- few observations
  have k2 : c * ∫ X : Fin n → ℝ, Real.exp ((-1) * hits X A + (-1) * hits X B) ∂sampleLaw n ν ≤ 5 * x * E := by
    have a0 : Real.exp (-1) ≤ 2/5 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have a1 : Real.exp ((Real.exp (-1) - 1) * ((x+m)/2) + (Real.exp (-1) - 1) * ((x-m)/2)) ≤ Real.exp (-(3/5)*x) := by
      refine Real.exp_le_exp.2 ?_
      nlinarith
    refine (mul_le_mul_of_nonneg_left (m2.trans a1) hc0).trans ?_
    rw [hc]; split_ifs with h
    · have a2 := Real.add_one_le_exp (x/20)
      have a3 : x ≤ 20 * Real.exp (x/20) := by linarith
      calc x^2/4 * Real.exp (x/2) * Real.exp (-(3/5)*x) = x/4 * x * Real.exp (-x/10) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ x/4 * (20 * Real.exp (x/20)) * Real.exp (-x/10) := by gcongr
        _ = 5 * x * Real.exp (-x/20) := by
            rw [show -x/20 = x/20 + -x/10 by ring, Real.exp_add]; ring
        _ ≤ _ := by
            have : Real.exp (-x/20) ≤ E := Real.exp_le_exp.2 (by linarith)
            gcongr
    · rw [zero_mul]; positivity
  -- a large difference
  have k3 : 32/s^2 * E * (∫ X : Fin n → ℝ, Real.exp ((s - s^2) * hits X A + (-s - s^2) * hits X B) ∂sampleLaw n ν +
      ∫ X : Fin n → ℝ, Real.exp ((-s - s^2) * hits X A + (s - s^2) * hits X B) ∂sampleLaw n ν) ≤ 22 * x * E := by
    have a1 : 32/s^2 ≤ 11 * x := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc _ ≤ 11 * x * E * (1 + 1) := by gcongr
      _ = _ := by ring
  have : 0 ≤ x * E := by positivity
  linarith

/-- **The risk of one coefficient.** -/
theorem node_risk (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) (hθ : 0 < θ)
    (hx : x = n * ν.real A + n * ν.real B) (hm : m = n * ν.real A - n * ν.real B) :
    ∫ X : Fin n → ℝ, (used θ (hits X A + hits X B) (hits X A - hits X B) - m)^2 ∂sampleLaw n ν ≤ 8 * (price θ x * x) ∧
    ∫ X : Fin n → ℝ, (used θ (hits X A + hits X B) (hits X A - hits X B) - m)^2 ∂sampleLaw n ν ≤
      2048 * (m^2 + x * Real.exp (-price θ x/64)) := by
  have t0 := price_ge θ x
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have bA := bd_hits (n := n) hA; have bB := bd_hits (n := n) hB
  have bN := bA.add bB; have bD := bA.sub bB
  have bU := bd_used (n := n) (θ := θ) hA hB
  have v1 : ∫ X : Fin n → ℝ, (hits X A - hits X B - m)^2 ∂sampleLaw n ν ≤ x := by
    have := two_var (n := n) (ν := ν) hA hB hd (c := -1) (by norm_num)
    simp only [neg_one_mul, ← sub_eq_add_neg] at this
    rwa [← hx, ← hm] at this
  have v2 := two_sq (n := n) (ν := ν) hA hB hd hx
  have h1 : ∫ X : Fin n → ℝ, (used θ (hits X A + hits X B) (hits X A - hits X B) - m)^2 ∂sampleLaw n ν ≤
      8 * (price θ x * x) := by
    rcases lt_or_ge x 1 with hx1 | hx1
    · have hp : ∀ X : Fin n → ℝ, (used θ (hits X A + hits X B) (hits X A - hits X B) - m)^2 ≤
          2 * (hits X A - hits X B - m)^2 + 2 * (hits X A + hits X B)^2 := fun X => by
        have hA0 := hits_nonneg X A; have hB0 := hits_nonneg X B
        have := mul_nonneg hA0 hB0
        unfold used; split_ifs
        · nlinarith [sq_nonneg (hits X A - hits X B - m), sq_nonneg (hits X A + hits X B)]
        · nlinarith [sq_nonneg ((hits X A - hits X B - m) + (hits X A - hits X B))]
      refine (integral_mono ((bU.sub (.const m)).sq.integrable _)
        ((((bD.sub (.const m)).sq.smul 2).add (bN.sq.smul 2)).integrable _) hp).trans ?_
      rw [integral_add (((bD.sub (.const m)).sq.smul 2).integrable _) ((bN.sq.smul 2).integrable _), integral_const_mul,
        integral_const_mul]
      nlinarith
    · have hx2 : 0 < x := by linarith
      have hp : ∀ X : Fin n → ℝ, (used θ (hits X A + hits X B) (hits X A - hits X B) - m)^2 ≤
          2 * (hits X A - hits X B - m)^2 + (2 * price θ x * (hits X A + hits X B) + 384/x * (hits X A + hits X B)^2) := fun X => by
        have hA0 := hits_nonneg X A; have hB0 := hits_nonneg X B
        have hg := price_grow hθ hx2 (add_nonneg hA0 hB0)
        have hg0 : 0 ≤ (hits X A + hits X B) * price θ x := by positivity
        have hg1 : 0 ≤ (hits X A + hits X B)^2/x := by positivity
        rw [show 384/x * (hits X A + hits X B)^2 = 384 * ((hits X A + hits X B)^2/x) by ring]
        unfold used; split_ifs with hk
        · nlinarith [sq_nonneg (hits X A - hits X B - m)]
        · nlinarith [sq_nonneg ((hits X A - hits X B - m) + (hits X A - hits X B))]
      refine (integral_mono ((bU.sub (.const m)).sq.integrable _)
        ((((bD.sub (.const m)).sq.smul 2).add ((bN.smul (2 * price θ x)).add (bN.sq.smul (384/x)))).integrable _) hp).trans ?_
      have hmean : ∫ X : Fin n → ℝ, (hits X A + hits X B) ∂sampleLaw n ν = x := by
        rw [integral_add (bA.integrable _) (bB.integrable _), integral_hits ν hA, integral_hits ν hB, hx]
      rw [integral_add (((bD.sub (.const m)).sq.smul 2).integrable _) (((bN.smul (2 * price θ x)).add (bN.sq.smul (384/x))).integrable _),
        integral_add ((bN.smul (2 * price θ x)).integrable _) ((bN.sq.smul (384/x)).integrable _), integral_const_mul,
        integral_const_mul, integral_const_mul, hmean]
      have a1 : 384/x * ∫ X : Fin n → ℝ, (hits X A + hits X B)^2 ∂sampleLaw n ν ≤ 384/x * (x + x^2) := by gcongr
      have a2 : 384/x * (x + x^2) = 384 * (1+x) := by field_simp
      nlinarith
  refine ⟨h1, ?_⟩
  have hE0 := Real.exp_pos (-price θ x/64)
  rcases le_or_gt (256 * m^2) (price θ x * x) with hs | hs
  swap
  · have : 0 ≤ x * Real.exp (-price θ x/64) := by positivity
    linarith
  rcases hx0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, mul_zero] at h1
    refine h1.trans ?_
    rw [← h0]; positivity
  have hk := kept_mean (n := n) (ν := ν) hA hB hd hθ h0 hx hm hs
  have hp : ∀ X : Fin n → ℝ, (used θ (hits X A + hits X B) (hits X A - hits X B) - m)^2 ≤
      2 * used θ (hits X A + hits X B) (hits X A - hits X B) ^ 2 + 2 * m^2 := fun X => by
    nlinarith [sq_nonneg (used θ (hits X A + hits X B) (hits X A - hits X B) + m)]
  refine (integral_mono ((bU.sub (.const m)).sq.integrable _) (((bU.sq.smul 2).add (.const (2*m^2))).integrable _) hp).trans ?_
  rw [integral_add ((bU.sq.smul 2).integrable _) (integrable_const _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have : 0 ≤ x * Real.exp (-price θ x/64) := by positivity
  nlinarith [sq_nonneg m]

end NoLog
