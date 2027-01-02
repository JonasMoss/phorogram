module

public import RegularSecond.Spline.RhoLikely
public import RegularSecond.Spline.Bil
public import RegularSecond.Spline.Wave

/-! # The nonrandom part $\int(f-f_m)(e-e_m)$ for the actual error e

$a_m=\frac{\sigma}{12m^2}+$ small, where $\sigma=\int f'e'$ does not depend on m. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {f f' v : ℝ → ℝ} {A C c : ℝ} {m n J : ℕ}

/-- $\sigma=\int f'e'$ -/
def sig (f v : ℝ → ℝ) (J : ℕ) (b : ℕ → ℝ) : ℝ := ∫ x, v x * esl f v J b x ∂unitVol

/-- $\|d\|$ -/
def dnorm (f : ℝ → ℝ) (J : ℕ) (b : ℕ → ℝ) : ℝ := √(∫ x, dsl f J b x ^ 2 ∂unitVol)

theorem esl_norm (h : Slope v A C) (hJ : 0 < J) (b : ℕ → ℝ) :
    √(∫ x, esl f v J b x ^ 2 ∂unitVol) ≤ 2 * (dnorm f J b + √(C / J)) := by
  have h0 : 0 ≤ C / J := div_nonneg h.pos (Nat.cast_nonneg _)
  have h1 : 0 ≤ ∫ x, dsl f J b x ^ 2 ∂unitVol := integral_nonneg fun _ => sq_nonneg _
  refine sqrt_le_iff.mpr ⟨by unfold dnorm; positivity, (esl_sq hJ h b).trans ?_⟩
  have e1 : dnorm f J b ^ 2 = ∫ x, dsl f J b x ^ 2 ∂unitVol := sq_sqrt h1
  have e2 : √(C / J) ^ 2 = C / J := sq_sqrt h0
  rw [← e1]
  have := sqrt_nonneg (C / J)
  have : 0 ≤ dnorm f J b := sqrt_nonneg _
  nlinarith [mul_nonneg (sqrt_nonneg (C / J)) this]

theorem sig_le (h : Slope v A C) (hJ : 0 < J) (b : ℕ → ℝ) :
    |sig f v J b| ≤ √A * (2 * (dnorm f J b + √(C / J))) := by
  have hv := slope_memLp h.toSlopeL2
  refine (cs hv (esl_memLp hJ hv b)).trans ?_
  rw [slope_energy h.toSlopeL2]
  exact mul_le_mul_of_nonneg_left (esl_norm h hJ b) (sqrt_nonneg _)

/-- **Expansion of $a_m$.** -/
theorem cross_exp (h : Slope v A C) (hp : Prim f v) (hJ : 0 < J) (hm : 0 < m) (b : ℕ → ℝ) :
    |cross f m (fun x => hatSum J b x - f x) - sig f v J b / (12 * m ^ 2)| ≤ 1 / m ^ 2 *
      ((√(C / J) + J / m * √A) * dnorm f J b + |wave v J m| +
        2 * (√(C / m) * (2 * (dnorm f J b + √(C / J))))) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hv := slope_memLp h.toSlopeL2
  have hw := esl_memLp (f := f) hJ hv b
  have hd : MemLp (dsl f J b) 2 unitVol := spSlope_memLp hJ _
  have hr : MemLp (fun x => v x - av J v x) 2 unitVol := hv.sub (av_memLp hJ v)
  have h1 := bil hm hp hv (err_prim hJ hp hv b) hw
  have h2 := wave_step h hm hJ (cellSlope J (diffCoef J f b))
  change |∫ x, v x * dsl f J b x * wav (m * x) ∂unitVol| ≤ _ * dnorm f J b at h2
  have i1 := int3 hv hd m
  have i2 := int3 hv hr m
  have i3 : Integrable (fun x => v x * esl f v J b x / 12) unitVol := (hv.integrable_mul hw).div_const 12
  have i4 : Integrable (fun x => v x * dsl f J b x * wav (m * x) - v x * (v x - av J v x) * wav (m * x))
      unitVol := i1.sub i2
  have e : ∫ x, v x * esl f v J b x * saw (m * x) ∂unitVol =
      ∫ x, v x * dsl f J b x * wav (m * x) ∂unitVol - wave v J m + sig f v J b / 12 := by
    rw [wave, sig, ← integral_div, ← integral_sub i1 i2, ← integral_add i4 i3]
    congr 1; ext x; simp only [esl, wav]; ring
  rw [e] at h1
  have h3 := esl_norm (f := f) h hJ b
  have h4 : √(∫ x, (v x - av m v x) ^ 2 ∂unitVol) ≤ √(C / m) := sqrt_le_sqrt (slope_var h hm)
  have h5 : 2 / (m:ℝ) ^ 2 * (√(∫ x, (v x - av m v x) ^ 2 ∂unitVol) *
      √(∫ x, esl f v J b x ^ 2 ∂unitVol)) ≤
      2 / (m:ℝ) ^ 2 * (√(C / m) * (2 * (dnorm f J b + √(C / J)))) := by gcongr
  have h6 := h1.trans h5
  set a := ∫ x, v x * dsl f J b x * wav (m * x) ∂unitVol
  have e2 : cross f m (fun x => hatSum J b x - f x) - sig f v J b / (12 * m ^ 2) =
      (cross f m (fun x => hatSum J b x - f x) - 1 / m ^ 2 * (a - wave v J m + sig f v J b / 12)) +
        1 / m ^ 2 * (a - wave v J m) := by field_simp; ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  have h7 : |1 / (m:ℝ) ^ 2 * (a - wave v J m)| ≤
      1 / m ^ 2 * ((√(C / J) + J / m * √A) * dnorm f J b + |wave v J m|) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (m:ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by gcongr)) (by positivity)
  refine (add_le_add h6 h7).trans_eq ?_
  ring

/-- A measurable majorant for the squared slope discrepancy. -/
theorem dnorm_moment_of_resolution (hf : UnitH1 f f') (h : Slope v A C) (hp : Prim f v) (r : Resolution) :
    ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ, Integrable Y (sampleLaw f n) ∧
      (∀ X, dnorm f (r.count n) (gc (r.count n) X) ^ 2 ≤ Y X) ∧
      ∫ X, Y X ∂sampleLaw f n ≤ (48 * C * r.lo⁻¹ + 96 * r.hi ^ 3) * (n:ℝ) ^ (-r.p : ℝ) := by
  have hC := h.pos
  filter_upwards [r.bounds, eventually_ge_atTop 1] with n ⟨hJ0, hJ, hJi⟩ h1
  have hn0 : 0 < n := h1
  have hn : (0:ℝ) < n := by exact_mod_cast h1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h1
  change 0 < r.count n at hJ0
  change Ord n (r.count n : ℝ) r.hi (1 / 4) at hJ
  change Ord n (r.count n : ℝ)⁻¹ r.lo⁻¹ (-r.p) at hJi
  set J := r.count n
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ0
  have := hf.isProbability_sample n
  obtain ⟨i1, h2⟩ := pilot_risk hf h hp hn0 hJ0
  set Y : (Fin n → ℝ) → ℝ := fun X => 24 * J ^ 2 * (sqDist (splinePilot J X) f + C / J ^ 3)
  have hYi : Integrable Y (sampleLaw f n) := (i1.add (integrable_const _)).const_mul _
  have hE : ∫ X, Y X ∂sampleLaw f n ≤ (48 * C * r.lo⁻¹ + 96 * r.hi ^ 3) * (n:ℝ) ^ (-r.p : ℝ) := by
    have e : ∫ X, Y X ∂sampleLaw f n =
        24 * J ^ 2 * (∫ X, sqDist (splinePilot J X) f ∂sampleLaw f n + C / J ^ 3) := by
      rw [integral_const_mul, integral_add i1 (integrable_const _)]; simp
    have hi : Ord n (n:ℝ)⁻¹ 1 (-1) := by simpa using Ord.inv hn one_pos (x := (n:ℝ)) (a := 1) (by simp)
    have o := ((Ord.const (N := n) (K := 48 * C) (by positivity)).mul hn hJi).add hn1
      (((Ord.const (N := n) (K := 96) (by norm_num)).mul hn (hJ.pow hn 3)).mul hn hi)
      (c := -r.p) (by norm_num) (by norm_num; linarith [r.upper])
    rw [e]
    calc _ ≤ 24 * (J:ℝ) ^ 2 * (C / J ^ 3 + 4 * J / n + C / J ^ 3) := by gcongr
      _ = 48 * C * (J:ℝ)⁻¹ + 96 * J ^ 3 * (n:ℝ)⁻¹ := by field_simp; ring
      _ ≤ _ := o.2.trans_eq (by ring)
  refine ⟨Y,hYi,fun X => ?_,hE⟩
  rw [dnorm, sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  refine (dsl_sq hJ0 h hp _).trans_eq ?_
  simp only [Y, pilot_eq]

/-- A measurable majorant for the squared slope discrepancy. -/
theorem dnorm_moment (hf : UnitH1 f f') (h : Slope v A C) (hp : Prim f v) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ, Integrable Y (sampleLaw f n) ∧
      (∀ X, dnorm f (cells c n) (gc (cells c n) X) ^ 2 ≤ Y X) ∧
      ∫ X, Y X ∂sampleLaw f n ≤ (48 * C * c⁻¹ + 96 * (c + 1) ^ 3) * (n:ℝ) ^ (-(1 / 4) : ℝ) :=
  dnorm_moment_of_resolution hf h hp (standard hc)

/-- A polynomial tail bound uniform over the allowed exponents. -/
theorem dnorm_rate (hf : UnitH1 f f') (h : Slope v A C) (hp : Prim f v) (r : Resolution) :
    ∀ᶠ n : ℕ in atTop, sampleLaw f n
      {X | ¬ dnorm f (r.count n) (gc (r.count n) X) ≤ (n:ℝ) ^ (-(1/8)+1/200:ℝ)} ≤
      ENNReal.ofReal ((48*C*r.lo⁻¹+96*r.hi^3) * (n:ℝ)^(1/4-1/100-r.p)) := by
  filter_upwards [dnorm_moment_of_resolution hf h hp r, eventually_ge_atTop 1] with n ⟨Y,hYi,hy,hE⟩ h1
  have hn : (0:ℝ) < n := by exact_mod_cast h1
  have := hf.isProbability_sample n
  have hY0 (X) := (sq_nonneg _).trans (hy X)
  set θ := (n:ℝ) ^ (-(1 / 4) + 1 / 100 : ℝ)
  have hθ : 0 < θ := by positivity
  have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall hY0) hYi θ
  have hreal : (sampleLaw f n).real {X | θ ≤ Y X} ≤
      (48 * C * r.lo⁻¹ + 96 * r.hi ^ 3) * (n:ℝ) ^ (1/4 - 1/100 - r.p : ℝ) := by
    refine le_of_mul_le_mul_left (hm.trans (hE.trans_eq ?_)) hθ
    rw [mul_left_comm, ← rpow_add hn]; congr 2; ring
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun X hX => ?_).trans hreal)
  have hX := not_le.mp hX
  have e3 : ((n:ℝ) ^ (-(1 / 8) + 1 / 200 : ℝ)) ^ 2 = θ := by
    rw [← rpow_natCast, ← rpow_mul hn.le]; congr 1; norm_num
  have h3 := pow_le_pow_left₀ (by positivity) hX.le 2
  rw [e3] at h3
  exact h3.trans (hy X)

/-- The slope of the spline is close to that of the interpolation. -/
theorem dnorm_likely (hf : UnitH1 f f') (h : Slope v A C) (hp : Prim f v) (hc : 0 < c) :
    Likely f fun n X => dnorm f (cells c n) (gc (cells c n) X) ≤ (n:ℝ) ^ (-(1 / 8) + 1 / 200 : ℝ) := by
  refine tendsto_measure_of_le (u := fun n : ℕ => (48 * C * c⁻¹ + 96 * (c + 1) ^ 3) *
    (n:ℝ) ^ (-(1 / 100) : ℝ)) ?_ ?_
  · have := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 100)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using this.const_mul (48 * C * c⁻¹ + 96 * (c + 1) ^ 3)
  have hR := dnorm_rate hf h hp (standard hc)
  rw [show 1/4-1/100-(standard hc).p = -(1/100:ℝ) by simp [standard]] at hR
  exact hR

end OracleCount.RegularSecond.Spline
