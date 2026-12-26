module

public import KernelSlope.Risk
public import KernelCv.Rate
public import GeneralPilot.CV

/-! # The reflected kernel as a linear estimate

`refKernel b` acts on L²[0,1] by the weights e^{-(πkb)²/2} on the cosine coefficients. So it is a
`GoodKernel`, and the selection theorem of `GeneralPilot` applies. `risk` is the mean squared error
of g_b. It is at least c/(nb) - C/n and at least c b⁴ if f is not uniform (`risk_ge_inv`,
`risk_ge_pow`), and at most b² ρ(b) + 4/(nb) with ρ(b) → 0 (`risk_le`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PilotCv
open GeneralPilot FrequencyRule SlopeRule KernelSlope KernelCv
variable {f u : ℝ → ℝ} {b x t : ℝ} {n k : ℕ}

/-! ### The operator -/

theorem refKernel_symm (hb : 0 < b) (x t : ℝ) : refKernel b x t = refKernel b t x := by
  rw [refKernel_series hb, refKernel_series hb]
  exact tsum_congr fun k => by ring

theorem col_fast (hb : 0 < b) (t : ℝ) : Fast fun k => weight b k * cosB k t :=
  fast_weight hb fun k => cosB_abs k t

/-- A column of the kernel is a cosine series. -/
theorem refKernel_col (hb : 0 < b) (t : ℝ) :
    (fun x => refKernel b x t) = cosSum fun k => weight b k * cosB k t := by
  funext x
  rw [refKernel_series hb]
  exact tsum_congr fun k => by ring

theorem coef_sq_le (hu : MemLp u 2 unitVol) (k : ℕ) : coef u k ^ 2 ≤ ∫ x in (0:ℝ)..1, u x ^ 2 :=
  (Finset.single_le_sum (f := fun j => coef u j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.self_mem_range_succ k)).trans (cos_bessel hu (k+1))

theorem image_fast (hb : 0 < b) (hu : MemLp u 2 unitVol) : Fast fun k => weight b k * coef u k :=
  fast_weight hb fun k => Real.abs_le_sqrt (coef_sq_le hu k)

/-- The kernel multiplies the cosine coefficients by the weights. -/
theorem kerOp_eq (hb : 0 < b) (hu : MemLp u 2 unitVol) :
    kerOp (refKernel b) u = cosSum fun k => weight b k * coef u k := by
  funext x
  have hi : IntervalIntegrable u volume 0 1 := by
    simpa using mul_int (memLp_const (1:ℝ)) hu
  have h := (col_fast hb x).pairing cosB_abs cosB_cont hi
  have e : kerOp (refKernel b) u x =
      ∫ t in (0:ℝ)..1, (∑' k, weight b k * cosB k x * cosB k t) * u t := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [refKernel_series hb, mul_assoc]
  rw [e, ← h.tsum_eq]
  refine tsum_congr fun k => ?_
  have e2 : ∫ t in (0:ℝ)..1, cosB k t * u t = coef u k :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  rw [e2]; ring

theorem refKernel_op (hb : 0 < b) (hu : MemLp u 2 unitVol) :
    ∫ x in (0:ℝ)..1, kerOp (refKernel b) u x ^ 2 ≤ 1 * ∫ x in (0:ℝ)..1, u x ^ 2 := by
  have hf := image_fast hb hu
  have h1 := parseval hf.cos_cont
  simp only [hf.cos_coef] at h1
  rw [kerOp_eq hb hu, one_mul]
  refine le_of_tendsto' h1.tendsto_sum_nat fun m => le_trans ?_ (cos_bessel hu m)
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (weight_pos b k).le (weight_le_one b k))

/-- The squared weights sum to at most 1 + 1/b. -/
theorem weight_sq_sum (hb : 0 < b) : Summable (fun k : ℕ => weight b k ^ 2) ∧
    ∑' k : ℕ, weight b k ^ 2 ≤ 1 + 1 / b := by
  obtain ⟨h1, h2⟩ := geo_sum hb
  have hp (k : ℕ) : weight b k ^ 2 ≤ 2 * Real.exp (-(Real.pi * k * b)) := by
    have := pow_exp_le 0 (Real.pi * k * b)
    rw [weight_sq]; simpa [powC] using this
  have hs : Summable (fun k : ℕ => weight b k ^ 2) :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hp (h1.mul_left _)
  refine ⟨hs, ?_⟩
  rw [hs.tsum_eq_zero_add, weight_zero, one_pow]
  gcongr
  calc _ ≤ ∑' k : ℕ, 2 * Real.exp (-(Real.pi * (k+1 : ℕ) * b)) :=
        ((summable_nat_add_iff 1).2 hs).tsum_le_tsum (fun k => hp (k+1))
          (((summable_nat_add_iff 1).2 h1).mul_left _)
    _ ≤ 2 * (1 / (Real.pi * b)) := by rw [tsum_mul_left]; gcongr
    _ = 2 / Real.pi * (1 / b) := by field_simp
    _ ≤ 1 * (1 / b) := by
        gcongr; rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    _ = _ := one_mul _

theorem col_sq (hb : 0 < b) (t : ℝ) : HasSum (fun k => weight b k ^ 2 * cosB k t ^ 2)
    (∫ x in (0:ℝ)..1, refKernel b x t ^ 2) := by
  have hf := col_fast hb t
  have h1 := parseval hf.cos_cont
  simp only [hf.cos_coef, mul_pow] at h1
  rwa [← refKernel_col hb] at h1

/-- The squared norm of a column is at most 4/b, for b ≤ 1. -/
theorem col_sq_le (hb : 0 < b) (hb1 : b ≤ 1) (t : ℝ) :
    ∫ x in (0:ℝ)..1, refKernel b x t ^ 2 ≤ 4 / b := by
  obtain ⟨h1, h2⟩ := weight_sq_sum hb
  have h3 := hasSum_le (fun k => mul_le_mul_of_nonneg_left (cosB_sq k t) (sq_nonneg (weight b k)))
    (col_sq hb t) (h1.hasSum.mul_right 2)
  have h4 : 1 ≤ 1 / b := (one_le_div hb).2 hb1
  have e : 4 / b = 4 * (1 / b) := by ring
  rw [e]; linarith

theorem refKernel_cont (hb : 0 < b) : Continuous (Function.uncurry (refKernel b)) := by
  have e : Function.uncurry (refKernel b) =
      fun z : ℝ × ℝ => ∑' k : ℕ, weight b k * (cosB k z.1 * cosB k z.2) :=
    funext fun z => refKernel_series hb z.1 z.2
  rw [e]
  have h := weight_summable hb 0
  simp only [pow_zero, one_mul] at h
  refine continuous_tsum (u := fun k => weight b k * 4) (fun k => by fun_prop) (h.mul_right 4)
    fun k z => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (weight_pos b k)]
  refine mul_le_mul_of_nonneg_left ?_ (weight_pos b k).le
  calc |cosB k z.1| * |cosB k z.2| ≤ 2 * 2 := by
        gcongr <;> exact cosB_abs k _
    _ = 4 := by norm_num

/-- **The reflected Gaussian kernel satisfies the assumptions of the selection theorem.** -/
theorem refKernel_good (hb : 0 < b) (hb1 : b ≤ 1) : GoodKernel 1 (4 / b) (refKernel b) where
  meas := (refKernel_cont hb).measurable
  op _ hu := refKernel_op hb hu
  adj u hu := by
    have e : (fun s t => refKernel b t s) = refKernel b :=
      funext fun s => funext fun t => refKernel_symm hb t s
    rw [e]; exact refKernel_op hb hu
  col_memLp t _ := by
    rw [refKernel_col hb]; exact FrequencyRule.cont_memLp (col_fast hb t).cos_cont
  col t _ := col_sq_le hb hb1 t

/-! ### The variance from below -/

theorem gauss_le_refKernel (hb : 0 < b) (x t : ℝ) : gaussKernel b (x - t) ≤ refKernel b x t := by
  have e1 (m : ℤ) : x - (t + 2*m) = (x - t) - 2*m := by ring
  have e2 (m : ℤ) : x - (-t + 2*m) = (x + t) - 2*m := by ring
  have hs : Summable fun m : ℤ =>
      gaussKernel b (x - (t + 2*m)) + gaussKernel b (x - (-t + 2*m)) := by
    simp only [e1, e2]; exact (images_summable hb _).add (images_summable hb _)
  have h := hs.le_tsum 0 fun m _ =>
    add_nonneg (gaussKernel_nonneg hb.le _) (gaussKernel_nonneg hb.le _)
  refine le_trans ?_ h
  simpa using gaussKernel_nonneg hb.le (x + t)

/-- The kernel composed with itself is the kernel with bandwidth √2 b. So the squared norm of a
column is at least 1/(4b). -/
theorem col_sq_ge (hb : 0 < b) (t : ℝ) : 1 / (4 * b) ≤ ∫ x in (0:ℝ)..1, refKernel b x t ^ 2 := by
  have h2 : 0 < √2 * b := by positivity
  have e : ∫ x in (0:ℝ)..1, refKernel b x t ^ 2 = refKernel (√2 * b) t t := by
    rw [refKernel_series h2, ← (col_sq hb t).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [weight_sq, weight, ← sq]
    congr 2
    have := Real.sq_sqrt (zero_le_two (α := ℝ))
    linear_combination (-(Real.pi * k * b) ^ 2 / 2) * (-this)
  rw [e]
  refine le_trans ?_ (gauss_le_refKernel h2 t t)
  have h3 : √2 * √(2 * Real.pi) ≤ 4 := by
    rw [← Real.sqrt_mul zero_le_two, show (4:ℝ) = √16 by
      rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
  rw [gaussKernel, sub_self]
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    Real.exp_zero]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc √2 * b * √(2 * Real.pi) = √2 * √(2 * Real.pi) * b := by ring
    _ ≤ 4 * b := by gcongr

/-- The variance of one centered column. -/
theorem colVar_ge (h : H1Density f) (hb : 0 < b) (hb1 : b ≤ 1) :
    1 / (8 * b) - ∫ x in (0:ℝ)..1, f x ^ 2 ≤ colVar unitVol (densLaw f) (refKernel b) := by
  have := unitVol_isProb
  have := h.prob
  obtain ⟨F, hF⟩ := density_bound h
  have hd := (refKernel_good hb hb1).data h hF
  have hc := hd.cen_sq
  rw [one_mul, ← sq_ext] at hc
  have h1 : ∀ t : ℝ, 1 / (8 * b) - ∫ x in (0:ℝ)..1, f x ^ 2 ≤
      gram unitVol (densLaw f) (refKernel b) t t := by
    intro t
    have k1 : MemLp (fun x => refKernel b x t) 2 unitVol := by
      rw [refKernel_col hb]; exact FrequencyRule.cont_memLp (col_fast hb t).cos_cont
    have k2 := col_sq_ge hb t
    rw [unit_int] at k2
    have k3 : ∫ x, (1/2 * refKernel b x t ^ 2 - cen (densLaw f) (refKernel b) x ^ 2) ∂unitVol ≤
        gram unitVol (densLaw f) (refKernel b) t t := by
      refine integral_mono ((k1.integrable_sq.const_mul _).sub hd.cen_memLp.integrable_sq)
        ((k1.sub hd.cen_memLp).integrable_mul (k1.sub hd.cen_memLp)) fun x => ?_
      simp only [cenK]
      nlinarith [sq_nonneg (refKernel b x t - 2 * cen (densLaw f) (refKernel b) x)]
    rw [integral_sub (k1.integrable_sq.const_mul _) hd.cen_memLp.integrable_sq,
      integral_const_mul] at k3
    have e : 1 / (8 * b) = 1/2 * (1 / (4 * b)) := by field_simp; norm_num
    rw [e]; linarith
  rw [← hd.colVar_eq]
  have h2 := integral_mono (integrable_const _) (hd.gram_diag_memLp.integrable one_le_two) h1
  simpa using h2

/-! ### The bias -/

theorem coef_ext (f : ℝ → ℝ) (k : ℕ) : coef (ext f) k = coef f k :=
  intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le zero_le_one] at hx; simp only [ext_eq hx]

theorem coef_sub {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (k : ℕ) :
    coef (u - v) k = coef u k - coef v k := by
  rw [coef, coef, coef, ← intervalIntegral.integral_sub
    (mul_int (FrequencyRule.cont_memLp hu) (FrequencyRule.cont_memLp (cosB_cont k)))
    (mul_int (FrequencyRule.cont_memLp hv) (FrequencyRule.cont_memLp (cosB_cont k)))]
  exact intervalIntegral.integral_congr fun x _ => by simp only [Pi.sub_apply]; ring

/-- The squared bias is Σ_k (1 - w_k)² c_k². -/
theorem bias_sum (h : H1Density f) (hb : 0 < b) :
    HasSum (fun k => (1 - weight b k) ^ 2 * coef f k ^ 2) (sqDist (kerOp (refKernel b) f) f) := by
  have hf := image_fast hb (h1_memLp h)
  have hc := h.dens.cont
  have h1 := parseval (hf.cos_cont.sub hc)
  have e3 (k : ℕ) : coef (cosSum (fun k => weight b k * coef f k) - ext f) k =
      weight b k * coef f k - coef f k := by
    rw [coef_sub hf.cos_cont hc, hf.cos_coef, coef_ext]
  rw [sqDist_unit, kerOp_eq hb (h1_memLp h), ← unit_int]
  exact h1.congr_fun fun k => by rw [e3]; ring

/-- The factor of b² in the squared bias. -/
def biasRate (f : ℝ → ℝ) (b : ℝ) : ℝ := ∑' k : ℕ, (1 - weight b k) * (Real.pi * k * coef f k) ^ 2

theorem biasRate_summable (h : H1Density f) (b : ℝ) :
    Summable fun k : ℕ => (1 - weight b k) * (Real.pi * k * coef f k) ^ 2 :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg (by linarith [weight_le_one b k]) (sq_nonneg _))
    (fun k => mul_le_of_le_one_left (sq_nonneg _) (by linarith [weight_pos b k])) (slope_summable h)

theorem biasRate_nonneg (f : ℝ → ℝ) (b : ℝ) : 0 ≤ biasRate f b :=
  tsum_nonneg fun k => mul_nonneg (by linarith [weight_le_one b k]) (sq_nonneg _)

theorem biasRate_tendsto (h : H1Density f) : Tendsto (biasRate f) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (biasRate f) (𝓝 0) (𝓝 (∑' _ : ℕ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence (slope_summable h) (fun k => ?_)
      (Eventually.of_forall fun b k => ?_)
    · have hc : Continuous fun b => (1 - weight b k) * (Real.pi * k * coef f k) ^ 2 := by
        unfold weight; fun_prop
      simpa [weight] using hc.tendsto 0
    · have h1 := weight_pos b k
      have h2 := weight_le_one b k
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
  rwa [tsum_zero] at h1

/-- **The squared bias is o(b²).** -/
theorem bias_le (h : H1Density f) (hb : 0 < b) :
    sqDist (kerOp (refKernel b) f) f ≤ b ^ 2 * biasRate f b := by
  refine hasSum_le (fun k => ?_) (bias_sum h hb) ((biasRate_summable h b).hasSum.mul_left (b ^ 2))
  have h1 : 1 - weight b k ≤ (Real.pi * k * b) ^ 2 := by
    have := Real.add_one_le_exp (-(Real.pi * k * b) ^ 2 / 2)
    have := sq_nonneg (Real.pi * k * b)
    unfold weight; linarith
  have h2 : 0 ≤ 1 - weight b k := by linarith [weight_le_one b k]
  calc (1 - weight b k) ^ 2 * coef f k ^ 2 = (1 - weight b k) * ((1 - weight b k) * coef f k ^ 2) := by
        ring
    _ ≤ (Real.pi * k * b) ^ 2 * ((1 - weight b k) * coef f k ^ 2) := by gcongr
    _ = _ := by ring

/-- A density that is not uniform has a cosine coefficient of positive frequency. -/
theorem exists_coef (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ k, 0 < k ∧ coef f k ≠ 0 := by
  by_contra! h0
  have hc := h.dens.cont
  have h1 := parseval (hc.sub (continuous_const (y := (1:ℝ))))
  have e3 (k : ℕ) : coef (ext f - fun _ => 1) k = 0 := by
    have e5 : coef (fun _ => 1) k = if 0 = k then 1 else 0 := by
      rw [← cosB_ortho 0 k]
      exact intervalIntegral.integral_congr fun x _ => by simp only [cosB_zero]
    rw [coef_sub hc continuous_const, e5, coef_ext]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : coef f 0 = 1 := by rw [← h.mass, coef]; simp only [cosB_zero, mul_one]
      simp [this]
    · rw [h0 k hk, ite_eq_right hk.ne, sub_zero]
  have h2 : ∫ x in (0:ℝ)..1, (ext f x - 1) ^ 2 = 0 := by
    rw [show (∫ x in (0:ℝ)..1, (ext f x - 1) ^ 2) = _ from h1.tsum_eq.symm]
    simp only [e3]; simp
  obtain ⟨x, hx, h3⟩ := hne
  have h4 : 0 < ∫ x in (0:ℝ)..1, (ext f x - 1) ^ 2 := by
    refine intervalIntegral.integral_pos zero_lt_one
      ((hc.sub continuous_const).pow 2).continuousOn (fun _ _ => sq_nonneg _) ⟨x, hx, ?_⟩
    have : ext f x - 1 ≠ 0 := by rw [ext_eq hx]; exact sub_ne_zero.2 h3
    positivity
  linarith

/-- **The bias from below**, for a density that is not uniform. -/
theorem bias_ge (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : ∃ κ : ℝ, 0 < κ ∧
    ∀ b, 0 < b → b ≤ 1 → κ * b ^ 4 ≤ sqDist (kerOp (refKernel b) f) f := by
  obtain ⟨k, hk, h0⟩ := exists_coef h hne
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  set V := (Real.pi * k) ^ 2 / 2 with hV
  have hV0 : 0 < V := by positivity
  refine ⟨(V / (1 + V)) ^ 2 * coef f k ^ 2, by positivity, fun b hb hb1 => ?_⟩
  refine le_trans ?_ (le_hasSum (bias_sum h hb) k fun j _ => by positivity)
  have h1 : V / (1 + V) * b ^ 2 ≤ 1 - weight b k := by
    have e : weight b k = (Real.exp (V * b ^ 2))⁻¹ := by
      rw [weight, ← Real.exp_neg, hV]; congr 1; ring
    have h2 := Real.add_one_le_exp (V * b ^ 2)
    have h3 : 0 < V * b ^ 2 := by positivity
    have h4 : weight b k ≤ (V * b ^ 2 + 1)⁻¹ := by rw [e]; gcongr
    have h5 : V / (1 + V) * b ^ 2 ≤ 1 - (V * b ^ 2 + 1)⁻¹ := by
      have e2 : 1 - (V * b ^ 2 + 1)⁻¹ = V * b ^ 2 / (V * b ^ 2 + 1) := by field_simp; ring
      rw [e2, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_left h3.le (by positivity) ?_
      nlinarith [pow_le_one₀ (n := 2) hb.le hb1]
    linarith
  calc _ = (V / (1 + V) * b ^ 2) ^ 2 * coef f k ^ 2 := by ring
    _ ≤ _ := by gcongr

/-! ### The risk -/

/-- The mean squared error of the kernel estimate with bandwidth b. -/
def risk (f : ℝ → ℝ) (n : ℕ) (b : ℝ) : ℝ :=
  ∫ X : Fin n → ℝ, sqDist (kernelPilot b X) f ∂iidLaw (densLaw f) n

theorem risk_nonneg (f : ℝ → ℝ) (n : ℕ) (b : ℝ) : 0 ≤ risk f n b :=
  integral_nonneg fun _ => sqDist_nonneg _ _

theorem risk_eq (h : H1Density f) (hn : 0 < n) (hb : 0 < b) (hb1 : b ≤ 1) : risk f n b =
    sqDist (kerOp (refKernel b) f) f + colVar unitVol (densLaw f) (refKernel b) / n :=
  (linPilot_risk h (refKernel_good hb hb1) hn).2

theorem risk_le (h : H1Density f) (hn : 0 < n) (hb : 0 < b) (hb1 : b ≤ 1) :
    risk f n b ≤ b ^ 2 * biasRate f b + 4 / b / n :=
  (linPilot_risk_le h (refKernel_good hb hb1) hn).2.trans
    (add_le_add (bias_le h hb) le_rfl)

/-- A small risk needs a bandwidth that is not too small. -/
theorem risk_ge_inv (h : H1Density f) (hn : 0 < n) (hb : 0 < b) (hb1 : b ≤ 1) :
    1 / (8 * b) - ∫ x in (0:ℝ)..1, f x ^ 2 ≤ n * risk f n b := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := colVar_ge h hb hb1
  have h2 : 0 ≤ n * sqDist (kerOp (refKernel b) f) f := mul_nonneg hn'.le (sqDist_nonneg _ _)
  rw [risk_eq h hn hb hb1, mul_add, mul_div_cancel₀ _ hn'.ne']
  linarith

/-- If f is not uniform, a small risk needs a small bandwidth. -/
theorem risk_ge_pow (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : ∃ κ : ℝ, 0 < κ ∧
    ∀ n : ℕ, 0 < n → ∀ b, 0 < b → b ≤ 1 → κ * b ^ 4 ≤ risk f n b := by
  have := unitVol_isProb
  have := h.prob
  obtain ⟨κ, h1, h2⟩ := bias_ge h hne
  refine ⟨κ, h1, fun n hn b hb hb1 => (h2 b hb hb1).trans ?_⟩
  rw [risk_eq h hn hb hb1]
  exact le_add_of_nonneg_right (div_nonneg KerData.colVar_nonneg n.cast_nonneg)

end OracleCount.PilotCv
