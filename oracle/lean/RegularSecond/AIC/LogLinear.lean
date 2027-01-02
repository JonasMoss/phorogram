module
public import RegularSecond.AIC.LogProduct

/-! # Vanishing correlation of the linear log terms
See oracle/notes/regular-ranking.md sections 13.3 and 15.4. -/
open MeasureTheory Real Filter Set
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {v : ℝ → ℝ} {A δ : ℝ}

variable {a : ℕ → ℝ}

def fisher (f f' : ℝ → ℝ) := ∫ x in (0:ℝ)..1, info f f' x

private theorem version_info (hv : ∀ᵐ x, x ∈ Icc (0:ℝ) 1 → v x = f' x) :
    (∫ x in (0:ℝ)..1, info f v x) = fisher f f' := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hv] with x h hx
  rw [uIoc_of_le zero_le_one] at hx
  unfold info
  rw [h (Ioc_subset_Icc_self hx)]

theorem fisher_pos (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x) : 0 < fisher f f' := by
  obtain ⟨s,h,hv⟩ := hf.version
  rw [← version_info hv]
  exact info_pos hf hc hb h

private theorem saw_mean :
    (∫ x in (0:ℝ)..1, (max (-1) (min x 1) - 1/2)) = 0 := by
  rw [intervalIntegral.integral_congr fun x hx => saw_unit hx,
    intervalIntegral.integral_sub (by simp) (by simp), integral_id]
  norm_num

theorem cross_far (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop) :
    Tendsto (fun p => cross f p.2.1 p.2.2) (farF a) (𝓝 0) := by
  obtain ⟨s,h,hp⟩ := hf.slopeData
  have t := equidist (farF_free ha) (info_integrable hf hc hb h)
    (g := fun x => max (-1) (min x 1) - 1/2)
    (g' := fun x => max (-1) (min x 1) - 1/2) (by fun_prop) (by fun_prop) saw_le saw_le
  simp only [saw_fract, Int.cast_natCast, saw_mean, mul_zero] at t
  have q : Tendsto (fun p => phaseCross f s p.2.1 p.2.2) (farF a) (𝓝 0) := t
  have e := cross_error hf hc hb h hp ((nearF_m ha).comp (farF_fst a))
    ((nearF_m ha).comp (farF_snd a))
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using e.add q

theorem cross_diag (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x) :
    Tendsto (fun m => cross f m m) atTop (𝓝 (fisher f f'/12)) := by
  obtain ⟨s,h,hv⟩ := hf.version
  have t := equidist (free_square (show Tendsto (fun m : ℕ => m) atTop atTop from tendsto_id))
    (info_integrable hf hc hb h) (g := fun x => (max (-1) (min x 1) - 1/2)^2)
    (g' := fun _ => 1) (B := 4) (by fun_prop) (by fun_prop)
    (fun x => by rw [abs_pow]; nlinarith [saw_le x, abs_nonneg (max (-1) (min x 1) - 1/2)])
    (fun x => by norm_num)
  have h0 : ∫ x in (0:ℝ)..1, (max (-1) (min x 1) - 1/2) ^ 2 = 1/12 := by
    rw [intervalIntegral.integral_congr (g := fun x => (x - 1/2) ^ 2)
      fun x hx => by simp only [saw_unit hx],
      intervalIntegral.integral_comp_sub_right (fun x => x ^ 2) (1/2), integral_pow]
    norm_num
  simp only [saw_fract, Int.cast_natCast,h0,intervalIntegral.integral_const,
    version_info hv] at t
  have q : Tendsto (fun m => phaseCross f s m m) atTop (𝓝 (fisher f f'/12)) := by
    convert! t using 1
    · ext m; unfold phaseCross wave; simp only [mul_one,pow_two,mul_assoc]
    · simp; ring
  have e := cross_error hf hc hb h (hf.prim hv) tendsto_id tendsto_id
  simpa using e.add q

/-- Covariance of the white noise integrals of b_m and b_k, before division by √n. -/
def whiteCov (f : ℝ → ℝ) (m k : ℕ) :=
  ∫ x in (0:ℝ)..1, logResidual f m x * logResidual f k x * f x

theorem cross_eq (f : ℝ → ℝ) (m k : ℕ) :
    cross f m k = (m:ℝ)*k * whiteCov f m k := by
  rw [cross,whiteCov,← intervalIntegral.integral_const_mul]
  congr 1
  ext x
  ring

def corr (K : ℕ → ℕ → ℝ) (m k : ℕ) :=
  K m k / √(K m m * K k k)

theorem corr_zero {K : ℕ → ℕ → ℝ} {J : ℝ} (ha : Tendsto a atTop atTop)
    (hj : 0 < J)
    (hu : Tendsto (fun p => (p.2.1:ℝ)*p.2.2*K p.2.1 p.2.2) (farF a) (𝓝 0))
    (hd : Tendsto (fun m : ℕ => (m:ℝ)*m*K m m) atTop (𝓝 J)) :
    (∀ᶠ m in atTop, 0 < K m m) ∧
    Tendsto (fun p => corr K p.2.1 p.2.2) (farF a) (𝓝 0) := by
  have pos : ∀ᶠ m in atTop, 0 < K m m := by
    filter_upwards [hd.eventually_const_lt hj] with m h
    exact pos_of_mul_pos_right h (by positivity)
  have hm := (nearF_m ha).comp (farF_fst a)
  have hk := (nearF_m ha).comp (farF_snd a)
  have z := hu.div ((hd.comp hm).mul (hd.comp hk)).sqrt (by positivity)
  rw [zero_div] at z
  refine ⟨pos,z.congr' ?_⟩
  filter_upwards [hm.eventually_gt_atTop 0,hk.eventually_gt_atTop 0] with p m k
  simp only [Function.comp_apply,Pi.div_apply,corr] at m k ⊢
  rw [show (p.2.1:ℝ)*p.2.1*K p.2.1 p.2.1*((p.2.2:ℝ)*p.2.2*K p.2.2 p.2.2) =
      ((p.2.1:ℝ)*p.2.2)^2*(K p.2.1 p.2.1*K p.2.2 p.2.2) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (by positivity),mul_div_mul_left _ _ (by positivity)]

theorem white_corr_far (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop) :
    (∀ᶠ m in atTop, 0 < whiteCov f m m) ∧
    Tendsto (fun p => corr (whiteCov f) p.2.1 p.2.2) (farF a) (𝓝 0) := by
  apply corr_zero ha (div_pos (fisher_pos hf hc hb) (by norm_num : (0:ℝ)<12))
  · simpa only [cross_eq] using cross_far hf hc hb ha
  · simpa only [cross_eq] using cross_diag hf hc hb

end OracleCount.RegularSecond.AIC.LogScore
