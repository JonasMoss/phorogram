module
public import RegularSecond.AIC.LogLinear

/-! # Centering the linear log term
See oracle/notes/regular-ranking.md sections 13.1 and 15.4. -/
open MeasureTheory Real Filter Set
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {v : ℝ → ℝ} {A δ : ℝ}

private theorem dev_bounds {x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : c ≤ y) :
    0 ≤ x*log (x/y) - (x-y) ∧ x*log (x/y) - (x-y) ≤ (x-y)^2/c := by
  have p := hc.trans_le hy
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos p hx)) hx.le
  rw [log_div p.ne' hx.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hx.ne',mul_one] at a
  refine ⟨by rw [log_div hx.ne' p.ne']; linarith,?_⟩
  have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx p)) hx.le
  refine (sub_le_sub b (le_refl (x-y))).trans (le_trans ?_
    (div_le_div_of_nonneg_left (sq_nonneg _) hc hy))
  exact le_of_eq (by field_simp)

theorem mean_bias (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) :
    (∫ x in (0:ℝ)..1, f x * logResidual f m x) = bias f m ∧
    0 ≤ bias f m ∧ bias f m ≤ OracleCount.RegularSecond.bias f (1/m) 0 / c := by
  let g := avg f (1/m) 0
  let L := fun x => f x * logResidual f m x
  let D := fun x => L x - (f x - g x)
  have H : 0 < (1:ℝ)/m := by positivity
  have a : Integrable (fun x => (f x - g x)^2) :=
    (hf.memLp.sub (memLp_avg H hf.memLp)).integrable_sq
  have u (x) (hx : x ∈ Ioc (0:ℝ) 1) : c ≤ g x := by
    have hxc : x ∈ cell (1 / (m:ℝ)) 0 (bin (1 / m) 0 x) := (bin_eq_iff H).mp rfl
    obtain ⟨j,hj,e⟩ : ∃ j ∈ Finset.range m, (j:ℤ) = bin (1 / m) 0 x := by
      by_contra z; push Not at z; exact cell_outside hm z hxc hx
    have hu : x ∈ ucell m j := by rw [ucell,e]; exact hxc
    unfold g
    rw [avg_ucell hm hu,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (pr_lower hf hb hm hj)
  have t (x) (hx : x ∈ Ioc (0:ℝ) 1) : 0 ≤ D x ∧ D x ≤ (f x-g x)^2/c :=
    dev_bounds hc (hc.trans_le (hb x hx)) (u x hx)
  have di : IntervalIntegrable D volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (a.div_const c).integrableOn.mono'
      (((hf.measurable.mul (measurable_residual hf m)).sub
        (hf.measurable.sub (measurable_avg f _))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change ‖D x‖ ≤ _
    rw [norm_of_nonneg (t x hx).1]
    exact (t x hx).2
  have ig : Integrable g := integrable_avg H hf.integrable
  have r : IntervalIntegrable (fun x => f x - g x) volume 0 1 :=
    (hf.integrable.sub ig).intervalIntegrable
  have li : IntervalIntegrable L volume 0 1 := by simpa [D] using di.add r
  have z : (∫ x in (0:ℝ)..1, f x - g x) = 0 := by
    rw [integral_ucells hm r]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [setIntegral_congr_fun (measurableSet_ucell m j) (g := fun x => f x - m*pr f m j)
      (fun x hx => by dsimp [g]; rw [avg_ucell hm hx]; rfl),
      integral_sub hf.integrable.integrableOn (integrableOn_const (volume_ucell_ne m j)),
      setIntegral_const,volume_ucell hm,smul_eq_mul]
    change pr f m j - _ = _
    field_simp
    ring
  have ie : IntervalIntegrable (fun x => f x * log (f x)) volume 0 1 :=
    (continuous_mul_log.comp_continuousOn hf.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have e : (∫ x in (0:ℝ)..1, L x) = bias f m := by
    rw [integral_ucells hm li,bias,integral_ucells hm ie,base,empirical,← sub_eq_add_neg,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [setIntegral_congr_fun (measurableSet_ucell m j)
      (g := fun x => f x*log (f x) - f x*log (m*pr f m j)) (fun x hx => ?_)]
    · have sub := ucell_subset hm (Finset.mem_range.mp hj)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at ie
      rw [integral_sub (ie.mono_set sub) (hf.integrable.integrableOn.mul_const _),
        integral_mul_const]
      rfl
    · have p := hc.trans_le (hb x (ucell_subset hm (Finset.mem_range.mp hj) hx))
      have q := hc.trans_le (u x (ucell_subset hm (Finset.mem_range.mp hj) hx))
      unfold L logResidual
      unfold g at q
      rw [log_div p.ne' q.ne',avg_ucell hm hx,mul_sub]
      rfl
  have b : (∫ x in (0:ℝ)..1, D x) = bias f m := by
    unfold D
    rw [intervalIntegral.integral_sub li r,z,sub_zero,e]
  refine ⟨e,?_⟩
  rw [← b,intervalIntegral.integral_of_le zero_le_one]
  constructor
  · exact setIntegral_nonneg measurableSet_Ioc fun x hx => (t x hx).1
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at di
    refine (setIntegral_mono_on di (a.div_const c).integrableOn measurableSet_Ioc
      (fun x hx => (t x hx).2)).trans ?_
    rw [integral_div]
    exact div_le_div_of_nonneg_right (setIntegral_le_integral a
      (.of_forall fun x => sq_nonneg _)) hc.le

theorem scaled_bias_zero (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x) :
    Tendsto (fun m : ℕ => (m:ℝ)*bias f m) atTop (𝓝 0) := by
  obtain ⟨B,hB,b⟩ := hf.bias_upper
  have t : Tendsto (fun m : ℕ => B/c/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ t
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨_,p,q⟩ := mean_bias hf hc hb hm
  rw [norm_of_nonneg (mul_nonneg (Nat.cast_nonneg m) p)]
  exact (mul_le_mul_of_nonneg_left (q.trans
    (div_le_div_of_nonneg_right (b m hm).2 hc.le)) (Nat.cast_nonneg m)).trans_eq (by field_simp)

def centeredCov (f : ℝ → ℝ) (m k : ℕ) := whiteCov f m k - bias f m * bias f k

theorem centered_diag (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x) :
    Tendsto (fun m : ℕ => (m:ℝ)*m*centeredCov f m m) atTop (𝓝 (fisher f f'/12)) := by
  have s := scaled_bias_zero hf hc hb
  have h := (cross_diag hf hc hb).sub (s.mul s)
  rw [mul_zero,sub_zero] at h
  exact h.congr fun m => by rw [cross_eq,centeredCov]; ring

theorem centered_far {a : ℕ → ℝ} (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop) :
    Tendsto (fun p => (p.2.1:ℝ)*p.2.2*centeredCov f p.2.1 p.2.2) (farF a) (𝓝 0) := by
  have s := scaled_bias_zero hf hc hb
  have u := s.comp ((nearF_m ha).comp (farF_fst a))
  have w := s.comp ((nearF_m ha).comp (farF_snd a))
  have h := (cross_far hf hc hb ha).sub (u.mul w)
  rw [mul_zero,sub_zero] at h
  exact h.congr fun p => by simp only [Function.comp_apply,cross_eq,centeredCov]; ring

theorem centered_corr_far {a : ℕ → ℝ} (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop) :
    (∀ᶠ m in atTop, 0 < centeredCov f m m) ∧
    Tendsto (fun p => corr (centeredCov f) p.2.1 p.2.2) (farF a) (𝓝 0) :=
  corr_zero ha (div_pos (fisher_pos hf hc hb) (by norm_num : (0:ℝ)<12))
    (centered_far hf hc hb ha) (centered_diag hf hc hb)

end OracleCount.RegularSecond.AIC.LogScore
