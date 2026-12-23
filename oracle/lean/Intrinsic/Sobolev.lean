module

public import Count.Energy
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic

/-- A single small energy budget works simultaneously for all short blocks.
The derivative is only in L², with no modulus of continuity assumed. -/
theorem slope_budget {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioc 0 1)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (u E : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ Continuous u ∧
      IntervalIntegrable E volume 0 1 ∧ (∫ x in (0:ℝ)..1, E x) ≤ ε ∧
      ∀ l ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, |x-l| < δ → (g x - u l)^2 ≤ E x := by
  have hg' : MemLp g (ENNReal.ofReal (2:ℝ)) (volume.restrict (Ioc 0 1)) := by
    norm_num; exact hg
  obtain ⟨u, hu, hm⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0:ℝ) < 2) hg' (show 0 < ε/4 by positivity)
  norm_num [Real.rpow_two, Real.norm_eq_abs] at hu hm
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).mpr
    (hg.sub hm).integrable_sq
  simp only [Pi.sub_apply] at hi
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0:ℝ) 1)
      u.continuous.continuousOn) (Real.sqrt (ε/4)) (by positivity)
  refine ⟨u, fun x => 2 * ((g x-u x)^2 + ε/4), δ, hd, u.continuous,
    (hi.add intervalIntegrable_const).const_mul _, ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    linarith
  · intro l hl x hx h
    have ht := hδ x hx l hl (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at ht
    have ha := sq_le_sq' (abs_lt.mp ht).1.le (abs_lt.mp ht).2.le
    rw [Real.sq_sqrt (by positivity)] at ha
    nlinarith [sq_nonneg (g x - u x - (u x-u l))]

/-- Integrated error of a line anchored at the left endpoint. -/
theorem anchored_error {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1)))
    (ftc : ∀ l x, 0 ≤ l → l ≤ x → x ≤ 1 → f x - f l = ∫ t in l..x, g t)
    {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) (b : ℝ) :
    (∫ x in l..r, (f x - f l - b*(x-l))^2) ≤
      (r-l)^2 * ∫ t in l..r, (g t-b)^2 := by
  have iffI (f : ℝ → ℝ) := intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume)
    (by norm_num : (0:ℝ) ≤ 1) (f := f)
  have ig := (iffI _).mpr (hg.integrable (by norm_num))
  have ih := (iffI _).mpr (hg.sub (memLp_const b)).integrable_sq
  change IntervalIntegrable (fun x => (g x-b)^2) volume 0 1 at ih
  have ib := restrict_interval ih hl hlr.le hr
  have hnn : 0 ≤ ∫ t in l..r, (g t-b)^2 :=
    intervalIntegral.integral_nonneg hlr.le fun _ _ => sq_nonneg _
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun x => (f x - f l - b*(x-l))^2)
    (g := fun _ => (r-l) * ∫ t in l..r, (g t-b)^2) hlr.le
    (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
  rw [sq, mul_assoc]
  convert h ?_ using 1
  · rw [intervalIntegral.integral_const, smul_eq_mul]
  intro x hx
  rcases hx.1.eq_or_lt with he | ht
  · subst x
    simpa using mul_nonneg (sub_nonneg.mpr hlr.le) hnn
  have ix := restrict_interval ig hl ht.le (hx.2.trans hr)
  have hy := integral_cauchy ht (ix.sub (intervalIntegrable_const (c := b)))
    (restrict_interval ih hl ht.le (hx.2.trans hr))
  rw [intervalIntegral.integral_sub ix intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm _ b, ← ftc l x hl ht.le (hx.2.trans hr)] at hy
  exact hy.trans ((mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
    le_rfl ht.le hx.2 (Filter.Eventually.of_forall fun _ => sq_nonneg _) ib)
    (sub_nonneg.mpr ht.le)).trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_right hx.2 l) hnn))

/-- Uniform little-o(mesh²) for squared affine approximation error. The same
continuous slope field supplies competitors for every sufficiently fine mesh. -/
theorem affine_little_o {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1)))
    (ftc : ∀ l x, 0 ≤ l → l ≤ x → x ≤ 1 → f x - f l = ∫ t in l..x, g t)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (u : ℝ → ℝ) (δ : ℝ), Continuous u ∧ 0 < δ ∧
      ∀ (a : ℕ → ℝ) (n : ℕ) (w : ℝ), a 0 = 0 → a n = 1 → StrictMono a →
      w < δ → (∀ i < n, a (i+1) - a i ≤ w) →
      (∑ i ∈ Finset.range n, ∫ x in a i..a (i+1),
        (f x - f (a i) - u (a i)*(x-a i))^2) ≤ w^2 * ε := by
  obtain ⟨u,E,δ,hd,hu,hI,hE,h⟩ := slope_budget hg he
  refine ⟨u,δ,hu,hd,?_⟩
  intro a n w ha hb hm hw hmesh
  have hl (i : ℕ) : 0 ≤ a i := ha.symm.trans_le (hm.monotone (Nat.zero_le i))
  have hr (i : ℕ) (hi : i < n) : a (i+1) ≤ 1 := (hm.monotone hi).trans_eq hb
  have ht (i : ℕ) : a i < a (i+1) := hm (Nat.lt_succ_self i)
  have hi (i : ℕ) (hin : i < n) := restrict_interval hI (hl i) (ht i).le (hr i hin)
  apply le_trans _ (mul_le_mul_of_nonneg_left hE (sq_nonneg w))
  have H := intervalIntegral.sum_integral_adjacent_intervals (a := a) hi
  rw [ha,hb] at H
  rw [← H, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hin => ?_
  have hin' := Finset.mem_range.mp hin
  have hri := hr i hin'
  have hJ := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0:ℝ) ≤ 1)).mpr (hg.sub (memLp_const (u (a i)))).integrable_sq
  simp only [Pi.sub_apply] at hJ
  refine (anchored_error hf hg ftc (hl i) hri (ht i) (u (a i))).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr (ht i).le)
    (hmesh i hin') 2) (intervalIntegral.integral_nonneg (ht i).le
      fun _ _ => sq_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg w)
  apply intervalIntegral.integral_mono_on (ht i).le
    (restrict_interval hJ (hl i) (ht i).le hri) (hi i hin')
  intro x hx
  apply h _ ⟨hl i,(ht i).le.trans hri⟩ _ ⟨(hl i).trans hx.1,hx.2.trans hri⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
  exact ((sub_le_sub_right hx.2 _).trans (hmesh i hin')).trans_lt hw

end OracleCount.Intrinsic
