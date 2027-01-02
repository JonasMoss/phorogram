module
public import RegularSecond.AIC.LogSaw

/-! # Comparing the linear covariance with a weighted phase integral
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

def cross (f : ℝ → ℝ) (m k : ℕ) :=
  ∫ x in (0:ℝ)..1, (m * logResidual f m x) * (k * logResidual f k x) * f x

def info (f v : ℝ → ℝ) (x : ℝ) := v x ^ 2 / f x

def phaseCross (f v : ℝ → ℝ) (m k : ℕ) :=
  ∫ x in (0:ℝ)..1, info f v x * wave m x * wave k x

theorem info_integrable (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x) (h : SlopeL2 v A) :
    IntervalIntegrable (info f v) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (h.sq.integrable_sq.integrableOn.div_const c).mono'
    ((h.meas.pow_const 2).div hf.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  change ‖v x ^ 2 / f x‖ ≤ v x ^ 2 / c
  rw [norm_of_nonneg (div_nonneg (sq_nonneg _) (hf.nonneg x))]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hc (hb x hx)

theorem info_pos (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x) (h : SlopeL2 v (slopeEnergy f')) :
    0 < ∫ x in (0:ℝ)..1, info f v x := by
  obtain ⟨F,hF,b⟩ := hf.bounded
  have hp := zero_lt_one.trans_le hF
  have iv : IntervalIntegrable (fun x => v x ^ 2) volume 0 1 := h.sq.integrable_sq.intervalIntegrable
  refine lt_of_lt_of_le ?_ (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (iv.div_const F) (info_integrable hf hc hb h) fun x hx =>
      div_le_div_of_nonneg_left (sq_nonneg _) (hc.trans_le (hb x ⟨hx.1,hx.2.le⟩)) (b x))
  rw [intervalIntegral.integral_div,intervalIntegral.integral_of_le zero_le_one,h.energy]
  exact div_pos hf.nonuniform hp

private theorem products {x y a b u : ℝ} (hd : 0 < δ)
    (hx : |x| ≤ |u|) (hy : |y| ≤ |u|) :
    |a*b-x*y| ≤ δ*u^2 + (1+1/δ)*((a-x)^2+(b-y)^2) := by
  have aux (z : ℝ) : 2*(|z| * |u|) ≤ δ*u^2 + 1/δ*z^2 := by
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hd]
    nlinarith [sq_nonneg (|z| - δ*|u|),sq_abs z,congrArg (fun t => δ^2*t) (sq_abs u)]
  have p := (mul_le_mul_of_nonneg_left hy (abs_nonneg (a-x)))
  have q := (mul_le_mul_of_nonneg_left hx (abs_nonneg (b-y)))
  rw [show a*b-x*y = (a-x)*y + (b-y)*x + (a-x)*(b-y) by ring]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul]
  have t : 2*(|a-x| * |b-y|) ≤ (a-x)^2 + (b-y)^2 := by
    nlinarith [sq_nonneg (|a-x|-|b-y|),sq_abs (a-x),sq_abs (b-y)]
  linarith only [p,q,t,aux (a-x),aux (b-y),
    show 0 ≤ (1+1/δ)*((a-x)^2+(b-y)^2) by positivity]

private theorem error_bound (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x) (h : SlopeL2 v A) (hd : 0 < δ)
    (im : IntervalIntegrable (fun x => remainder f v m x ^ 2) volume 0 1)
    (ik : IntervalIntegrable (fun x => remainder f v k x ^ 2) volume 0 1) :
    |cross f m k - phaseCross f v m k| ≤
      (δ*A + (1+1/δ)*((∫ x in (0:ℝ)..1, remainder f v m x ^ 2) +
        ∫ x in (0:ℝ)..1, remainder f v k x ^ 2))/c := by
  let L := fun x => (m * logResidual f m x) * (k * logResidual f k x) * f x
  let P := fun x => info f v x * wave m x * wave k x
  let U := fun x => (δ*v x^2 + (1+1/δ)*(remainder f v m x^2 + remainder f v k x^2))/c
  have iv : IntervalIntegrable (fun x => v x ^ 2) volume 0 1 := h.sq.integrable_sq.intervalIntegrable
  have iu : IntervalIntegrable U volume 0 1 :=
    ((iv.const_mul δ).add ((im.add ik).const_mul _)).div_const _
  have ml : Measurable L := (((measurable_residual hf m).const_mul _).mul
    ((measurable_residual hf k).const_mul _)).mul hf.measurable
  have mp : Measurable P := ((((h.meas.pow_const 2).div hf.measurable).mul
    (measurable_wave m)).mul (measurable_wave k))
  have ip : IntervalIntegrable P volume 0 1 := by
    refine (info_integrable hf hc hb h).mono_fun mp.aestronglyMeasurable
      (.of_forall fun x => ?_)
    unfold P
    beta_reduce
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (wave_bound k x)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (wave_bound m x))
  have bound (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : ‖L x - P x‖ ≤ U x := by
    have a := hc.trans_le (hb x hx)
    have t (j) : |v x * wave j x| ≤ |v x| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (wave_bound j x)
    have e : L x - P x =
        ((f x*(m*logResidual f m x))*(f x*(k*logResidual f k x)) -
          (v x * wave m x)*(v x * wave k x))/f x := by
      unfold L P info
      field_simp
    rw [e,Real.norm_eq_abs,abs_div,abs_of_pos a]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hc (hb x hx)).trans
      (div_le_div_of_nonneg_right (products hd (t m) (t k)) hc.le)
  have ie : IntervalIntegrable (fun x => L x - P x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at iu ⊢
    exact iu.mono' (ml.sub mp).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall bound))
  have il : IntervalIntegrable L volume 0 1 := by simpa using ie.add ip
  change |(∫ x in (0:ℝ)..1, L x) - ∫ x in (0:ℝ)..1, P x| ≤ _
  rw [← intervalIntegral.integral_sub il ip,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall bound) iu).trans_eq ?_
  unfold U
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add (iv.const_mul _)
    ((im.add ik).const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add im ik,
    show (∫ x in (0:ℝ)..1, v x ^ 2) = A by rw [intervalIntegral.integral_of_le zero_le_one,h.energy]]

theorem cross_error {ι : Type*} {l : Filter ι} {p q : ι → ℕ}
    (hf : UnitH1 f f') (hc : 0 < c) (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x)
    (h : SlopeL2 v A) (hp : Prim f v)
    (u : Tendsto p l atTop) (w : Tendsto q l atTop) :
    Tendsto (fun i => cross f (p i) (q i) - phaseCross f v (p i) (q i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ha := h.energy_nonneg
  let δ := ε*c/(2*A+1)
  have hd : 0 < δ := by unfold δ; positivity
  let η := ε*c/4/(1+1/δ)
  have hy : 0 < η := by unfold η; positivity
  have t := remainder_small hf hc hb h hp hy
  filter_upwards [u.eventually t,w.eventually t] with i a b
  rw [Real.dist_eq,sub_zero]
  refine (error_bound hf hc hb h hd a.1 b.1).trans_lt ?_
  rw [div_lt_iff₀ hc]
  have g := mul_le_mul_of_nonneg_left (add_le_add a.2 b.2) (by positivity : 0 ≤ 1+1/δ)
  have x : δ*(2*A+1) = ε*c := div_mul_cancel₀ _ (by positivity)
  have y : (1+1/δ)*η = ε*c/4 := mul_div_cancel₀ _ (by positivity)
  linarith only [g,x,y,hd]

end OracleCount.RegularSecond.AIC.LogScore
