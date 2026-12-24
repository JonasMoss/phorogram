module
public import HaarRisk.Pair
public import Information.Achieve
public import Information.Positive
public import Budget.LimitFun
import Mathlib.Tactic

/-! Round the preferred 40–60 block width to integer subdivisions of
a fixed macroblock, and pass the upper bound through the density integral. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk.Adaptive
open GeneralPilot SharpRisk Information Budget

local notation "γ₂" => Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)
private def clip (a b t : ℝ) (p : ℝ × ℝ) := min (a^2*t^3*6/100) (b * pairSq p)
variable {a b t u : ℝ}

private theorem clip_int (a : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    Integrable (clip a b t) γ₂ := by
  have hc : Continuous (clip a b t) := by unfold clip pairSq; fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable (a^2*t^3*6/100) (ae_of_all _ fun p => ?_)
  unfold clip pairSq
  rw [Real.norm_of_nonneg (by positivity)]
  exact min_le_left _ _

private theorem cost_bounds (a : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    0 ≤ cost a b t ∧ cost a b t ≤ (b + a^2*t^3/12)/t := by
  have h0 : 0 ≤ ∫ p, clip a b t p ∂γ₂ :=
    integral_nonneg fun p => by unfold clip pairSq; positivity
  have h1 := integral_mono (clip_int a hb ht) (integrable_const (a^2*t^3*6/100))
    (fun p => min_le_left _ _)
  rw [integral_const, probReal_univ, one_smul] at h1
  unfold cost
  unfold clip at h0 h1
  constructor
  · exact div_nonneg (by linarith [show 0 ≤ a^2*t^3 by positivity]) ht.le
  · exact div_le_div_of_nonneg_right (by linarith) ht.le

private theorem cost_mono (a : ℝ) (hb : 0 ≤ b) (hu : 0 < u) (hut : u ≤ t) :
    cost a b u * u ≤ cost a b t * t := by
  have ht := hu.trans_le hut
  rw [cost,cost,div_mul_cancel₀ _ hu.ne',div_mul_cancel₀ _ ht.ne']
  apply add_le_add
  · linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hut 3) (sq_nonneg a)]
  · refine integral_mono (clip_int a hb hu) (clip_int a hb ht) fun p => min_le_min ?_ le_rfl
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hut 3) (sq_nonneg a)]

private theorem model_le {T j : ℕ} (hT : 0 < T) (hj : j < T^2) :
    model a b T ≤ cost a b ((T:ℝ)/(j+1:ℝ)) := by
  rw [model, dite_eq_left hT]
  exact Finset.inf'_le _ (Finset.mem_range.mpr hj)

private theorem model_bounds (a : ℝ) (hb : 0 ≤ b) (T : ℕ) :
    0 ≤ model a b T ∧ model a b T ≤ b + a^2/12 := by
  rcases T.eq_zero_or_pos with rfl|hT
  · simp [model]; positivity
  constructor
  · rw [model,dite_eq_left hT]
    exact Finset.le_inf' _ _ fun j _ => (cost_bounds a hb (by positivity)).1
  · refine (model_le (j := T-1) hT (by nlinarith [Nat.sub_lt hT one_pos])).trans ?_
    rw [Nat.cast_sub hT, Nat.cast_one, sub_add_cancel,div_self (by positivity)]
    simpa using (cost_bounds a hb zero_lt_one).2

private theorem measurable_model (T : ℕ) :
    Measurable (fun x : ℝ × ℝ => model x.1 x.2 T) := by
  by_cases h : 0 < T
  · have hc (t : ℝ) : Measurable (fun x : ℝ × ℝ => cost x.1 x.2 t) := by
      have hi : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => clip z.1.1 z.1.2 t z.2) := by
        unfold clip pairSq; fun_prop
      exact Measurable.div (Measurable.add (by fun_prop)
        (hi.stronglyMeasurable.integral_prod_right' (ν := γ₂)).measurable) measurable_const
    simp only [model, dite_eq_left h]
    apply measurable_of_Iio
    intro c
    simp only [preimage,mem_Iio,Finset.inf'_lt_iff,ofPred_exists]
    refine MeasurableSet.iUnion fun j => ?_
    by_cases hj : j ∈ Finset.range (T^2)
    · simp only [hj,true_and]
      exact
        measurableSet_lt (hc _) measurable_const
    · simp [hj]
  · simp only [model, dite_eq_right h]
    exact measurable_const

private theorem model_round (a : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    ∀ᶠ T : ℕ in atTop, model a b T ≤ cost a b t + cost a b t * t / T := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (1/t))]
    with T hT hbig
  let j := ⌊(T:ℝ)/t⌋₊
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hj : (j : ℝ) ≤ T / t := Nat.floor_le (by positivity)
  have hj' : j < T^2 := by
    have hh := mul_lt_mul_of_pos_left hbig hT'
    have h : (j:ℝ) < (T : ℝ)^2 := by rw [sq]; exact hj.trans_lt (by simpa [div_eq_mul_inv] using hh)
    exact_mod_cast h
  have hu : (T:ℝ)/(j+1 : ℝ) ≤ t := by
    rw [div_le_iff₀ (by positivity : 0 < (j+1:ℝ)), mul_comm]
    exact ((div_lt_iff₀ ht).mp (Nat.lt_floor_add_one ((T:ℝ)/t))).le
  refine (model_le hT hj').trans ?_
  have hct := mul_nonneg (cost_bounds a hb ht).1 ht.le
  calc
    _ ≤ cost a b t*t / ((T:ℝ)/(j+1 : ℝ)) := (le_div_iff₀ (by positivity)).mpr
      (cost_mono a hb (by positivity) hu)
    _ = cost a b t*t * (j+1 : ℝ) / T := by field_simp
    _ ≤ cost a b t*t * (T/t+1) / T := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hct) hT'.le
    _ = _ := by field_simp

private theorem width_choice (ha : a ≠ 0) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ cost a b t < 0.681*(b*|a|)^(2/3:ℝ) := by
  let w := (b/a^2)^(1/3:ℝ)
  have hw : 0 < w := by unfold w; positivity
  have hw3 : w^3 = b/a^2 := by
    unfold w
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ b/a^2)]
    norm_num
  have he : b/w = (b*|a|)^(2/3:ℝ) := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [div_pow,hw3,← Real.rpow_mul_natCast (by positivity : 0 ≤ b*|a|)]
    norm_num [mul_pow]
    field_simp
  let t := (53/20)*w
  have ht : 0 < t := by unfold t; positivity
  have h3 : a^2*t^3 = b*(53/20)^3 := by unfold t; rw [mul_pow,hw3]; field_simp
  have heq : cost a b t = risk pairMean * (b/w) := by
    rw [cost,h3, show b * (53/20)^3 * 6/100 = b*(446631/400000) by ring]
    simp_rw [← mul_min_of_nonneg _ _ hb.le]
    rw [integral_const_mul]
    unfold risk pairMean pairLoss t pairSq
    ring
  refine ⟨t,ht,?_⟩
  rw [heq,← he]
  exact mul_lt_mul_of_pos_right gaussian_separation.1 (by positivity)

private def goal (a b : ℝ) := 0.681*(b*|a|)^(2/3:ℝ)

/-- Positive excess converges to zero. At zero density or slope the
desired width is approached by shrinking or expanding a block. -/
private theorem excess_zero (a : ℝ) (hb : 0 ≤ b) :
    Tendsto (fun T => max (model a b T - goal a b) 0) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc; exact Eventually.of_forall fun _ => hc.trans_le (le_max_right _ _)
  intro c hc
  suffices h : ∃ t : ℝ, 0 < t ∧ cost a b t < goal a b + c by
    obtain ⟨t,ht,hl⟩ := h
    have hz : Tendsto (fun T : ℕ => cost a b t * t / (T:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [model_round a hb ht,hz.eventually_lt_const (sub_pos.mpr hl)] with T hT he
    exact max_lt (by linarith) hc
  rcases hb.eq_or_lt with rfl|hb'
  · have hz : Tendsto (fun t : ℝ => a^2*t^2/12) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => a^2*t^2/12) by fun_prop).tendsto 0
    obtain ⟨t,ht,h⟩ := (eventually_mem_nhdsWithin.and
      (hz.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) |>.eventually_lt_const hc)).exists
    have ht' : 0 < t := ht
    refine ⟨t,ht',(cost_bounds a le_rfl ht').2.trans_lt ?_⟩
    simpa [goal,show a^2*t^3/12/t = a^2*t^2/12 by field_simp] using h
  by_cases ha : a = 0
  · subst a
    obtain ⟨t,ht,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (((tendsto_const_nhds (x := b)).div_atTop tendsto_id).eventually_lt_const hc)).exists
    refine ⟨t,ht,(cost_bounds 0 hb ht).2.trans_lt ?_⟩
    simpa [goal] using h
  obtain ⟨t,ht,h⟩ := width_choice ha hb'
  exact ⟨t,ht,h.trans (lt_add_of_pos_right _ hc)⟩

/-- A fixed finite block menu beats the balanced-tree information floor. -/
theorem model_lt_haar {f : ℝ → ℝ} (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ T : ℕ, 0 < T ∧ (∫ x, model (slopeOf f x) (ext f x) T ∂unitVol) < haarK * J f := by
  have hD := hf.dens
  let g := slopeOf f
  let H := fun x => goal (g x) (ext f x)
  let V := fun (T : ℕ) x => model (g x) (ext f x) T
  let E := fun T x => max (V T x - H x) 0
  have hg : AEMeasurable g unitVol := (hD.int 0 1).1.aestronglyMeasurable.aemeasurable
  have hg2 : Integrable (fun x => g x^2) unitVol := (hD.sq 0 1).1
  have hin : Integrable (ext f) unitVol := (hD.cont.intervalIntegrable _ _).1
  have hi : Integrable H unitVol := by
    refine ((riskDensity_integrable hf).1.const_mul (0.681:ℝ)).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
      with x hx
    simp only [H,goal,g,slopeOf,ext_eq (Ioc_subset_Icc_self hx),indicator_of_mem hx]
  have h0 (x : ℝ) : 0 ≤ H x := by
    have := hD.nonneg x
    unfold H goal; positivity
  have hm (T : ℕ) : AEStronglyMeasurable (V T) unitVol :=
    ((measurable_model T).comp_aemeasurable
      (hg.prodMk hD.cont.measurable.aemeasurable)).aestronglyMeasurable
  have hV (T : ℕ) : Integrable (V T) unitVol :=
    (hin.add (hg2.div_const 12)).mono' (hm T) (ae_of_all _ fun x => by
      obtain ⟨h1,h2⟩ := model_bounds (g x) (hD.nonneg x) T
      rw [Real.norm_of_nonneg h1]
      exact h2)
  have hE (T : ℕ) : Integrable (E T) unitVol := ((hV T).sub hi).sup (integrable_const 0)
  have hlim : Tendsto (fun T => ∫ x, E T x ∂unitVol) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := unitVol)]
    refine tendsto_integral_of_dominated_convergence (fun x => ext f x + g x^2/12)
      (fun T => (hE T).aestronglyMeasurable) (hin.add (hg2.div_const 12)) (fun T => ?_)
      (ae_of_all _ fun x => excess_zero (g x) (hD.nonneg x))
    refine ae_of_all _ fun x => ?_
    have hb := hD.nonneg x
    rw [Real.norm_of_nonneg (show 0 ≤ E T x from le_max_right _ _)]
    exact max_le ((sub_le_self _ (h0 x)).trans (model_bounds _ hb T).2) (by positivity)
  have hH : (∫ x, H x ∂unitVol) = 0.681 * J f := by
    unfold J
    rw [← ext_integral f,intervalIntegral.integral_of_le zero_le_one,← integral_const_mul]
    rfl
  have hgap : 0.681 * J f < haarK * J f :=
    mul_lt_mul_of_pos_right (by linarith only [haarK_lower]) (J_pos hf hne)
  obtain ⟨T,hT,h⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually_lt_const (sub_pos.mpr hgap))).exists
  refine ⟨T,hT,(integral_mono (hV T) (hi.add (hE T)) ?_).trans_lt ?_⟩
  · intro x
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  · simp only [Pi.add_apply]
    rw [integral_add hi (hE T),hH]
    linarith

end OracleCount.HaarRisk.Adaptive
