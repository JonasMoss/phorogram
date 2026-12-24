module

public import Information.Classical
public import GeneralPilot.Basic

@[expose] public section

/-! The deterministic finite menu of equal subdivisions and its limiting integrated risk. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OracleCount.Information
open GeneralPilot

/-- Minimum deterministic model risk per unit length on a block of length T.
The admissible subdivision counts run from 1 through T². -/
def modelFixed (a b : ℝ) (T : ℕ) : ℝ :=
  if h : 0 < T then
    (Finset.range (T^2)).inf' (Finset.nonempty_range_iff.mpr (by positivity))
      (fun j : ℕ => a^2 * ((T : ℝ) / (j+1 : ℝ))^2/12 + b * (j+1 : ℝ) / T)
  else 0


theorem target_le_modelFixed {a b : ℝ} (hb : 0 ≤ b) {T : ℕ} (hT : 0 < T) :
    target a b ≤ modelFixed a b T := by
  rw [modelFixed, dite_eq_left hT]
  refine Finset.le_inf' _ _ fun j hj => ?_
  apply (classical_min (a := a) hb (show 0 < (T : ℝ) / (j+1 : ℝ) by positivity)).trans_eq
  field_simp

theorem modelFixed_le {a b : ℝ} {T j : ℕ} (hT : 0 < T) (hj : j < T^2) :
    modelFixed a b T ≤ a^2 * ((T : ℝ) / (j+1 : ℝ))^2/12 + b * (j+1 : ℝ) / T := by
  rw [modelFixed, dite_eq_left hT]
  exact Finset.inf'_le _ (Finset.mem_range.mpr hj)

theorem modelFixed_bound (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (T : ℕ) :
    ‖modelFixed a b T‖ ≤ a^2 / 12 + b := by
  rcases T.eq_zero_or_pos with rfl|hT
  · simp [modelFixed]; positivity
  have hn : 0 ≤ target a b := by unfold target classicalK; positivity
  rw [Real.norm_of_nonneg (hn.trans (target_le_modelFixed hb hT))]
  apply (modelFixed_le (j := T-1) hT (by nlinarith [Nat.sub_lt hT one_pos])).trans_eq
  rw [Nat.cast_sub hT, Nat.cast_one, sub_add_cancel]
  field_simp

/-- Rounding a desired width down to an admissible subdivision only increases
the variance cost, by at most b/T. -/
theorem modelFixed_round (a : ℝ) {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) :
    ∀ᶠ T : ℕ in atTop, modelFixed a b T ≤ a^2/12*t^2 + b/t + b/T := by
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
  refine (modelFixed_le hT hj').trans ?_
  rw [add_assoc]
  apply add_le_add
  · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (sq_nonneg a)
    linarith
  · calc
      _ ≤ b*(T/t + 1)/T := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_left hj 1) hb) hT'.le
      _ = _ := by field_simp

theorem target_optimal_width {a b : ℝ} (ha : a ≠ 0) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ target a b = a^2/12*t^2 + b/t := by
  let t := (6*b/a^2)^(1/3:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht3 : t^3 = 6*b/a^2 := by
    rw [show t = _ from rfl, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 6*b/a^2)]
    norm_num
  have hfirst : a^2/12*t^2 = b/(2*t) := by
    field_simp
    field_simp at ht3
    linarith
  have h6 : ((6:ℝ)^(1/3:ℝ))^3 = 6 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]; norm_num
  have hpow : ((b * |a|)^(2/3:ℝ))^3 = b^2*a^2 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ b*|a|)]
    norm_num [mul_pow]
  refine ⟨t,ht,?_⟩
  rw [hfirst, show b/(2*t)+b/t = 3*b/(2*t) by field_simp; ring]
  apply (pow_left_inj₀ (by unfold target classicalK; positivity) (by positivity)
    (by decide : 3 ≠ 0)).mp
  rw [target, classicalK, mul_pow, div_pow, mul_pow, h6, hpow, div_pow,
    mul_pow, mul_pow, ht3]
  field_simp

theorem modelFixed_tendsto (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (modelFixed a b) atTop (𝓝 (target a b)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact hc.trans_le (target_le_modelFixed hb hT)
  intro c hc
  rcases hb.eq_or_lt with rfl|hb'
  · have hc' : 0 < c := by simpa [target] using hc
    have hz : Tendsto (fun T : ℕ => a^2 * (1 / (T:ℝ))^2 / 12) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := a^2))).mul
        ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop |>.pow 2)).div_const 12
    filter_upwards [eventually_gt_atTop 0, hz.eventually (gt_mem_nhds hc')] with T hT h
    refine (modelFixed_le (j := T^2-1) hT (Nat.sub_lt (by positivity) one_pos)).trans_lt ?_
    have ht : 1 ≤ T^2 := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [Nat.cast_sub ht, Nat.cast_one, sub_add_cancel, Nat.cast_pow, zero_mul, zero_div, add_zero,
      show (T:ℝ)/(T:ℝ)^2 = 1 / T by field_simp]
    exact h
  have hzero : Tendsto (fun T : ℕ => b / (T:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  by_cases ha : a = 0
  · subst a
    have hc' : 0 < c := by simpa [target] using hc
    filter_upwards [eventually_gt_atTop 0, hzero.eventually (gt_mem_nhds hc')] with T hT h
    refine (modelFixed_le (j := 0) hT (by positivity)).trans_lt ?_
    simpa using h
  obtain ⟨t,ht,hopt⟩ := target_optimal_width ha hb'
  filter_upwards [modelFixed_round a hb ht,
    hzero.eventually (gt_mem_nhds (sub_pos.mpr hc))] with T hr he
  exact hr.trans_lt (by rw [← hopt]; linarith)

theorem continuous_modelFixed (T : ℕ) :
    Continuous (fun x : ℝ × ℝ => modelFixed x.1 x.2 T) := by
  by_cases h : 0 < T
  · simp only [modelFixed, dite_eq_left h]
    exact Continuous.finset_inf'_apply (f := fun j : ℕ => fun x : ℝ × ℝ =>
      x.1^2 * ((T : ℝ)/(j+1 : ℝ))^2 / 12 + x.2 * (j+1 : ℝ) / T) _ (fun _ _ => by fun_prop)
  · simp only [modelFixed, dite_eq_right h]
    exact continuous_const

theorem modelFixed_integral {f g : ℝ → ℝ} (hD : Dens f g) :
    Tendsto (fun T : ℕ => ∫ x, modelFixed (g x) (f x) T ∂unitVol) atTop
      (𝓝 (classicalK * ∫ x, (f x * |g x|)^(2/3:ℝ) ∂unitVol)) := by
  rw [← integral_const_mul]
  have hg : AEMeasurable g unitVol := (hD.int 0 1).1.aestronglyMeasurable.aemeasurable
  have hg2 : Integrable (fun x => g x^2) unitVol := (hD.sq 0 1).1
  have hf : Integrable f unitVol := (hD.cont.intervalIntegrable _ _).1
  refine tendsto_integral_of_dominated_convergence (fun x => g x^2/12 + f x)
    (fun T => ?_) ((hg2.div_const 12).add hf) (fun T => ?_) ?_
  · exact ((continuous_modelFixed T).measurable.comp_aemeasurable
      (hg.prodMk hD.cont.measurable.aemeasurable)).aestronglyMeasurable
  · exact ae_of_all _ fun x => modelFixed_bound _ (hD.nonneg x) _
  · exact ae_of_all _ fun x => modelFixed_tendsto _ (hD.nonneg x)

end OracleCount.Information
