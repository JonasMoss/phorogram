module

public import RegularSecond.Continuous.BiasCell
public import RegularSecond.Continuous.FarCost
public import RegularSecond.Select.Menu
public import RegularSecond.LineFormula.HalfBias

/-! # Far slope controlled by tail mass -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous.Bias
open LineFormula

variable {f v g : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {h a η b R : ℝ} {j : ℤ}

def beyond (R : ℝ) := {x : ℝ | R < |x|}

theorem measurable_beyond (R : ℝ) : MeasurableSet (beyond R) :=
  measurableSet_lt measurable_const measurable_id.abs

theorem far_energy (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (hh : 0 < h) (hh1 : h ≤ 1) (hR : 1 ≤ R)
    (hp : (∫ x in beyond R, f x) ≤ h^2) :
    (∫ x in beyond (2*R), v x^2) ≤ 2304 * h + 1248 * bias v h 0 := by
  classical
  let S := beyond (2*R)
  let T := beyond R
  have hs := measurable_beyond (2*R)
  have ht := measurable_beyond R
  have h1 := hasSum_cells (a := 0) hh (hf.slope.integrable_sq.indicator hs)
  have h2 := hasSum_cells (a := 0) hh (hf.integrable.indicator ht)
  have h3 := hasSum_cells (a := 0) hh
    (hf.slope.sub (memLp_avg (a := 0) hh hf.slope)).integrable_sq
  rw [integral_indicator hs] at h1
  rw [integral_indicator ht] at h2
  have hu : (2304/h) * (∫ x in T, f x) ≤ 2304*h := by
    refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2304/h)).trans_eq ?_
    field_simp
  refine (hasSum_le ?_ h1 ((h2.mul_left (2304/h)).add (h3.mul_left 1248))).trans
    (add_le_add hu le_rfl)
  intro j
  let C := cell h 0 j
  change (∫ x in C, S.indicator (fun x => v x^2) x) ≤
    2304/h * (∫ x in C, T.indicator f x) + 1248 * err v h 0 j
  have hc := measurableSet_cell h 0 j
  rw [integral_indicator hs,integral_indicator ht,Measure.restrict_restrict hs,
    Measure.restrict_restrict ht]
  rcases (S ∩ C).eq_empty_or_nonempty with he|⟨x,hx,hc'⟩
  · rw [he,setIntegral_empty]
    have hu : 0 ≤ err v h 0 j := err_nonneg
    have hf' : 0 ≤ ∫ x in T ∩ C, f x := integral_nonneg hf.nonneg
    positivity
  have hsub : C ⊆ T := by
    intro y hy
    have hxy : |x-y| ≤ h := by
      rw [abs_le]; constructor <;> linarith [hc'.1,hc'.2,hy.1,hy.2]
    have : 2*R < |x| := hx
    show R < |y|
    linarith [abs_sub_abs_le_abs_sub x y]
  rw [inter_eq_self_of_subset_right hsub]
  have hv : (∫ x in S ∩ C, v x^2) ≤ en v h 0 j :=
    setIntegral_mono_set hf.slope.integrable_sq.integrableOn
      (.of_forall fun _ => sq_nonneg _) inter_subset_right.eventuallySubset
  have hm : mass f h 0 j ≤ h^2 :=
    (setIntegral_mono_set hf.integrable.integrableOn
      (.of_forall hf.nonneg) hsub.eventuallySubset).trans hp
  refine hv.trans ((interpolation hΩ hf (h := h) (a := 0) ⟨hh,.inr rfl⟩ j).trans
    (add_le_add ?_ le_rfl))
  change 2304/h^3 * mass f h 0 j ^2 ≤ 2304/h * mass f h 0 j
  rw [sq]
  calc _ ≤ 2304/h^3 * (h^2 * mass f h 0 j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (mass_nonneg hf.nonneg _))
          (by positivity)
    _ = _ := by field_simp


open Far
variable {α θ δ : ℝ}

/-- The moment hypothesis at the polynomial radius. -/
theorem mass_tail (hf : LineH1 Ω f v) (hθ : θ = 3/4 ∨ θ = 2) (hm : LogMoment f θ)
    (hα : 0 < α) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∫ x in beyond ((n:ℝ)^α), f x ≤ (δ / factor θ (log n)^2)^2 := by
  let K := 1 + (1/α)^2
  have hK : 0 < K := by unfold K; positivity
  have h1 := tendsto_setIntegral_of_antitone (μ := volume)
    (f := fun x => posLog |x| ^ θ * f x) (s := beyond) measurable_beyond
    (fun _ _ h _ hx => lt_of_le_of_lt h hx) ⟨0,hm.integrableOn⟩
  have he : ⋂ R : ℝ, beyond R = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    exact fun x hx => lt_irrefl |x| (mem_iInter.mp hx |x|)
  rw [he,setIntegral_empty] at h1
  filter_upwards [(tendsto_natCast_rpow hα).eventually (h1.eventually_le_const
    (show 0 < δ^2/K by positivity)),eventually_log_ge (max 1 (1/α)),eventually_ge_atTop 1]
    with n hp hL hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL1 := (le_max_left _ _).trans hL
  have hr := factor_pos θ hL1
  rw [div_pow,le_div_iff₀ (by positivity),← integral_mul_const]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hp hK.le) (le_of_eq
    (mul_div_cancel₀ _ hK.ne')))
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hf.integrable.integrableOn.mul_const _)
    (hm.integrableOn.const_mul _) (measurable_beyond _) fun x hx => ?_
  have hx' : (n:ℝ)^α < |x| := hx
  have hlog := log_le_log (by positivity) hx'.le
  rw [log_rpow hn'] at hlog
  have h2 : 1/α ≤ log n := (le_max_right _ _).trans hL
  have h3 : 1 ≤ log |x| := by rw [div_le_iff₀ hα] at h2; nlinarith
  have h4 : 1 ≤ |x| := (one_le_rpow (by exact_mod_cast hn) hα.le).trans hx'.le
  rw [posLog_eq_log (by rw [abs_abs]; exact h4),← mul_assoc,mul_comm (f x)]
  refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg x)
  rcases hθ with rfl|rfl
  · have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
    rw [factor,ite_eq_right (by norm_num : (3:ℝ)/4 ≠ 2),one_pow,one_pow]
    exact one_le_mul_of_one_le_of_one_le hk (one_le_rpow h3 (by norm_num))
  · simp only [factor,ite_true,sq_sqrt (by linarith : 0 ≤ log (n:ℝ)),rpow_two]
    have h5 : log n ≤ (1/α)*log |x| := by rw [one_div,inv_mul_eq_div,le_div_iff₀ hα]; linarith
    calc _ ≤ ((1/α)*log |x|)^2 := by gcongr
      _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_left zero_le_one


theorem slope_tail (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hs : HalfSmooth Ω v)
    (hθ : θ = 3/4 ∨ θ = 2) (hm : LogMoment f θ) (hα : 0 < α) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∫ x in beyond (2*(n:ℝ)^α), v x^2 ≤ η/factor θ (log n)^2 := by
  obtain ⟨C,hC,hb⟩ := hf.bias_half hΩ hs
  let K := 2304 + 1248*C
  have hK : 0 < K := by unfold K; positivity
  let δ := min 1 (η/K)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [mass_tail hf hθ hm hα hδ,eventually_log_ge 1,eventually_ge_atTop 1]
    with n hp hL hn
  have hr : 1 ≤ factor θ (log n) := by
    unfold factor; split; exact one_le_sqrt.mpr hL; exact le_rfl
  let b := δ/factor θ (log n)^2
  have hb0 : 0 < b := by unfold b; positivity
  have hb1 : b ≤ 1 := (div_le_one (by positivity)).mpr ((min_le_left _ _).trans (one_le_pow₀ hr))
  have he := far_energy hΩ hf hb0 hb1 (one_le_rpow (by exact_mod_cast hn) hα.le) hp
  have h1 := hb b 0 ⟨hb0,.inr rfl⟩ hb1
  calc _ ≤ 2304*b + 1248*(C*b) := he.trans (by gcongr)
    _ = K * δ / factor θ (log n)^2 := by unfold b K; ring
    _ ≤ _ := by gcongr; rw [mul_comm,← le_div_iff₀ hK]; exact min_le_right _ _

end OracleCount.RegularSecond.Continuous.Bias
