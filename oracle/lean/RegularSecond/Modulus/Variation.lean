module

public import RegularSecond.Modulus.Basic

/-! # Controlling the slope variation on an aligned grid

Jensen bounds the squared residual by a bin average of squared differences.
Changing variables to the common displacement gives the intrinsic translation
estimate, for every grid whose bins respect the domain boundaries. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Modulus

variable {Ω : Set ℝ} {v u : ℝ → ℝ} {α h a t C : ℝ}

/-- A bin stays on the same side of the boundary, ignoring the point zero. -/
def Aligned (Ω : Set ℝ) (h a : ℝ) : Prop :=
  ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → bin h a x = bin h a y → x ∈ Ω → y ∈ Ω

theorem bias_congr (hu : u =ᵐ[volume] v) (h a : ℝ) : bias u h a = bias v h a := by
  have hm (j) : mass u h a j = mass v h a j := integral_congr_ae (ae_restrict_of_ae hu)
  refine integral_congr_ae ?_
  filter_upwards [hu] with x hx
  simp only [avg,hx,hm]

private def delta (v : ℝ → ℝ) (h a x y : ℝ) : ℝ≥0∞ :=
  if bin h a x = bin h a y then ENNReal.ofReal ((v y - v x) ^ 2) else 0

private theorem delta_meas (hv : Measurable v) (h a : ℝ) :
    Measurable (Function.uncurry (delta v h a)) := by
  refine Measurable.ite (measurableSet_eq_fun ((measurable_bin h a).comp measurable_fst)
    ((measurable_bin h a).comp measurable_snd)) ?_ measurable_const
  exact (((hv.comp measurable_snd).sub (hv.comp measurable_fst)).pow_const 2).ennreal_ofReal

private theorem delta_symm (v : ℝ → ℝ) (h a x y : ℝ) : delta v h a x y = delta v h a y x := by
  simp only [delta, eq_comm (a := bin h a x)]
  rw [show (v y - v x) ^ 2 = (v x - v y) ^ 2 by ring]

private theorem delta_shift (hΩ : MeasurableSet Ω) (hh : 0 < h)
    (ha : Aligned Ω h a) (hv : MemLp v 2 volume)
    (hoff : ∀ᵐ x, x ∉ Ω → v x = 0)
    (hC : ∀ s ∈ Ioc (0:ℝ) h, ∫ x in overlap Ω s, (v (x+s) - v x)^2 ≤ C)
    (ht : 0 < t) : ∫⁻ x, delta v h a x (x+t) ≤
    (Icc (-h) h).indicator (fun _ => ENNReal.ofReal C) t := by
  by_cases hth : t ≤ h
  · rw [indicator_of_mem (show t ∈ Icc (-h) h from ⟨by linarith, hth⟩)]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hC t ⟨ht,hth⟩))
    have hi : IntegrableOn (fun x => (v (x+t) - v x)^2) (overlap Ω t) :=
      ((hv.comp_measurePreserving (measurePreserving_add_right volume t)).sub hv).integrable_sq.integrableOn
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _),
      ← lintegral_indicator (measurable_overlap hΩ t)]
    have he := (Measure.ae_ne volume (0:ℝ)).and hoff
    refine lintegral_mono_ae ?_
    filter_upwards [he, (measurePreserving_add_right volume t).quasiMeasurePreserving.ae he]
      with x hx hy
    rw [delta]
    split_ifs with hb
    · by_cases hmem : x ∈ Ω
      · rw [indicator_of_mem (show x ∈ overlap Ω t from ⟨hmem,ha hx.1 hy.1 hb hmem⟩)]
      have hmem' : x + t ∉ Ω := fun h' => hmem (ha hy.1 hx.1 hb.symm h')
      rw [hx.2 hmem, hy.2 hmem']
      simp
    · exact zero_le
  · have e (x : ℝ) : delta v h a x (x+t) = 0 := by
      rw [delta, ite_eq_right fun hb => hth ?_]
      have h₁ : x ∈ cell h a (bin h a (x+t)) := (bin_eq_iff hh).mp hb
      have h₂ : x+t ∈ cell h a (bin h a (x+t)) := (bin_eq_iff hh).mp rfl
      linarith [h₁.1,h₂.2]
    simp [e]

private theorem delta_both (hΩ : MeasurableSet Ω) (hh : 0 < h)
    (ha : Aligned Ω h a) (hv : MemLp v 2 volume)
    (hoff : ∀ᵐ x, x ∉ Ω → v x = 0)
    (hC : ∀ s ∈ Ioc (0:ℝ) h, ∫ x in overlap Ω s, (v (x+s) - v x)^2 ≤ C)
    (ht : t ≠ 0) : ∫⁻ x, delta v h a x (x+t) ≤
    (Icc (-h) h).indicator (fun _ => ENNReal.ofReal C) t := by
  rcases lt_or_gt_of_ne ht with h₁ | h₁
  · have h₂ := delta_shift hΩ hh ha hv hoff hC (neg_pos.mpr h₁)
    have e : ∫⁻ x, delta v h a x (x+t) = ∫⁻ x, delta v h a x (x + -t) := by
      rw [← lintegral_add_right_eq_self (fun x => delta v h a x (x+t)) (-t)]
      refine lintegral_congr fun x => ?_
      rw [delta_symm, neg_add_cancel_right]
    rw [e]
    refine h₂.trans (le_of_eq ?_)
    simp only [indicator, mem_Icc]
    congr 1
    rw [eq_iff_iff]; constructor <;> rintro ⟨u,w⟩ <;> constructor <;> linarith
  · exact delta_shift hΩ hh ha hv hoff hC h₁

private theorem variation (hΩ : MeasurableSet Ω) (hh : 0 < h)
    (ha : Aligned Ω h a) (hv : MemLp v 2 volume) (hmv : Measurable v)
    (hoff : ∀ᵐ x, x ∉ Ω → v x = 0) (hc : 0 ≤ C)
    (hC : ∀ s ∈ Ioc (0:ℝ) h, ∫ x in overlap Ω s, (v (x+s) - v x)^2 ≤ C) :
    bias v h a ≤ 2 * C := by
  have hd : Integrable (fun x => (v x - avg v h a x)^2) :=
    (hv.sub (memLp_avg hh hv)).integrable_sq
  have hm := delta_meas hmv h a
  have key : ∫⁻ x, ENNReal.ofReal ((v x - avg v h a x)^2) ≤
      ENNReal.ofReal (1 / h) * ∫⁻ x, ∫⁻ y, delta v h a x y := by
    rw [← lintegral_const_mul _ (f := fun x => ∫⁻ y, delta v h a x y) hm.lintegral_prod_right']
    refine lintegral_mono fun x => ?_
    have := LineFormula.finite_cell h a (bin h a x)
    have hL : MemLp (fun y => v x - v y) 2 (volume.restrict (cell h a (bin h a x))) :=
      (memLp_const (v x)).sub (hv.restrict _)
    have e : ∫⁻ y, delta v h a x y = ENNReal.ofReal
        (∫ y in cell h a (bin h a x), (v x - v y)^2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hL.integrable_sq (.of_forall fun _ => sq_nonneg _),
        ← lintegral_indicator (measurableSet_cell _ _ _)]
      congr 1; ext y
      simp only [delta, indicator, ← bin_eq_iff hh, eq_comm (a := bin h a x)]
      split_ifs <;> [(congr 1; ring); rfl]
    dsimp only
    rw [e, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ := sq_setIntegral_le (volume_cell_ne_top _) hL
    rw [volume_cell hh] at h₁
    have eq : v x - avg v h a x =
        (∫ y in cell h a (bin h a x), (v x - v y)) / h := by
      rw [integral_sub (integrableOn_const (volume_cell_ne_top _))
        ((hv.restrict _).integrable one_le_two), setIntegral_const_cell hh, avg, mass]
      field_simp
    rw [eq, div_pow, div_le_iff₀ (by positivity)]
    refine h₁.trans_eq (by field_simp)
  have e : ∫⁻ x, ∫⁻ y, delta v h a x y = ∫⁻ t, ∫⁻ x, delta v h a x (x+t) := by
    have e (x : ℝ) : ∫⁻ y, delta v h a x y = ∫⁻ t, delta v h a x (x+t) :=
      (lintegral_add_left_eq_self (fun y => delta v h a x y) x).symm
    simp only [e]
    refine lintegral_lintegral_swap ?_
    exact (hm.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).aemeasurable
  have hd' : ∫⁻ t, ∫⁻ x, delta v h a x (x+t) ≤ ENNReal.ofReal (C * (2 * h)) := by
    have h₀ : ∀ᵐ t : ℝ, t ≠ 0 := Measure.ae_ne _ _
    refine (lintegral_mono_ae (h₀.mono fun _ ht => delta_both hΩ hh ha hv hoff hC ht)).trans ?_
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  rw [e] at key
  replace key := key.trans (mul_le_mul_right hd' _)
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hd (.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  exact key.trans_eq (by field_simp)

theorem Shift.bias_bound (hs : Shift Ω v α) (hΩ : MeasurableSet Ω)
    (hv : MemLp v 2 volume) (hoff : ∀ x ∉ Ω, v x = 0) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h a, 0 < h → h ≤ 1 → Aligned Ω h a →
      bias v h a ≤ C * (h ^ α) ^ 2 := by
  obtain ⟨C,hC,hshift⟩ := hs
  let u := hv.aestronglyMeasurable.mk v
  have hu : Measurable u := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : v =ᵐ[volume] u := hv.aestronglyMeasurable.ae_eq_mk
  have hu' : MemLp u 2 volume := (memLp_congr_ae he).mp hv
  have hz : ∀ᵐ x, x ∉ Ω → u x = 0 := he.mono fun x hx h => hx.symm.trans (hoff x h)
  refine ⟨2*C,by positivity,fun h a hh h₁ ha => ?_⟩
  rw [bias_congr he, mul_assoc]
  refine variation hΩ hh ha hu' hu hz (by positivity) ?_
  intro t ht
  refine le_trans ?_ ((hshift t ⟨ht.1,ht.2.trans h₁⟩).trans ?_)
  · refine le_of_eq (integral_congr_ae (ae_restrict_of_ae ?_))
    filter_upwards [he,(measurePreserving_add_right volume t).quasiMeasurePreserving.ae he]
      with x hx hy
    rw [hx,hy]
  · have ht₀ := ht.1
    have ht₁ := ht.2
    gcongr

end OracleCount.RegularSecond.Modulus
