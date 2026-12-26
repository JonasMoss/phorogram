module

public import RegularSecond.LineFormula.Bias
public import RegularSecond.GoalsLine

/-! # Densities on ℝ and [0,∞), and the grids that fit them

On both domains f is bounded, not flat, and a primitive of f' on every bin of an allowed grid, up to
the value at one point. This gives the bias for every grid. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
open LineFormula

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {h a : ℝ}

/-- An allowed grid on Ω: the origin is free on ℝ and 0 otherwise. -/
def Fits (Ω : Set ℝ) (h a : ℝ) : Prop := 0 < h ∧ (Ω = univ ∨ a = 0)

theorem fits_of_mem {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω) {G : ℝ × ℝ} (hG : G ∈ 𝒢) :
    Fits Ω G.1 G.2 := by
  rcases h𝒢 with ⟨rfl, h⟩ | rfl | rfl
  · exact ⟨hG, .inl h⟩
  · exact ⟨hG.1, .inr hG.2⟩
  · obtain ⟨m, hm, rfl⟩ := hG
    exact ⟨by positivity, .inr rfl⟩

/-- Every family contains the integer menu. -/
theorem nat_mem {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω) {m : ℕ} (hm : 0 < m) :
    ((1 / (m:ℝ), 0) : ℝ × ℝ) ∈ 𝒢 := by
  have : 0 < 1 / (m:ℝ) := by positivity
  rcases h𝒢 with ⟨rfl, _⟩ | rfl | rfl
  · exact this
  · exact ⟨this, rfl⟩
  · exact ⟨m, hm, rfl⟩

theorem Fits.merge (H : Fits Ω h a) {r : ℝ} (hr : 0 < r) : Fits Ω (r * h) a :=
  ⟨mul_pos hr H.1, H.2⟩

namespace LineH1

theorem slope_int (hf : LineH1 Ω f f') (x y : ℝ) : IntervalIntegrable f' volume x y :=
  ((hf.slope.locallyIntegrable one_le_two).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

theorem meas_dom (hΩ : Ω ∈ lineDomains) : MeasurableSet Ω := by
  rcases hΩ with rfl | rfl
  · exact .univ
  · exact measurableSet_Ici

theorem add_mem (hΩ : Ω ∈ lineDomains) {x y : ℝ} (hx : x ∈ Ω) (hxy : x ≤ y) : y ∈ Ω := by
  rcases hΩ with rfl | rfl
  · trivial
  · exact (mem_Ici.mp hx).trans hxy

variable (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

theorem measurable : Measurable f := by
  classical
  have hc : ContinuousOn f Ω := by
    intro x hx
    have h1 : ContinuousOn (fun y => f x + ∫ t in x..y, f' t) Ω :=
      (continuous_const.add
        (intervalIntegral.continuous_primitive (fun u v => hf.slope_int u v) x)).continuousOn
    exact (h1.congr fun y hy => by rw [← hf.ftc x hx y hy]; ring) x hx
  have := hc.measurable_piecewise (g := fun _ => (0:ℝ)) continuousOn_const (meas_dom hΩ)
  convert this using 1
  ext x
  by_cases hx : x ∈ Ω
  · rw [piecewise_eq_of_mem _ _ _ hx]
  · rw [piecewise_eq_of_notMem _ _ _ hx, (hf.outside x hx).1]

theorem slope_le {x y : ℝ} (hx : x ∈ Ω) (hxy : x ≤ y) :
    (f y - f x) ^ 2 ≤ (y - x) * ∫ t, f' t ^ 2 := by
  rw [hf.ftc x hx y (add_mem hΩ hx hxy), intervalIntegral.integral_of_le hxy]
  have := sq_setIntegral_le (S := Ioc x y) (μ := volume) measure_Ioc_lt_top.ne (hf.slope.restrict _)
  rw [Real.volume_real_Ioc_of_le hxy] at this
  refine this.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact setIntegral_le_integral hf.slope.integrable_sq (.of_forall fun _ => sq_nonneg _)

theorem le_bound (x : ℝ) : f x ≤ 1 + √(∫ t, f' t ^ 2) := by
  by_cases hx : x ∈ Ω
  swap
  · rw [(hf.outside x hx).1]; positivity
  have h1 : ∀ y ∈ Ioc x (x + 1), f x - √(∫ t, f' t ^ 2) ≤ f y := by
    intro y hy
    have h2 := slope_le hΩ hf hx hy.1.le
    have h0 : 0 ≤ ∫ t, f' t ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h3 : |f y - f x| ≤ √(∫ t, f' t ^ 2) := by
      refine Real.abs_le_sqrt (h2.trans ?_)
      exact mul_le_of_le_one_left h0 (by linarith [hy.2])
    linarith [(abs_le.mp h3).1]
  have h2 : ∫ _ in Ioc x (x + 1), (f x - √(∫ t, f' t ^ 2)) ≤ ∫ y in Ioc x (x + 1), f y :=
    setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) hf.integrable.integrableOn
      measurableSet_Ioc h1
  have h3 : ∫ y in Ioc x (x + 1), f y ≤ 1 := by
    rw [← hf.mass]; exact setIntegral_le_integral hf.integrable (.of_forall hf.nonneg)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul] at h2
  linarith

theorem weak : WeakDensity f :=
  ⟨hf.nonneg, hf.integrable, hf.mass, hf.sq, measurable hΩ hf,
    fun _ _ => ⟨1 + √(∫ t, f' t ^ 2), by rintro _ ⟨x, _, rfl⟩; exact le_bound hΩ hf x⟩⟩

theorem slope_pos : 0 < ∫ x, f' x ^ 2 := by
  have h0 : 0 ≤ ∫ t, f' t ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine h0.lt_of_ne fun h => ?_
  have hc (x : ℝ) (hx : 0 ≤ x) : f x = f 0 := by
    have hz : (0:ℝ) ∈ Ω := by rcases hΩ with rfl | rfl <;> simp
    have := slope_le hΩ hf hz hx
    rw [← h, mul_zero] at this
    nlinarith [sq_nonneg (f x - f 0)]
  have h1 : IntegrableOn (fun _ : ℝ => f 0) (Ici 0) :=
    hf.integrable.integrableOn.congr_fun (fun x hx => hc x hx) measurableSet_Ici
  rw [integrableOn_const_iff] at h1
  have h2 : f 0 = 0 := by
    rcases h1 with h | h
    · simpa using h
    · simp at h
  have h3 : ∀ x, f x = 0 := by
    rcases hΩ with rfl | rfl
    · intro x
      rcases le_total 0 x with hx | hx
      · rw [hc x hx, h2]
      · have := slope_le (Ω := univ) (by simp [lineDomains]) hf (mem_univ x) hx
        rw [← h, mul_zero, h2] at this
        nlinarith [sq_nonneg (0 - f x)]
    · intro x
      rcases le_or_gt 0 x with hx | hx
      · rw [hc x hx, h2]
      · exact (hf.outside x (by simpa using hx)).1
  have := hf.mass
  simp [h3] at this

omit hΩ in
theorem sq_pos : 0 < ∫ x, f x ^ 2 := by
  have h0 : 0 ≤ ∫ t, f t ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine h0.lt_of_ne fun h => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf.sq.integrable_sq).mp h.symm
  have h2 : ∫ x, f x = 0 := by
    rw [integral_eq_zero_iff_of_nonneg hf.nonneg hf.integrable]
    filter_upwards [h1] with x hx
    simpa using hx
  linarith [hf.mass]

/-- The value at 0 does not matter for the bias. -/
theorem exists_cellFtc : ∃ g : ℝ → ℝ, g =ᵐ[volume] f ∧ ∀ h a, Fits Ω h a → CellFtc g f' h a := by
  rcases hΩ with rfl | rfl
  · exact ⟨f, .rfl, fun h a _ j x _ y _ => hf.ftc x trivial y trivial⟩
  · refine ⟨(Ioi 0).indicator f, ?_, ?_⟩
    · filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
      rcases lt_or_gt_of_ne hx with h | h
      · rw [indicator_of_notMem (by simpa using h.le), (hf.outside x (by simpa using h)).1]
      · exact indicator_of_mem h f
    · rintro h a ⟨hh, h1 | rfl⟩ j x hx y hy
      · have : (-1:ℝ) ∈ Ici (0:ℝ) := h1 ▸ mem_univ _
        norm_num at this
      simp only [cell, zero_add, mem_Ioc] at hx hy
      rcases le_or_gt 0 j with hj | hj
      · have h2 : 0 ≤ (j:ℝ) * h := mul_nonneg (by exact_mod_cast hj) hh.le
        have hx0 : 0 < x := h2.trans_lt hx.1
        have hy0 : 0 < y := h2.trans_lt hy.1
        rw [indicator_of_mem (show x ∈ Ioi 0 from hx0), indicator_of_mem (show y ∈ Ioi 0 from hy0)]
        exact hf.ftc x hx0.le y hy0.le
      · have h2 : ((j:ℝ) + 1) * h ≤ 0 := by
          have : (j:ℝ) + 1 ≤ 0 := by exact_mod_cast hj
          exact mul_nonpos_of_nonpos_of_nonneg this hh.le
        have hx0 : x ≤ 0 := hx.2.trans h2
        have hy0 : y ≤ 0 := hy.2.trans h2
        rw [indicator_of_notMem (by simpa using hy0), indicator_of_notMem (by simpa using hx0),
          sub_zero, eq_comm]
        refine intervalIntegral.integral_zero_ae ?_
        filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht h3
        have h4 : t ≤ 0 := by
          rcases mem_uIoc.mp h3 with h | h
          · exact h.2.trans hy0
          · exact h.2.trans hx0
        exact (hf.outside t (by simpa using lt_of_le_of_ne h4 ht)).2

theorem bias_expand (H : Fits Ω h a) {η : ℝ} (hη : 0 < η) :
    |bias f h a - h ^ 2 / 12 * ∫ x, f' x ^ 2| ≤
      η * h ^ 2 * (∫ x, f' x ^ 2) + (2 + 1 / η) * (h ^ 2 * bias f' h a) := by
  obtain ⟨g, hg, hc⟩ := exists_cellFtc hΩ hf
  have h1 := LineFormula.bias_expand H.1 ((memLp_congr_ae hg).mpr hf.sq) hf.slope (hc h a H) hη
  have h2 : bias g h a = bias f h a := by
    have hm (j) : RegularSecond.mass g h a j = RegularSecond.mass f h a j :=
      integral_congr_ae (ae_restrict_of_ae hg)
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    simp only [avg, hx, hm]
  rwa [h2] at h1

/-- **(1a)** The bias is Ah²/12+o(h²), uniformly in the origin. -/
theorem bias_limit {ε : ℝ} (hε : 0 < ε) : ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h a, Fits Ω h a → h ≤ h₀ →
    |bias f h a - (∫ x, f' x ^ 2) / 12 * h ^ 2| ≤ ε * h ^ 2 := by
  have hA := slope_pos hΩ hf
  set A := ∫ x, f' x ^ 2
  set η := ε / (2 * A)
  have hη : 0 < η := by positivity
  obtain ⟨h₀, h0, h1, hb⟩ := bias_small hf.slope (show 0 < ε / (2 * (2 + 1 / η)) by positivity)
  refine ⟨h₀, h0, h1, fun h a H hh => ?_⟩
  have h2 := bias_expand hΩ hf H hη
  have h3 := hb h a H.1 hh
  have h4 : (2 + 1 / η) * (h ^ 2 * bias f' h a) ≤ ε / 2 * h ^ 2 := by
    calc _ ≤ (2 + 1 / η) * (h ^ 2 * (ε / (2 * (2 + 1 / η)))) := by gcongr
      _ = _ := by field_simp
  have h5 : η * h ^ 2 * A = ε / 2 * h ^ 2 := by simp only [η]; field_simp
  rw [show A / 12 * h ^ 2 = h ^ 2 / 12 * A by ring]
  linarith

/-- The bias is at least of order min(h,1)². -/
theorem bias_lower : ∃ c, 0 < c ∧ ∀ h a, Fits Ω h a → c * min h 1 ^ 2 ≤ bias f h a := by
  have hA := slope_pos hΩ hf
  set A := ∫ x, f' x ^ 2
  obtain ⟨h₀, h0, h1, hb⟩ := bias_limit hΩ hf (show 0 < A / 24 by positivity)
  have small (h a) (H : Fits Ω h a) (hh : h ≤ h₀) : A / 24 * h ^ 2 ≤ bias f h a := by
    have := (abs_le.mp (hb h a H hh)).1
    linarith
  refine ⟨A / 24 * (h₀ / 2) ^ 2, by positivity, fun h a H => ?_⟩
  have hh := H.1
  have hm0 : 0 ≤ min h 1 := by positivity
  rcases le_or_gt h h₀ with h2 | h2
  · refine le_trans ?_ (small h a H h2)
    rw [mul_assoc]
    have : h₀ / 2 * min h 1 ≤ h := by
      calc _ ≤ 1 * h := by gcongr; linarith; exact min_le_left _ _
        _ = h := one_mul h
    rw [← mul_pow]; gcongr
  · set r := ⌈h / h₀⌉₊
    have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have r1 : h / r ≤ h₀ := by
      rw [div_le_iff₀ hr', mul_comm, ← div_le_iff₀ h0]; exact Nat.le_ceil _
    have r2 : h₀ / 2 ≤ h / r := by
      rw [le_div_iff₀ hr']
      have h3 := (Nat.ceil_lt_add_one (show 0 ≤ h / h₀ by positivity)).le
      have h4 : 1 ≤ h / h₀ := (one_le_div h0).mpr h2.le
      calc _ ≤ h₀ / 2 * (2 * (h / h₀)) := by gcongr; linarith
        _ = h := by field_simp
    have H' : Fits Ω (h / r) a := ⟨by positivity, H.2⟩
    have h5 := bias_merge (a := a) H'.1 hf.sq hf.integrable hr
    rw [mul_div_cancel₀ _ hr'.ne'] at h5
    refine le_trans ?_ ((small _ a H' r1).trans h5)
    calc _ ≤ A / 24 * (h₀ / 2) ^ 2 * 1 ^ 2 := by gcongr; exact min_le_right _ _
      _ ≤ _ := by rw [one_pow, mul_one]; gcongr

theorem bias_upper : ∃ C, 0 < C ∧ ∀ h a, Fits Ω h a → bias f h a ≤ C * h ^ 2 := by
  have hA := slope_pos hΩ hf
  refine ⟨5 * ∫ x, f' x ^ 2, by positivity, fun h a H => ?_⟩
  have h1 := (abs_le.mp (bias_expand hΩ hf H one_pos)).2
  have h2 := bias_le_sq' (a := a) H.1 hf.slope
  have h3 : h ^ 2 * bias f' h a ≤ h ^ 2 * ∫ x, f' x ^ 2 := by gcongr
  nlinarith [mul_nonneg (sq_nonneg h) hA.le]

end LineH1
end OracleCount.RegularSecond
