module

public import RegularSecond.Noise.Torus

/-! # Two multiples of one phase: bounded functions with an integrable weight -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

local notation "𝕋" => UnitAddCircle

variable {ι : Type*} {l : Filter ι} {p q : ι → ℤ}

theorem integral_close {F G k : 𝕋 → ℂ} {C ε : ℝ} (hF : Integrable F) (hG : Integrable G)
    (hk : Integrable k) (h : ∀ x, ‖F x - G x‖ ≤ C * ‖k x‖) (hC : 0 ≤ C)
    (hε : ∫ x, ‖k x‖ ≤ ε / (C + 1)) (h0 : 0 < ε) : ‖(∫ x, F x) - ∫ x, G x‖ ≤ ε := by
  rw [← integral_sub hF hG]
  refine (norm_integral_le_of_norm_le (hk.norm.const_mul C) (.of_forall h)).trans ?_
  rw [integral_const_mul]
  calc C * ∫ x, ‖k x‖ ≤ (C + 1) * (ε / (C + 1)) :=
        mul_le_mul (by linarith) hε (integral_nonneg fun _ => norm_nonneg _) (by linarith)
    _ = ε := by field_simp

/-- The limit, for bounded factors and an integrable weight. -/
theorem tri_tendsto (hf : Free l p q) {u g g' : 𝕋 → ℂ} (hu : Integrable u)
    (hg : AEStronglyMeasurable g) (hg' : AEStronglyMeasurable g') {B : ℝ}
    (hB : ∀ x, ‖g x‖ ≤ B) (hB' : ∀ x, ‖g' x‖ ≤ B) :
    Tendsto (fun i => tri u g g' (p i) (q i)) l
      (𝓝 ((∫ x, u x) * (∫ x, g x) * ∫ x, g' x)) := by
  have h0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hgi : Integrable g := .of_bound hg B (.of_forall hB)
  have hgi' : Integrable g' := .of_bound hg' B (.of_forall hB')
  have hN (v : C(𝕋, ℂ)) (x : 𝕋) : ‖v x‖ ≤ ‖v‖ := v.norm_coe_le_norm x
  have hI {v h h' : 𝕋 → ℂ} (hv : Integrable v) (hh : AEStronglyMeasurable h)
      (hh' : AEStronglyMeasurable h') {b b' : ℝ} (hb : ∀ x, ‖h x‖ ≤ b) (hb' : ∀ x, ‖h' x‖ ≤ b')
      {m m' : ℤ} (hm : m ≠ 0) (hm' : m' ≠ 0) :
      Integrable fun x => v x * h (m • x) * h' (m' • x) := by
    have e1 : AEStronglyMeasurable fun x : 𝕋 => h (m • x) := hh.comp_measurePreserving (mp_smul hm)
    have e2 : AEStronglyMeasurable fun x : 𝕋 => h' (m' • x) :=
      hh'.comp_measurePreserving (mp_smul hm')
    exact (hv.mul_bdd (c := b) e1 (.of_forall fun x => hb _)).mul_bdd
      (c := b') e2 (.of_forall fun x => hb' _)
  have approx {v : 𝕋 → ℂ} (hv : Integrable v) {ε : ℝ} (hε : 0 < ε) :
      ∃ w : C(𝕋, ℂ), ∫ x, ‖v x - w x‖ ≤ ε := by
    obtain ⟨w, _, h1, h2, _⟩ := hv.exists_hasCompactSupport_integral_sub_le hε
    exact ⟨⟨w, h2⟩, h1⟩
  have near {v : 𝕋 → ℂ} (hv : Integrable v) (w : C(𝕋, ℂ)) : Integrable fun x => v x - w x :=
    hv.sub (cont_integrable w)
  have lim1 {v : 𝕋 → ℂ} (hv : Integrable v) (w : C(𝕋, ℂ)) {δ : ℝ} (h : ∫ x, ‖v x - w x‖ ≤ δ) :
      ‖(∫ x, w x) - ∫ x, v x‖ ≤ δ := by
    rw [← norm_neg, neg_sub, ← integral_sub hv (cont_integrable w)]
    exact (norm_integral_le_integral_norm _).trans h
  have hmp {v : 𝕋 → ℂ} (hv : Integrable v) {m : ℤ} (hm : m ≠ 0) :
      Integrable (fun x => v (m • x)) ∧ ∫ x, ‖v (m • x)‖ = ∫ x, ‖v x‖ := by
    refine ⟨((mp_smul hm).integrable_comp hv.1).mpr hv, ?_⟩
    have h := mp_smul hm
    exact (integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hv.1.norm)).symm.trans
      (by rw [h.map_eq])
  have key {C : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) : C * (ε / (C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  -- g general
  have sA (u g' : C(𝕋, ℂ)) : Tendsto (fun i => tri u g g' (p i) (q i)) l
      (𝓝 ((∫ x, u x) * (∫ x, g x) * ∫ x, g' x)) := by
    refine tendsto_of_approx fun ε hε => ?_
    set C := ‖u‖ * ‖g'‖
    have hC : 0 ≤ C := by positivity
    obtain ⟨w, hw⟩ := approx hgi (ε := ε / (C + 1)) (by positivity)
    refine ⟨_, _, tri_cont hf u w g', ?_, ?_⟩
    · filter_upwards [hf.1, hf.2.1] with i h1 h2
      have hk := hmp (near hgi w) h1
      refine integral_close (C := C) (hI (cont_integrable u) hg g'.continuous.aestronglyMeasurable hB (hN g') h1 h2)
        (hI (cont_integrable u) w.continuous.aestronglyMeasurable g'.continuous.aestronglyMeasurable (hN w) (hN g') h1 h2)
        hk.1 (fun x => ?_) hC (hk.2.trans_le hw) hε
      rw [show u x * g (p i • x) * g' (q i • x) - u x * w (p i • x) * g' (q i • x) =
        u x * g' (q i • x) * (g (p i • x) - w (p i • x)) by ring, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hN _ _) (hN _ _) (norm_nonneg _)
        (norm_nonneg _)) (norm_nonneg _)
    · rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
      calc _ ≤ ‖u‖ * (ε / (C + 1)) * ‖g'‖ := by
            gcongr
            · exact norm_integral_cont _
            · exact lim1 hgi w hw
            · exact norm_integral_cont _
        _ = C * (ε / (C + 1)) := by ring
        _ ≤ ε := key hC hε
  have nb {v : 𝕋 → ℂ} (hv : ∀ x, ‖v x‖ ≤ B) : ‖∫ x, v x‖ ≤ B := by
    refine (norm_integral_le_of_norm_le_const (.of_forall hv)).trans_eq ?_
    rw [measureReal_def, UnitAddCircle.measure_univ, ENNReal.toReal_one, mul_one]
  have sB (u : C(𝕋, ℂ)) : Tendsto (fun i => tri u g g' (p i) (q i)) l
      (𝓝 ((∫ x, u x) * (∫ x, g x) * ∫ x, g' x)) := by
    refine tendsto_of_approx fun ε hε => ?_
    set C := ‖u‖ * B
    have hC : 0 ≤ C := by positivity
    obtain ⟨w, hw⟩ := approx hgi' (ε := ε / (C + 1)) (by positivity)
    refine ⟨_, _, sA u w, ?_, ?_⟩
    · filter_upwards [hf.1, hf.2.1] with i h1 h2
      have hk := hmp (near hgi' w) h2
      refine integral_close (C := C) (hI (cont_integrable u) hg hg' hB hB' h1 h2)
        (hI (cont_integrable u) hg w.continuous.aestronglyMeasurable hB (hN w) h1 h2)
        hk.1 (fun x => ?_) hC (hk.2.trans_le hw) hε
      rw [← mul_sub, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hN _ _) (hB _) (norm_nonneg _)
        (norm_nonneg _)) (norm_nonneg _)
    · rw [← mul_sub, norm_mul, norm_mul]
      calc _ ≤ ‖u‖ * B * (ε / (C + 1)) := by
            gcongr
            · exact norm_integral_cont _
            · exact nb hB
            · exact lim1 hgi' w hw
        _ ≤ ε := key hC hε
  refine tendsto_of_approx fun ε hε => ?_
  set C := B * B
  have hC : 0 ≤ C := by positivity
  obtain ⟨w, hw⟩ := approx hu (ε := ε / (C + 1)) (by positivity)
  refine ⟨_, _, sB w, ?_, ?_⟩
  · filter_upwards [hf.1, hf.2.1] with i h1 h2
    refine integral_close (C := C) (hI hu hg hg' hB hB' h1 h2)
      (hI (cont_integrable w) hg hg' hB hB' h1 h2) (near hu w) (fun x => ?_) hC hw hε
    rw [show u x * g (p i • x) * g' (q i • x) - w x * g (p i • x) * g' (q i • x) =
      g (p i • x) * g' (q i • x) * (u x - w x) by ring, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hB _) (hB' _) (norm_nonneg _) h0)
      (norm_nonneg _)
  · rw [← sub_mul, ← sub_mul, norm_mul, norm_mul]
    calc _ ≤ (ε / (C + 1)) * B * B := by
          gcongr
          · exact lim1 hu w hw
          · exact nb hB
          · exact nb hB'
      _ = C * (ε / (C + 1)) := by ring
      _ ≤ ε := key hC hε

/-- A function of the fractional part as a function on the circle. -/
def onCircle (g : ℝ → ℝ) (y : 𝕋) : ℂ := (g (AddCircle.equivIco 1 0 y : ℝ) : ℂ)

theorem onCircle_coe (g : ℝ → ℝ) (x : ℝ) : onCircle g (x : 𝕋) = (g (Int.fract x) : ℂ) := by
  rw [onCircle, AddCircle.coe_equivIco_mk_apply, div_one, mul_one]

theorem onCircle_measurable {g : ℝ → ℝ} (hg : Measurable g) : Measurable (onCircle g) :=
  Complex.measurable_ofReal.comp (hg.comp
    (measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable))

theorem integral_onCircle (g : ℝ → ℝ) : ∫ y, onCircle g y = ((∫ x in (0:ℝ)..1, g x : ℝ) : ℂ) := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [h1] with x hx hx'
  rw [uIoc_of_le zero_le_one] at hx'
  rw [onCircle_coe, Int.fract_eq_self.mpr ⟨hx'.1.le, hx'.2.lt_of_ne hx⟩]

/-- **Equidistribution.** $\int_0^1u(x)g(\{px\})g'(\{qx\})dx\to\int u\int g\int g'$. -/
theorem equidist (hf : Free l p q) {u g g' : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1)
    (hg : Measurable g) (hg' : Measurable g') {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (hB' : ∀ x, |g' x| ≤ B) :
    Tendsto (fun i => ∫ x in (0:ℝ)..1, u x * g (Int.fract (p i * x)) * g' (Int.fract (q i * x))) l
      (𝓝 ((∫ x in (0:ℝ)..1, u x) * (∫ x in (0:ℝ)..1, g x) * ∫ x in (0:ℝ)..1, g' x)) := by
  set w := hu.1.aestronglyMeasurable.mk u
  have hw : Measurable w := hu.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → u x = w x :=
    (ae_restrict_iff' measurableSet_Ioc).mp hu.1.aestronglyMeasurable.ae_eq_mk
  have h1 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
  have hrep : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → onCircle w (x : 𝕋) = (u x : ℂ) := by
    filter_upwards [h1, hae] with x hx h2 hx'
    rw [onCircle_coe, Int.fract_eq_self.mpr ⟨hx'.1.le, hx'.2.lt_of_ne hx⟩, h2 hx']
  have hwi : Integrable (onCircle w) := by
    have h := UnitAddCircle.measurePreserving_mk 0
    rw [← h.integrable_comp (onCircle_measurable hw).aestronglyMeasurable, zero_add]
    refine Integrable.congr (f := fun x => (u x : ℂ)) hu.1.ofReal ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (hrep.mono fun x hx h => (hx h).symm)
  have hwu : ∫ x in (0:ℝ)..1, w x = ∫ x in (0:ℝ)..1, u x := by
    refine intervalIntegral.integral_congr_ae (hae.mono fun x hx h => ?_)
    rw [uIoc_of_le zero_le_one] at h
    exact (hx h).symm
  have hn {g : ℝ → ℝ} (hB : ∀ x, |g x| ≤ B) (x : 𝕋) : ‖onCircle g x‖ ≤ B := by
    rw [onCircle, Complex.norm_real]; exact hB _
  have h := tri_tendsto hf hwi (onCircle_measurable hg).aestronglyMeasurable
    (onCircle_measurable hg').aestronglyMeasurable (hn hB) (hn hB')
  rw [integral_onCircle, integral_onCircle, integral_onCircle, hwu] at h
  have h2 := (Complex.continuous_re.tendsto _).comp h
  convert! h2 using 1
  · ext i
    rw [Function.comp, tri, ← UnitAddCircle.intervalIntegral_preimage 0, zero_add,
      ← Complex.ofReal_re (∫ x in (0:ℝ)..1, _), ← intervalIntegral.integral_ofReal]
    congr 1
    refine intervalIntegral.integral_congr_ae (hrep.mono fun x hx h => ?_)
    rw [uIoc_of_le zero_le_one] at h
    have e (m : ℤ) : m • (x : 𝕋) = ((m * x : ℝ) : 𝕋) := by
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
    rw [hx h, e, e, onCircle_coe, onCircle_coe]
    push_cast; rfl
  · congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Multiplying the phase by an integer does not change the mean. -/
theorem integral_fract {m : ℤ} (hm : m ≠ 0) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ x in (0:ℝ)..1, g (Int.fract (m * x)) = ∫ x in (0:ℝ)..1, g x := by
  have h := integral_smul_eq hm (onCircle_measurable hg).aestronglyMeasurable
  rw [integral_onCircle, ← UnitAddCircle.intervalIntegral_preimage 0, zero_add] at h
  have e (x : ℝ) : onCircle g (m • (x : 𝕋)) = ((g (Int.fract (m * x)) : ℝ) : ℂ) := by
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, onCircle_coe]
  simp only [e] at h
  rw [intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

end OracleCount.RegularSecond.Noise
