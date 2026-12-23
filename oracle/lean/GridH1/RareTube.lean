module

public import GridH1.RareTime

/-! # Time in a tube during a small set, on one event

The set D is a finite union of intervals here, or any set whose indicator has countably many breaks.
On one event of probability at least 1 - 50 exp(-y) the time in D within distance a of u is at most
K y^12 a μ^β, for all curves u of energy one and all ε ≤ a ≤ 1. -/

open MeasureTheory ProbabilityTheory Set Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ε y μ β : ℝ} {τ : Ω → Finset ℝ} {D : Set ℝ}

/-- The constant of one sign test, with the tube bound put in. -/
def testFactor (β : ℝ) : ℝ := signConstant 16 β 4 * tubeFactor^(5/6:ℝ)

theorem testFactor_nonneg (hβ : β < 1/6) : 0 ≤ testFactor β :=
  mul_nonneg (signConstant_nonneg (by norm_num) hβ 4)
    (rpow_nonneg (zero_le_one.trans tubeFactor_ge) _)

/-- The set seen by the reversed path. -/
theorem reflect_volume (hD : MeasurableSet D) (hμ : volume.real (D ∩ Ico 0 1) ≤ μ) :
    volume.real ((fun t : ℝ => 1 - t) ⁻¹' D ∩ Ico 0 1) ≤ μ := by
  refine le_trans (le_of_eq ?_) hμ
  have h1 : (fun t : ℝ => 1 - t) ⁻¹' D ∩ Ico 0 1 = (fun t : ℝ => 1 - t) ⁻¹' (D ∩ Ioc 0 1) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, by linarith, by linarith⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, by linarith, by linarith⟩
  rw [h1, measureReal_def, (Measure.measurePreserving_sub_left volume (1:ℝ)).measure_preimage
    (hD.inter measurableSet_Ioc).nullMeasurableSet, measureReal_def]
  congr 1
  exact measure_congr (Filter.EventuallyEqSet.inter (Filter.EventuallyEqSet.refl _ D)
    Ico_ae_eq_Ioc.symm)

/-- One sign test for one path, with constants filled in. The level is J + 4 and 2^4 = 16. -/
theorem fine_sign_test {s : Finset ℝ} {J : ℕ} (hD : MeasurableSet D) (hW : Weight (ind D))
    (hDμ : volume.real (D ∩ Ico 0 1) ≤ μ) (hy : 1 ≤ y) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hβ : 0 ≤ β)
    (hβ' : β < 1/6) (hε0 : 0 < ε) (he : ε ≤ 1) (hεμ : ε^2 ≤ μ) (hJ : ε ≤ width J)
    (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1)
    (h : RareEvent (ind D) (preState ε s) s (terminalSign (J+4) (-(ε/4))) 16 ε y μ)
    (hQ : ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1, tubeMass ε s u a ≤ tubeFactor * y^12 * a)
    {u v : ℝ → ℝ} (hu : HasEnergyOn u 0 1 1) (hv : Rounded u (J+4) v)
    (hit : ∃ t ∈ Icc (0:ℝ) 1, |preState ε s t - u t| ≤ 2) :
    |realization ε s (fun t => ind D t * if -(ε/4) < preState ε s t - v t then 1 else 0)| ≤
      testFactor β * y^12 * μ^β := by
  have hf := tubeFactor_ge
  have hy0 : 0 ≤ y := by linarith
  have hw16 : (16:ℝ) * width (J+4) = width J := by unfold width; rw [pow_add]; ring
  have hQ1 : 1 ≤ tubeFactor * y^12 := one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hy)
  obtain ⟨_, _, hpeak⟩ := timePeak_bounds (preState ε s) J
  have hp := timePeak_le_of_tubeMass hQ1 hJ hQ
  refine (h.sign_test hW (by norm_num) hy hQ1 hμ hμ1 hβ hβ' (fun H hH => ind_variance hD hDμ hH)
    hs hε0.le he hεμ (preState_zero hs) (measurable_preState _ _) (hw16.symm ▸ hJ) ?_ hu
    (fun j hj => (hpeak u hu j hj).trans (mul_le_mul_of_nonneg_right hp (width_pos j).le))
    hit hv).trans_eq ?_
  · rw [hw16, abs_neg, abs_of_pos (by positivity)]; linarith
  · have h1 : (tubeFactor * y^12)^(5/6:ℝ) = tubeFactor^(5/6:ℝ) * y^10 := by
      rw [mul_rpow (by linarith) (by positivity), ← rpow_natCast y 12, ← rpow_mul hy0,
        ← rpow_natCast y 10]
      norm_num
    rw [h1]
    unfold testFactor
    ring

/-- The constant of the final bound, before the envelope. -/
def rareFactor (β : ℝ) : ℝ := 34 * (3 + 2*testFactor β)

theorem rareFactor_ge (hβ : β < 1/6) : 1 ≤ rareFactor β := by
  have := testFactor_nonneg hβ
  unfold rareFactor; linarith

/-- The compensated sum of the indicator of D alone. -/
theorem boundary_le_rate (hy : 1 ≤ y) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hβ' : β < 1/6) (hε : 0 < ε)
    (hεμ : ε^2 ≤ μ) : boundary ε μ y ≤ 3*y^12*μ^β := by
  have hy0 : 0 < y := by linarith
  have h1 : √μ ≤ μ^β := by
    rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_ge hμ hμ1 (by linarith)
  have h2 : ε ≤ √μ := le_sqrt_of_sq_le hεμ
  have h3 : √(2*μ*y) ≤ 2*y*√μ := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt hμ.le]
    nlinarith [mul_pos hμ hy0]
  have h4 : y ≤ y^12 := le_self_pow₀ hy (by norm_num)
  have h5 : 0 ≤ √μ := sqrt_nonneg _
  have h6 : ε*y ≤ √μ*y := mul_le_mul_of_nonneg_right h2 hy0.le
  calc boundary ε μ y ≤ 3*(y*√μ) := by unfold boundary; nlinarith
    _ ≤ 3*(y^12*μ^β) := by gcongr
    _ = _ := by ring

theorem rare_tube_event (h : MeshLaws P ε τ) (hD : MeasurableSet D) (hW : Weight (ind D))
    (hDμ : volume.real (D ∩ Ico 0 1) ≤ μ) (hεμ : ε^2 ≤ μ) (hμ1 : μ ≤ 1) (hβ : 0 ≤ β)
    (hβ' : β < 1/6) (hy : 1 ≤ y) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 50 * exp (-y) ∧
      ∀ w ∈ G, ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1,
        volume.real (D ∩ timeTubeSet (preState ε (τ w)) u a) ≤
          17*(3 + 2*testFactor β) * y^12 * a * μ^β := by
  have he := h.positive
  have hμ : 0 < μ := lt_of_lt_of_le (by positivity) hεμ
  obtain ⟨J, hJ, hJ'⟩ := covering_radius he h.small
  obtain ⟨G₀, hg₀, hp₀, σ, hσ, hσ'⟩ := h.reverse
  let D' := (fun t : ℝ => 1 - t) ⁻¹' D
  have hDD : ind D' = fun t => ind D (1-t) := by
    funext t; simp only [ind, D', indicator, mem_preimage, Pi.one_apply]
  have hD' : MeasurableSet D' := (by fun_prop : Measurable (fun t : ℝ => 1 - t)) hD
  have hDμ' : volume.real (D' ∩ Ico 0 1) ≤ μ := reflect_volume hD hDμ
  have hW' : Weight (ind D') := by rw [hDD]; exact hW.reflect
  obtain ⟨T₁, t1, p1, q1⟩ := h.tube_event hy
  obtain ⟨T₂, t2, p2, q2⟩ := hσ.tube_event hy
  obtain ⟨W₁, t3, p3, q3⟩ := rare_event h hW hμ (fun H hH => ind_variance hD hDμ hH) hy
    (show (1:ℝ) ≤ 16 by norm_num) (g := terminalSign (J+4) (-(ε/4))) (fun _ => fewBreaks_sign _)
  obtain ⟨W₂, t4, p4, q4⟩ := rare_event hσ hW' hμ (fun H hH => ind_variance hD' hDμ' hH) hy
    (show (1:ℝ) ≤ 16 by norm_num) (g := terminalSign (J+4) (-(ε/4))) (fun _ => fewBreaks_sign _)
  obtain ⟨S₀, t5, p5, q5⟩ := ind_test h hW hD hμ hDμ (by linarith : 0 < y)
  refine ⟨((((G₀ ∩ T₁) ∩ T₂) ∩ W₁) ∩ W₂) ∩ S₀,
    ((((hg₀.inter t1).inter t2).inter t3).inter t4).inter t5, ?_, ?_⟩
  · have hp0 : P.real G₀ᶜ = 0 := by simp [measureReal_def, hp₀]
    simp only [compl_inter]
    have u1 := measureReal_union_le (μ := P) ((((G₀ᶜ ∪ T₁ᶜ) ∪ T₂ᶜ) ∪ W₁ᶜ) ∪ W₂ᶜ) S₀ᶜ
    have u2 := measureReal_union_le (μ := P) (((G₀ᶜ ∪ T₁ᶜ) ∪ T₂ᶜ) ∪ W₁ᶜ) W₂ᶜ
    have u3 := measureReal_union_le (μ := P) ((G₀ᶜ ∪ T₁ᶜ) ∪ T₂ᶜ) W₁ᶜ
    have u4 := measureReal_union_le (μ := P) (G₀ᶜ ∪ T₁ᶜ) T₂ᶜ
    have u5 := measureReal_union_le (μ := P) G₀ᶜ T₁ᶜ
    linarith
  rintro w ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩ u hu a ha
  obtain ⟨hτ, e1⟩ := q3 w g3
  obtain ⟨hτ', e2⟩ := q4 w g4
  have hrate : 0 ≤ μ^β := rpow_nonneg hμ.le _
  have hK := testFactor_nonneg hβ'
  have hB : 0 ≤ (3 + 2*testFactor β) * y^12 * μ^β := by positivity
  have hw : width (J+4) ≤ ε/8 := by
    have : (16:ℝ) * width (J+4) = width J := by unfold width; rw [pow_add]; ring
    linarith
  refine (wide_tube_le he ha.1 (B := (3 + 2*testFactor β) * y^12 * μ^β) fun c => ?_).trans_eq
    (by ring)
  -- one narrow tube around the translate
  let u' := fun t => u t + c
  have hu' : HasEnergyOn u' 0 1 1 := energy_add_const hu c
  change volume.real (D ∩ timeTubeSet (preState ε (τ w)) u' (ε/16)) ≤ _
  rcases (D ∩ timeTubeSet (preState ε (τ w)) u' (ε/16)).eq_empty_or_nonempty with h0 | ⟨r, hr⟩
  · rw [h0, measureReal_empty]; exact mul_nonneg he.le hB
  let Z := preState ε (τ w)
  let U := fun t => Z 1 - u' (1-t)
  have hU : HasEnergyOn U 0 1 1 := hu'.reflect _
  have hrI : r ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hr.2.1
  have hrt : |Z r - u' r| ≤ ε/16 := hr.2.2
  have hsm := h.small
  have hit : ∃ t ∈ Icc (0:ℝ) 1, |preState ε (τ w) t - u' t| ≤ 2 := ⟨r, hrI, hrt.trans (by linarith)⟩
  have hit' : ∃ t ∈ Icc (0:ℝ) 1, |preState ε (σ w) t - U t| ≤ 2 := by
    refine ⟨1-r, ⟨by linarith [hrI.2], by linarith [hrI.1]⟩, ?_⟩
    have h1 : preState ε (σ w) (1-r) - U (1-r) = u' r - postState ε (τ w) r := by
      rw [hσ' w g0, preState_reflect hτ]
      simp only [U, Z]
      rw [show 1 - (1-r) = r by ring]; ring
    have h2 := abs_le.mp hrt
    rw [h1, postState_eq]
    split
    · exact abs_le.mpr ⟨by linarith [h2.2], by linarith [h2.1]⟩
    · exact abs_le.mpr ⟨by linarith [h2.2], by linarith [h2.1]⟩
  obtain ⟨v, hv⟩ := exists_rounded hu' (J+4)
  obtain ⟨v', hv'⟩ := exists_rounded hU (J+4)
  have r1 := fine_sign_test hD hW hDμ hy hμ hμ1 hβ hβ' he hsm hεμ hJ hτ e1 (q1 w g1) hu' hv hit
  have r2 := fine_sign_test hD' hW' hDμ' hy hμ hμ1 hβ hβ' he hsm hεμ hJ hτ' e2 (q2 w g2) hU hv'
    hit'
  have r0 := (q5 w g5).trans (boundary_le_rate hy hμ hμ1 hβ' he hεμ)
  rw [hσ' w g0] at r2
  simp only [hDD] at r2
  have hmr : Measurable (fun x : ℝ => if -(ε/4) < x then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  have hbr : ∀ x : ℝ, (if -(ε/4) < x then (1:ℝ) else 0) ∈ Icc (0:ℝ) 1 := by
    intro x; split <;> simp
  have key := near_time_le he hτ hW hD hu'
    (fun t ht => (hv.approx t ht).trans hw) (fun t ht => (hv'.approx t ht).trans hw)
    (hv.rule_integrable hu' hmr hbr (measurable_preState _ _))
    (hv'.rule_integrable hU hmr hbr (measurable_preState _ _))
  rw [← div_le_iff₀' he]
  refine key.trans ?_
  rw [abs_le] at r0 r1 r2
  linarith [r0.2, r1.1, r2.1]

end OracleCount.GridH1
