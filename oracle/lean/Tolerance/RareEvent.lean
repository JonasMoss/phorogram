module

public import Tolerance.RareTwice
import Mathlib.Tactic

/-! # The time in a small set with a larger exponent, one weight

`rare_tube_event` gives the rate μ^(33/200). It is put into the second pass of the chain, which
gives the rate μ^(11/50). -/

open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic OracleCount.GridH1
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ε y μ : ℝ} {τ : Ω → Finset ℝ} {D : Set ℝ}

/-- The bounds for all time and for the time in D, together. -/
def bothFactor : ℝ := tubeFactor + rareFactor (33/200)

theorem bothFactor_ge : 1 ≤ bothFactor ∧ tubeFactor ≤ bothFactor ∧
    17*(3 + 2*testFactor (33/200)) ≤ bothFactor := by
  have h1 := tubeFactor_ge
  have h2 := testFactor_nonneg (β := 33/200) (by norm_num)
  unfold bothFactor rareFactor
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The constant of one sign test. -/
def secondFactor : ℝ := signConstant 16 (33/200) 4 * bothFactor^(5/6:ℝ)

theorem secondFactor_nonneg : 0 ≤ secondFactor :=
  mul_nonneg (signConstant_nonneg (by norm_num) (by norm_num) 4)
    (rpow_nonneg (zero_le_one.trans bothFactor_ge.1) _)

/-- The first pass, at the radii of the second one. -/
theorem first_radius {z u : ℝ → ℝ} {J j : ℕ} {F : ℝ} (hDμ : volume.real (D ∩ Ico 0 1) ≤ μ)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hF : 1 ≤ F) (hJ : ε ≤ width J) (hj : j ≤ J+4)
    (h : ∀ a ∈ Icc ε 1, volume.real (D ∩ timeTubeSet z u a) ≤ F*a*μ^(33/200:ℝ)) :
    volume.real (D ∩ timeTubeSet z u (2*(16+1)*width j)) ≤
      F*(2*(16+1)*width j)*μ^(33/200:ℝ) := by
  have h1 : width (J+4) ≤ width j := width_anti.antitone hj
  have h2 : (16:ℝ) * width (J+4) = width J := by unfold width; rw [pow_add]; ring
  have h3 := width_pos j
  rcases le_or_gt (2*(16+1)*width j) 1 with h4 | h4
  · exact h _ ⟨by linarith, h4⟩
  have h5 : volume.real (D ∩ timeTubeSet z u (2*(16+1)*width j)) ≤ μ := by
    refine (measureReal_mono (s₂ := D ∩ Ioc 0 1) (inter_subset_inter_right _ inter_subset_left)
      ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne).trans (le_of_eq_of_le ?_
        hDμ)
    exact measureReal_congr (Filter.EventuallyEqSet.inter (Filter.EventuallyEqSet.refl _ D)
      Ico_ae_eq_Ioc.symm)
  have h6 := rpow_le_rpow_of_exponent_ge hμ hμ1 (show (33/200:ℝ) ≤ 1 by norm_num)
  rw [rpow_one] at h6
  exact (h5.trans h6).trans (le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le hF h4.le))

/-- One sign test for one path, with constants filled in. The level is J + 4 and 2^4 = 16. -/
theorem second_fine {s : Finset ℝ} {J : ℕ} (hD : MeasurableSet D) (hW : Weight (ind D))
    (hDμ : volume.real (D ∩ Ico 0 1) ≤ μ) (hy : 1 ≤ y) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hε0 : 0 < ε) (he : ε ≤ 1) (hεμ : ε ≤ μ^(39/50:ℝ)) (hJ : ε ≤ width J)
    (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1)
    (h : RareEvent (ind D) (preState ε s) s (terminalSign (J+4) (-(ε/4))) 16 ε y μ)
    (hQ : ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1, tubeMass ε s u a ≤ tubeFactor * y^12 * a)
    (hR : ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1, volume.real (D ∩
      timeTubeSet (preState ε s) u a) ≤ bothFactor * y^12 * a * μ^(33/200:ℝ))
    {u v : ℝ → ℝ} (hu : HasEnergyOn u 0 1 1) (hv : Rounded u (J+4) v)
    (hit : ∃ t ∈ Icc (0:ℝ) 1, |preState ε s t - u t| ≤ 2) :
    |realization ε s (fun t => ind D t * if -(ε/4) < preState ε s t - v t then 1 else 0)| ≤
      secondFactor * y^12 * μ^(11/50:ℝ) := by
  obtain ⟨hf, hf', -⟩ := bothFactor_ge
  have hy0 : 0 ≤ y := by linarith
  have hw16 : (16:ℝ) * width (J+4) = width J := by unfold width; rw [pow_add]; ring
  have hQ1 : 1 ≤ bothFactor * y^12 := one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hy)
  obtain ⟨_, _, hpeak⟩ := timePeak_bounds (preState ε s) J
  have hp := timePeak_le_of_tubeMass hQ1 hJ fun u hu a ha =>
    (hQ u hu a ha).trans (by have := he.trans' hε0.le; have := hε0.le.trans ha.1; gcongr)
  refine (second_sign h hW (by norm_num) hy hQ1 hμ hμ1 (fun H hH => ind_variance hD hDμ hH)
    hs hε0.le he hεμ (preState_zero hs) (measurable_preState _ _) (hw16.symm ▸ hJ) ?_ hu
    (fun j hj => (hpeak u hu j hj).trans (mul_le_mul_of_nonneg_right hp (width_pos j).le))
    (fun j hj => first_radius hDμ hμ hμ1 hQ1 hJ hj (hR u hu))
    hit hv).trans_eq ?_
  · rw [hw16, abs_neg, abs_of_pos (by positivity)]; linarith
  · have h1 : (bothFactor * y^12)^(5/6:ℝ) = bothFactor^(5/6:ℝ) * y^10 := by
      rw [mul_rpow (by linarith) (by positivity), ← rpow_natCast y 12, ← rpow_mul hy0,
        ← rpow_natCast y 10]
      norm_num
    rw [h1]
    unfold secondFactor
    ring

/-- The compensated sum of the indicator of D alone. -/
theorem boundary_rate (hy : 1 ≤ y) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hε : 0 < ε)
    (hεμ : ε^2 ≤ μ) : boundary ε μ y ≤ 3*y^12*μ^(11/50:ℝ) := by
  have hy0 : 0 < y := by linarith
  have h1 : √μ ≤ μ^(11/50:ℝ) := by
    rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_ge hμ hμ1 (by norm_num)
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
    _ ≤ 3*(y^12*μ^(11/50:ℝ)) := by gcongr
    _ = _ := by ring

/-- `rare_tube_event` with the exponent 11/50. -/
theorem second_tube (h : MeshLaws P ε τ) (hD : MeasurableSet D) (hW : Weight (ind D))
    (hDμ : volume.real (D ∩ Ico 0 1) ≤ μ) (hεμ : ε^2 ≤ μ) (hμ1 : μ ≤ 1) (hεμ' : ε ≤ μ^(39/50:ℝ))
    (hy : 1 ≤ y) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 150 * exp (-y) ∧
      ∀ w ∈ G, ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1,
        volume.real (D ∩ timeTubeSet (preState ε (τ w)) u a) ≤
          17*(3 + 2*secondFactor) * y^12 * a * μ^(11/50:ℝ) := by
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
  obtain ⟨F₁, t6, p6, q6⟩ := rare_tube_event h hD hW hDμ hεμ hμ1 (β := 33/200) (by norm_num)
    (by norm_num) hy
  obtain ⟨F₂, t7, p7, q7⟩ := rare_tube_event hσ hD' hW' hDμ' hεμ hμ1 (β := 33/200) (by norm_num)
    (by norm_num) hy
  obtain ⟨S₀, t5, p5, q5⟩ := ind_test h hW hD hμ hDμ (by linarith : 0 < y)
  refine ⟨((((((G₀ ∩ T₁) ∩ T₂) ∩ W₁) ∩ W₂) ∩ S₀) ∩ F₁) ∩ F₂,
    ((((((hg₀.inter t1).inter t2).inter t3).inter t4).inter t5).inter t6).inter t7, ?_, ?_⟩
  · have hp0 : P.real G₀ᶜ = 0 := by simp [measureReal_def, hp₀]
    simp only [compl_inter]
    have u7 := measureReal_union_le (μ := P)
      ((((((G₀ᶜ ∪ T₁ᶜ) ∪ T₂ᶜ) ∪ W₁ᶜ) ∪ W₂ᶜ) ∪ S₀ᶜ) ∪ F₁ᶜ) F₂ᶜ
    have u6 := measureReal_union_le (μ := P) (((((G₀ᶜ ∪ T₁ᶜ) ∪ T₂ᶜ) ∪ W₁ᶜ) ∪ W₂ᶜ) ∪ S₀ᶜ) F₁ᶜ
    have u1 := measureReal_union_le (μ := P) ((((G₀ᶜ ∪ T₁ᶜ) ∪ T₂ᶜ) ∪ W₁ᶜ) ∪ W₂ᶜ) S₀ᶜ
    have u2 := measureReal_union_le (μ := P) (((G₀ᶜ ∪ T₁ᶜ) ∪ T₂ᶜ) ∪ W₁ᶜ) W₂ᶜ
    have u3 := measureReal_union_le (μ := P) ((G₀ᶜ ∪ T₁ᶜ) ∪ T₂ᶜ) W₁ᶜ
    have u4 := measureReal_union_le (μ := P) (G₀ᶜ ∪ T₁ᶜ) T₂ᶜ
    have u5 := measureReal_union_le (μ := P) G₀ᶜ T₁ᶜ
    linarith
  rintro w ⟨⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ u hu a ha
  have hboth (V a : ℝ) (ha : a ∈ Icc ε 1) (h : V ≤ 17*(3 + 2*testFactor (33/200)) * y^12 * a *
      μ^(33/200:ℝ)) : V ≤ bothFactor * y^12 * a * μ^(33/200:ℝ) := by
    have := bothFactor_ge.2.2
    have := he.le.trans ha.1
    exact h.trans (by gcongr)
  obtain ⟨hτ, e1⟩ := q3 w g3
  obtain ⟨hτ', e2⟩ := q4 w g4
  have hrate : 0 ≤ μ^(11/50:ℝ) := rpow_nonneg hμ.le _
  have hK := secondFactor_nonneg
  have hB : 0 ≤ (3 + 2*secondFactor) * y^12 * μ^(11/50:ℝ) := by positivity
  have hw : width (J+4) ≤ ε/8 := by
    have : (16:ℝ) * width (J+4) = width J := by unfold width; rw [pow_add]; ring
    linarith
  refine (wide_tube_le he ha.1 (B := (3 + 2*secondFactor) * y^12 * μ^(11/50:ℝ))
    fun c => ?_).trans_eq (by ring)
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
  have r1 := second_fine hD hW hDμ hy hμ hμ1 he hsm hεμ' hJ hτ e1 (q1 w g1)
    (fun u hu a ha => hboth _ a ha (q6 w g6 u hu a ha)) hu' hv hit
  have r2 := second_fine hD' hW' hDμ' hy hμ hμ1 he hsm hεμ' hJ hτ' e2 (q2 w g2)
    (fun u hu a ha => hboth _ a ha (q7 w g7 u hu a ha)) hU hv'
    hit'
  have r0 := (q5 w g5).trans (boundary_rate hy hμ hμ1 he hεμ)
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

end OracleCount.Tolerance
