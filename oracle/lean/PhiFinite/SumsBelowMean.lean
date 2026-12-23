module

public import PhiFinite.SumsBelowPath
public import PhiFinite.LevelMeans
public import PhiFinite.MissingMain
import Mathlib.Tactic

/-! # The means of the terms of `refine_path`

9.11 of `oracle/notes/phi-law-finite.md`, claim (3) of `window_sums`.

* `lenOf A` is the length of the set of all u in (s, U) with (u, g) in A. `lenOf_mean` is Tonelli.
* `loud_gap`: the mean gap on the paths that are not quiet has a high order in δ.
* `lost_le`: the lost gap is at most a sum of three terms. The path is not quiet, or the gap is
  small and the mild knot is missing, or the gap is large. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- The length of the set of all u in (s, U) with (u, g) in A. -/
def lenOf (s U : ℝ) (A : Set (ℝ × (ℕ → ℝ))) (g : ℕ → ℝ) : ℝ :=
  volume.real {u | u ∈ Ioo s U ∧ (u, g) ∈ A}

variable {δ e ρ s U Y h Tr y : ℝ} {S : Set ℕ} {a N M c : ℕ} {g : ℕ → ℝ} {A : Set (ℝ × (ℕ → ℝ))}

theorem lenOf_nonneg : 0 ≤ lenOf s U A g := measureReal_nonneg

theorem lenOf_le (hs : 0 ≤ s) (hsU : s ≤ U) : lenOf s U A g ≤ U := by
  refine (measureReal_mono (s₂ := Ioo s U) (sep_subset _ _) (by simp)).trans ?_
  rw [Real.volume_real_Ioo_of_le hsU]; linarith

theorem lenOf_ofReal : ENNReal.ofReal (lenOf s U A g) = volume {u | u ∈ Ioo s U ∧ (u, g) ∈ A} :=
  ofReal_measureReal (((measure_mono (sep_subset (Ioo s U) _)).trans_lt
    (by simp)).ne)

theorem lenOf_measurable (hA : MeasurableSet A) (s U : ℝ) : Measurable (lenOf s U A) := by
  have hB : MeasurableSet ((Ioo s U ×ˢ univ) ∩ A : Set (ℝ × (ℕ → ℝ))) :=
    (measurableSet_Ioo.prod .univ).inter hA
  have h1 := (measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) hB).ennreal_toReal
  have h2 : lenOf s U A = fun g => (volume ((fun u => (u, g)) ⁻¹'
      ((Ioo s U ×ˢ univ) ∩ A : Set (ℝ × (ℕ → ℝ))))).toReal := by
    ext g
    change (volume _).toReal = _
    congr 2
    ext u; simp
  rw [h2]; exact h1

/-- Tonelli. -/
theorem lenOf_mean (hs : 0 ≤ s) (hsU : s ≤ U) (hA : MeasurableSet A) {D : (ℕ → ℝ) → ℝ}
    (hD : Integrable D gaussLaw) (hD0 : ∀ g, 0 ≤ D g) :
    Integrable (fun g => lenOf s U A g * D g) gaussLaw ∧
    ∫⁻ g, (∫⁻ u in Ioo s U, ENNReal.ofReal ({u | (u, g) ∈ A}.indicator (fun _ => D g) u))
      ∂gaussLaw = ENNReal.ofReal (∫ g, lenOf s U A g * D g ∂gaussLaw) := by
  have h1 : Integrable (fun g => lenOf s U A g * D g) gaussLaw :=
    hD.bdd_mul (c := U) (lenOf_measurable hA s U).aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg lenOf_nonneg]; exact lenOf_le hs hsU)
  refine ⟨h1, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal h1
    (ae_of_all _ fun g => mul_nonneg lenOf_nonneg (hD0 g))]
  refine lintegral_congr fun g => ?_
  have hB : MeasurableSet {u | (u, g) ∈ A} := measurable_prodMk_right hA
  have h2 : (fun u => ENNReal.ofReal ({u | (u, g) ∈ A}.indicator (fun _ => D g) u)) =
      {u | (u, g) ∈ A}.indicator fun _ => ENNReal.ofReal (D g) := by
    ext u
    by_cases hu : u ∈ {u | (u, g) ∈ A}
    · rw [indicator_of_mem hu, indicator_of_mem hu]
    · rw [indicator_of_notMem hu, indicator_of_notMem hu, ENNReal.ofReal_zero]
  rw [h2, lintegral_indicator_const hB, Measure.restrict_apply hB, mul_comm (lenOf s U A g),
    ENNReal.ofReal_mul (hD0 g), lenOf_ofReal, inter_comm]
  rfl

/-- The two signs of g together. -/
theorem mean_of_sym {A D G : (ℕ → ℝ) → ℝ} {p q r : ℝ} (iA : Integrable A gaussLaw)
    (iD : Integrable D gaussLaw) (iG : Integrable G gaussLaw)
    (H : ∀ g, p*(A g + A (-g)) ≤ G g + q*(D g + D (-g)) + r) :
    2*p*∫ g, A g ∂gaussLaw ≤ ∫ g, G g ∂gaussLaw + 2*q*∫ g, D g ∂gaussLaw + r := by
  have hl : MeasurePreserving (MeasurableEquiv.neg (ℕ → ℝ)) gaussLaw gaussLaw := PriceLimit.neg_law
  have sym {f : (ℕ → ℝ) → ℝ} (hf : Integrable f gaussLaw) : Integrable (fun g => f (-g)) gaussLaw ∧
      ∫ g, f (-g) ∂gaussLaw = ∫ g, f g ∂gaussLaw :=
    ⟨hl.integrable_comp_of_integrable hf, hl.integral_comp' f⟩
  obtain ⟨a1, a2⟩ := sym iA
  obtain ⟨d1, d2⟩ := sym iD
  have k0 : Integrable (fun g => A g + A (-g)) gaussLaw := iA.add a1
  have k1 : Integrable (fun g => D g + D (-g)) gaussLaw := iD.add d1
  have k2 : Integrable (fun g => q*(D g + D (-g))) gaussLaw := k1.const_mul q
  have k3 : Integrable (fun g => G g + q*(D g + D (-g))) gaussLaw := iG.add k2
  have h1 := integral_mono (k0.const_mul p) (k3.add (integrable_const r)) H
  simp only [Pi.add_apply] at h1
  rw [integral_const_mul, integral_add iA a1, a2, integral_add k3 (integrable_const r),
    integral_add iG k2, integral_const_mul, integral_add iD d1, d2] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith

/-- The firm pairs. -/
theorem firm_measurable (hδ : 0 < δ) (he : 0 < e) (ρ Y h : ℝ) (S : Set ℕ) (a N M : ℕ) :
    MeasurableSet {p : ℝ × (ℕ → ℝ) | Firm δ e ρ Y h S a N M p.1 p.2} :=
  measurableSet_lt ((lev_measurable hδ he ρ Y S a N M).add_const h)
    ((highEven_measurable a N).comp measurable_snd)

theorem hasMild_measurable (δ e ρ Y : ℝ) (S : Set ℕ) (a N M : ℕ) :
    MeasurableSet {g | HasMild δ e ρ Y S a N M g} := by
  refine measurableSet_setOfPred.2 (of_pts_measurable
    (F := fun g P => ∃ i p j, Mild δ ρ Y P a N g i p j) (finCost_measurable δ e
      (wall_measurable δ e S M)) M fun P => ?_)
  refine .exists fun i => .exists fun p => .exists fun j => ?_
  have m1 (i j : ℕ) : Measurable fun g : ℕ → ℝ => |MeshExcess.slope g i j| ≤ Y*√δ :=
    measurableSet_setOfPred.1 (measurableSet_le (slope_measurable i j).norm measurable_const)
  have m2 : Measurable fun g : ℕ → ℝ => 0 < kink δ g i p j :=
    measurableSet_setOfPred.1 (measurableSet_lt measurable_const (kink_measurable δ i p j))
  exact measurable_const.and (measurable_const.and (measurable_const.and (measurable_const.and
    (measurable_const.and (measurable_const.and (measurable_const.and ((m1 i p).and
      ((m1 p j).and m2))))))))

/-- The gap on the paths that are not quiet. -/
theorem loud_gap : ∀ (Y η : ℝ) (N : ℕ), 0 < Y → 0 < η → 0 < N → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (δ : ℝ) (a : ℕ), 0 < δ → δ ≤ δ₀ →
      ∫ g, {g | ¬ Quiet δ Y a g}.indicator (gap a N) g ∂gaussLaw ≤ η*(N*δ) := by
  intro Y η N hY hη hN
  obtain ⟨C, hC, four⟩ := osc_four
  obtain ⟨i1, i2⟩ := four N hN
  obtain ⟨δ₁, h1, quiet⟩ := quiet_prob Y hY
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨min δ₁ (min 1 (η/(1+C*(N:ℝ)^2))), by positivity, fun δ a hδ hδ' => ?_⟩
  simp only [le_min_iff] at hδ'
  obtain ⟨d1, d2, d3⟩ := hδ'
  rw [le_div_iff₀ (by positivity)] at d3
  obtain ⟨j1, j2⟩ := steps_int i1 a
  have mQ := quiet_measurable δ Y a
  have k1 : Integrable ({g | ¬ Quiet δ Y a g}.indicator fun _ => (δ^2)⁻¹) gaussLaw :=
    (integrable_const _).indicator mQ
  have key (g : ℕ → ℝ) : {g | ¬ Quiet δ Y a g}.indicator (gap a N) g ≤
      {g | ¬ Quiet δ Y a g}.indicator (fun _ => (δ^2)⁻¹) g + δ^6*(osc N (stepsFrom a g))^4 := by
    have b0 := osc_nonneg N (stepsFrom a g)
    have b1 : gap a N g ≤ osc N (stepsFrom a g) := gap_le_osc _ _
    by_cases hg : g ∈ {g | ¬ Quiet δ Y a g}
    · rw [indicator_of_mem hg, indicator_of_mem hg]
      refine b1.trans ?_
      set z := osc N (stepsFrom a g)
      rcases le_total z (δ^2)⁻¹ with h3 | h3
      · have : 0 ≤ δ^6*z^4 := by positivity
        linarith
      · have h4 : 1 ≤ δ^2*z := by rwa [inv_le_iff_one_le_mul₀' (by positivity)] at h3
        have h5 : 1 ≤ (δ^2*z)^3 := one_le_pow₀ h4
        have h6 : z*1 ≤ z*(δ^2*z)^3 := mul_le_mul_of_nonneg_left h5 b0
        have h7 : 0 ≤ (δ^2)⁻¹ := by positivity
        calc z = z*1 := (mul_one z).symm
          _ ≤ z*(δ^2*z)^3 := h6
          _ = δ^6*z^4 := by ring
          _ ≤ _ := by linarith
    · rw [indicator_of_notMem hg, indicator_of_notMem hg]
      positivity
  refine (integral_mono ((gap_integrable a hN).indicator mQ) (k1.add (j1.const_mul _)) key).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add k1 (j1.const_mul _), integral_const_mul, j2, integral_indicator_const _ mQ,
    smul_eq_mul]
  have q1 : gaussLaw.real {g | ¬ Quiet δ Y a g} * (δ^2)⁻¹ ≤ δ^2 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    calc _ ≤ δ^4 := quiet δ a hδ d1
      _ = δ^2*δ^2 := by ring
  have q2 : δ^6 * ∫ g, (osc N g)^4 ∂gaussLaw ≤ δ^2*(C*(N:ℝ)^2) := by
    refine mul_le_mul (pow_le_pow_of_le_one hδ.le d2 (by norm_num)) i2 ?_ (by positivity)
    exact integral_nonneg fun g => by positivity
  calc _ ≤ δ^2 + δ^2*(C*(N:ℝ)^2) := add_le_add q1 q2
    _ = δ*(1+C*(N:ℝ)^2)*δ := by ring
    _ ≤ η*δ := mul_le_mul_of_nonneg_right d3 hδ.le
    _ ≤ η*(N*δ) := by
      refine mul_le_mul_of_nonneg_left ?_ hη.le
      nlinarith

/-- **The three parts of the lost gap.** -/
theorem lost_le (hs : 0 ≤ s) (hsU : s ≤ U) (hTr : 0 ≤ Tr) (g : ℕ → ℝ) :
    lostGap δ e ρ s U Y h S a N M g ≤ U * {g | ¬ Quiet δ Y a g}.indicator (gap a N) g +
      Tr * {g | ¬ HasMild δ e ρ Y S a N M g}.indicator (firmLen δ e ρ s U Y h S a N M) g +
      lenOf s U {p | Firm δ e ρ Y h S a N M p.1 p.2 ∧ Tr < gap a N p.2} g * gap a N g := by
  have b0 : 0 ≤ gap a N g := gap_nonneg _ _ _
  have b1 : 0 ≤ U := hs.trans hsU
  have c1 : 0 ≤ U * {g | ¬ Quiet δ Y a g}.indicator (gap a N) g :=
    mul_nonneg b1 (indicator_nonneg (fun g _ => gap_nonneg a N g) g)
  have c2 : 0 ≤ Tr * {g | ¬ HasMild δ e ρ Y S a N M g}.indicator
      (firmLen δ e ρ s U Y h S a N M) g :=
    mul_nonneg hTr (indicator_nonneg (fun g _ => firmLen_nonneg) g)
  have c3 : 0 ≤ lenOf s U {p | Firm δ e ρ Y h S a N M p.1 p.2 ∧ Tr < gap a N p.2} g * gap a N g :=
    mul_nonneg lenOf_nonneg b0
  by_cases h0 : Quiet δ Y a g ∧ HasMild δ e ρ Y S a N M g
  · rw [lostGap, ite_eq_left h0]; linarith
  rw [lostGap_eq h0]
  by_cases h1 : Quiet δ Y a g
  · have h2 : g ∈ {g | ¬ HasMild δ e ρ Y S a N M g} := fun h => h0 ⟨h1, h⟩
    rcases le_or_gt (gap a N g) Tr with h3 | h3
    · have h4 := mul_le_mul_of_nonneg_left h3 (firmLen_nonneg (δ := δ) (e := e) (ρ := ρ) (s := s)
        (U := U) (Y := Y) (h := h) (S := S) (a := a) (N := N) (M := M) (g := g))
      rw [indicator_of_mem h2] at c2 ⊢
      linarith
    · have h4 : firmLen δ e ρ s U Y h S a N M g =
          lenOf s U {p | Firm δ e ρ Y h S a N M p.1 p.2 ∧ Tr < gap a N p.2} g := by
        simp [firmLen, lenOf, h3]
      rw [h4]; linarith
  · have h2 : g ∈ {g | ¬ Quiet δ Y a g} := h1
    rw [indicator_of_mem h2] at c1 ⊢
    have := mul_le_mul_of_nonneg_right (firmLen_le (δ := δ) (e := e) (ρ := ρ) (Y := Y) (h := h)
      (S := S) (a := a) (N := N) (M := M) (g := g) hsU hs) b0
    linarith

end OracleCount.PhiFinite
