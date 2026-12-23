module

public import GridGeneral.PlacedLimit

/-! # Placements from an independent sample

`placed_risk_indep`: the placement R n is random and independent of the sample that is fitted. If it
converges to r in L¹ in probability, the mean risk has the same limit as for r. The proof uses the
uniform limit for placements near r and a bound for all placements ≥ c. Mean values are taken over
the sample first and then over the placement, which is the mean under the product law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g r s : ℝ → ℝ} {G : ℕ → ℕ} {c l : ℝ}

theorem placedRisk_nonneg (f s : ℝ → ℝ) (K n : ℕ) : 0 ≤ placedRisk f s K n :=
  mul_nonneg (by positivity) (integral_nonneg fun X => Real.iInf_nonneg fun C =>
    histLoss_nonneg f X C.1)

/-- One bin per cell: the scaled risk is bounded, uniformly in the placement. -/
theorem placedRisk_bdd (hD : Dens f g) (hc : 0 < c) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    ∃ C, ∀ᶠ n in atTop, ∀ s, Placement s c → placedRisk f s (G n) n ≤ C := by
  let E := ∫ x in (0:ℝ)..1, g x ^ 2
  let B := (l/2*c)⁻¹
  have hG' : Tendsto (fun n => (G n:ℝ) / cb n) atTop (𝓝 l) := hG
  refine ⟨B^2 * E + supBd g * (l+2), ?_⟩
  filter_upwards [crit_pos hl hG, hG'.eventually_const_lt (half_lt_self hl),
    hG'.eventually_lt_const (lt_add_one l), cb_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n h0 h1 h2 h3 hn s hs
  have hcb : 0 < cb n := one_pos.trans_le h3
  have hK : (0:ℝ) < G n := by exact_mod_cast h0
  have hS := (supBd_pos g).le
  obtain ⟨p, hp, hmass, hset⟩ := hs.exists_mesh hc h0
  have hgap (J : ℕ) (hJ : J < G n) : 0 ≤ cb n * (p (J+1) - p J) ∧
      cb n * (p (J+1) - p J) ≤ B := by
    have h4 := (hp.lt J (J+1) (by omega) hJ).le
    refine ⟨mul_nonneg hcb.le (sub_nonneg.2 h4), ?_⟩
    have h5 := hs.sub_ge (hp.win_all.mem hJ.le).1 h4 (hp.win_all.mem hJ).2
    rw [hmass _ hJ, hmass _ hJ.le, ← sub_div] at h5
    push_cast at h5
    rw [add_sub_cancel_left, le_div_iff₀ hK] at h5
    rw [lt_div_iff₀ hcb] at h1
    simp only [B]
    rw [← one_div, le_div_iff₀ (by positivity)]
    have h6 : 0 ≤ c * (p (J+1) - p J) := mul_nonneg hc.le (sub_nonneg.2 h4)
    nlinarith [mul_le_mul_of_nonneg_left h1.le h6]
  have hV (J : ℕ) (hJ : J ∈ Finset.range (G n)) : blockV f p 1 n J ≤
      cb n * B^2 * (∫ x in p J..p (J+1), g x ^ 2) + supBd g := by
    have hJ' := Finset.mem_range.1 hJ
    have h4 := meshOpt_mean_le hD hn (hp.win (k := J) (m := 1) hJ')
    simp only [shiftMesh, add_zero] at h4
    rw [blockV, mul_one]
    refine h4.trans (add_le_add ?_ le_rfl)
    have h5 : 0 ≤ ∫ x in p J..p (J+1), g x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall (hp.lt J (J+1) (by omega) hJ').le
        fun _ => sq_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ h5
    have e : (n:ℝ) * (p (J+1) - p J)^2 = cb n * (cb n * (p (J+1) - p J))^2 := by
      rw [← cb_cube n]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hgap J hJ').1 (hgap J hJ').2 2) hcb.le
  have h6 := mesh_mean_le hD hn hp 1
  rw [Nat.div_one, mul_one, hp.last, sub_self] at h6
  have h7 := Finset.sum_le_sum hV
  have h8 := intervalIntegral.sum_integral_adjacent_intervals (n := G n) (μ := volume)
    (a := p) (f := fun x => g x ^ 2) fun J _ => hD.sq _ _
  rw [hp.first, hp.last] at h8
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h8, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h7
  rw [placedRisk, scaled_cb hn, hset, div_le_iff₀ hcb]
  rw [div_lt_iff₀ hcb] at h2
  have h9 : ((G n:ℝ) + 1) * supBd g ≤ (l+2) * cb n * supBd g :=
    mul_le_mul_of_nonneg_right (by linarith) hS
  simp only [E]
  nlinarith

/-- **The risk with a placement from an independent sample.** -/
theorem placed_risk_indep (h : H1Density f) (hc : 0 < c) (hl : 0 < l) (hr : Placement r c)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Q : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (Q n)] {R : ∀ n, Ω n → ℝ → ℝ}
    (hR : ∀ n ω, Placement (R n ω) c)
    (hs : ∀ η : ℝ, 0 < η → Tendsto (fun n => (Q n).real
      {ω | η < ∫ x in (0:ℝ)..1, |R n ω x - r x|}) atTop (𝓝 0))
    (hm : ∀ n, AEStronglyMeasurable
      (fun ω => ∫ X, knotLoss f X (placed (R n ω) (G n)) ∂sampleLaw f n) (Q n)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ ω, ∫ X, knotLoss f X (placed (R n ω) (G n)) ∂sampleLaw f n ∂Q n) atTop
      (𝓝 (∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1 / (l * r x)))) := by
  have hD := h.dens
  set L := ∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1 / (l * r x))
  have hL : placedConst (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) r l = L :=
    ext_placedConst f r l
  obtain ⟨C, hC⟩ := placedRisk_bdd hD hc hl hG
  let ψ (n : ℕ) (ω : Ω n) : ℝ := placedRisk (ext f) (R n ω) (G n) n
  have hψ (n : ℕ) : (n:ℝ)^(2/3:ℝ) * ∫ ω, ∫ X, knotLoss f X (placed (R n ω) (G n))
      ∂sampleLaw f n ∂Q n = ∫ ω, ψ n ω ∂Q n := by
    simp only [ψ, ext_placedRisk h]
    rw [integral_const_mul]
  have hψm (n : ℕ) : AEStronglyMeasurable (ψ n) (Q n) := by
    simp only [ψ, ext_placedRisk h]
    exact (hm n).const_mul _
  simp only [hψ]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, h1⟩ := placed_uniform hD hc hl hr hG (show 0 < ε/2 by positivity)
  have hlim := (hs η hη).const_mul (|C| + |L|)
  rw [mul_zero] at hlim
  filter_upwards [h1, hC, hlim.eventually_lt_const (show 0 < ε/2 by positivity)] with n h2 h3 h4
  let A : Set (Ω n) := toMeasurable (Q n) {ω | η < ∫ x in (0:ℝ)..1, |R n ω x - r x|}
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hQ : (Q n).real A = (Q n).real {ω | η < ∫ x in (0:ℝ)..1, |R n ω x - r x|} := by
    simp only [Measure.real, A, measure_toMeasurable]
  have hi : Integrable (ψ n) (Q n) := (integrable_const |C|).mono' (hψm n)
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (placedRisk_nonneg _ _ _ _)]
      exact (h3 _ (hR n ω)).trans (le_abs_self C))
  have hbd : Integrable (fun ω => ε/2 + A.indicator (fun _ => |C| + |L|) ω) (Q n) :=
    (integrable_const _).add ((integrable_const _).indicator hA)
  have h5 (ω : Ω n) : ‖ψ n ω - L‖ ≤ ε/2 + A.indicator (fun _ => |C| + |L|) ω := by
    rw [Real.norm_eq_abs]
    by_cases hω : η < ∫ x in (0:ℝ)..1, |R n ω x - r x|
    · rw [indicator_of_mem (subset_toMeasurable _ _ hω)]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (placedRisk_nonneg _ _ _ _)]
      linarith [h3 _ (hR n ω), le_abs_self C]
    · have h6 := h2 _ (hR n ω) (not_lt.1 hω)
      rw [hL] at h6
      exact h6.trans (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => by positivity) _))
  have h6 : ∫ ω, ψ n ω ∂Q n - L = ∫ ω, (ψ n ω - L) ∂Q n := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [Real.dist_eq, h6, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hbd (ae_of_all _ h5)).trans_lt ?_
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hA), integral_const,
    probReal_univ, one_smul, integral_indicator_const _ hA, smul_eq_mul, hQ]
  linarith

end OracleCount.GridGeneral
