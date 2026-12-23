module

public import MeshExcess.UpperMean
public import MeshExcess.UpperRound
public import GridGeneral.BestPhi

/-! # The upper bound for the mesh excess

`coarse_le` (Proposition 1 of `oracle/notes/wip/mesh-upper.md`): a mesh of width 2δ costs at most
a constant times √δ more per unit length than a mesh of width δ.

`mesh_excess_upper`: the cost per unit length with r knots per unit exceeds `sharpC` by at most
K/√r for all r ≥ 1. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk GridGeneral
variable {δ : ℝ} {m M : ℕ}

theorem risk_fine {η : ℝ} (hη2 : η^2 = δ^3) (M : ℕ) :
    modelRisk 1 1 δ M = ∫ g, opt (baseCost η g) M ∂gaussLaw :=
  integral_congr_ae (ae_of_all _ fun g => opt_congr fun _ _ h _ => baseCost_eq hη2 g h.le)

/-- The coarse mesh on the fine path. -/
theorem risk_coarse {η : ℝ} (hη2 : η^2 = δ^3) (m : ℕ) :
    Integrable (fun g => opt (fun i j => baseCost η g (2*i) (2*j)) m) gaussLaw ∧
    modelRisk 1 1 (2*δ) m = ∫ g, opt (fun i j => baseCost η g (2*i) (2*j)) m ∂gaussLaw := by
  have hm := groupSum_measurable 2
  have e (g : ℕ → ℝ) : opt (modelCost 1 1 (2*δ) (groupSum 2 g)) m =
      opt (fun i j => baseCost η g (2*i) (2*j)) m := by
    refine opt_congr fun i j h _ => ?_
    have h1 := modelCost_group 1 1 δ two_pos g i j h
    push_cast at h1
    rw [← h1, baseCost_eq hη2 g (by omega)]
  have hi := modelOpt_integrable 1 1 (2*δ) m
  rw [← gaussLaw_group two_pos] at hi
  refine ⟨(hi.comp_measurable hm).congr (ae_of_all _ e), ?_⟩
  conv_lhs => rw [modelRisk, ← gaussLaw_group two_pos]
  rw [integral_map hm.aemeasurable (modelOpt_measurable 1 1 (2*δ) m).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ e)

/-- The bound for a finite number of cells, with s = √δ. -/
theorem finite_le {s : ℝ} (hs : 0 < s) (hs1 : s^2 ≤ 1/2^16) (hm : 0 < m)
    (hm2 : 1 ≤ 2*s^3*((2*m:ℕ):ℝ)^2) :
    modelRisk 1 1 (2*s^2) m / (m*(2*s^2)) ≤
      (modelRisk 1 1 (s^2) (2*m) / ((2*m:ℕ)*s^2) + (8*s + 1/s^2/((2*m:ℕ):ℝ)^2)) *
        (1 + 8000*(96*s + s^2)) + 8000*(s*cweight + s) := by
  set M := 2*m with hM
  have hM0 : 0 < M := by omega
  have hMp : (0:ℝ) < M := by exact_mod_cast hM0
  have hδ : 0 < s^2 := by positivity
  have hη : 0 < s^3 := by positivity
  have hη2 : (s^3)^2 = (s^2)^3 := by ring
  have hs2 : s ≤ 1 := by
    by_contra h
    push Not at h
    have : 1 < s^2 := by nlinarith
    norm_num at hs1; linarith
  have hηδ : s^3 ≤ s^2 := pow_le_pow_of_le_one hs.le hs2 (by norm_num)
  have hδη : (s^2)^2 ≤ s^3 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one hs.le hs2 (by norm_num)
  obtain ⟨hc, ec⟩ := risk_coarse hη2 m
  obtain ⟨hw, hwl⟩ := weight_mean hη hδ hη2 hs1 hM0
  have hF := taxedBase_integrable hη hη2 hM0
  have hFl : ∫ g, taxedBase (s^3) g M ∂gaussLaw ≤
      modelRisk 1 1 (s^2) M + (8*(s^3*M) + 1/(M:ℝ)) := by
    have h1 := integral_mono hF ((baseOpt_integrable hη2 M).add
      (integrable_const (8*(s^3*M) + 1/(M:ℝ)))) fun g => taxedBase_price hη g hM0
    rw [integral_add' (baseOpt_integrable hη2 M) (integrable_const _), ← risk_fine hη2 M] at h1
    simpa using h1
  have h1 : modelRisk 1 1 (2*s^2) m ≤ ∫ g, taxedBase (s^3) g M ∂gaussLaw +
      8000*(s^3 * ∫ g, weight (s^3) g M ∂gaussLaw + s^3*M +
        s^2 * ∫ g, taxedBase (s^3) g M ∂gaussLaw) := by
    rw [ec]
    have i1 : Integrable (fun g => s^3 * weight (s^3) g M + s^3*M) gaussLaw :=
      (hw.const_mul _).add (integrable_const _)
    have i2 : Integrable (fun g => s^3 * weight (s^3) g M + s^3*M +
        s^2 * taxedBase (s^3) g M) gaussLaw := i1.add (hF.const_mul _)
    have h2 := integral_mono hc (hF.add (i2.const_mul 8000)) fun g =>
      round_le hη hη2 hδ hηδ hδη g hm hM hm2
    rw [integral_add' hF (i2.const_mul 8000), integral_const_mul (8000:ℝ),
      integral_add i1 (hF.const_mul _), integral_add (hw.const_mul _) (integrable_const _),
      integral_const_mul (s^3), integral_const_mul (s^2)] at h2
    simpa using h2
  set A := modelRisk 1 1 (s^2) M
  set F := ∫ g, taxedBase (s^3) g M ∂gaussLaw
  set W := ∫ g, weight (s^3) g M ∂gaussLaw
  have h2 : s^3*W ≤ s^3*cweight*M + 96*s*F := by
    refine (mul_le_mul_of_nonneg_left hwl hη.le).trans_eq ?_
    field_simp
  have h3 : modelRisk 1 1 (2*s^2) m ≤ F*(1 + 8000*(96*s + s^2)) +
      8000*(s^3*cweight*M + s^3*M) := by linarith
  have h4 := mul_le_mul_of_nonneg_right hFl (show 0 ≤ 1 + 8000*(96*s + s^2) by positivity)
  have e1 : (m:ℝ)*(2*s^2) = M*s^2 := by rw [hM]; push_cast; ring
  rw [e1, div_le_iff₀ (by positivity)]
  refine (h3.trans (add_le_add_left h4 _)).trans_eq ?_
  field_simp

/-- **Proposition 1.** -/
theorem coarse_le {s : ℝ} (hs : 0 < s) (hs1 : s^2 ≤ 1/2^16) (hG : gridC 1 1 (s^2) ≤ 3) :
    gridC 1 1 (2*s^2) ≤ gridC 1 1 (s^2) + (8 + 8000*(97*11 + cweight + 1))*s := by
  have h2 : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_id.const_mul_atTop' two_pos
  have hcast : Tendsto (fun m : ℕ => ((2*m:ℕ):ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp h2)
  have h3 : Tendsto (fun m : ℕ => 1/s^2/((2*m:ℕ):ℝ)^2) atTop (𝓝 0) :=
    hcast.const_div_atTop _
  have h4 := (((((gridC_tendsto 1 zero_le_one (show 0 < s^2 by positivity)).comp h2).add
    (h3.const_add (8*s))).mul_const (1 + 8000*(96*s + s^2))).add_const (8000*(s*cweight + s)))
  have h5 := le_of_tendsto_of_tendsto
    (gridC_tendsto 1 zero_le_one (show 0 < 2*s^2 by positivity)) h4 (by
      filter_upwards [eventually_gt_atTop 0, hcast.eventually_ge_atTop (1/(2*s^3))] with m a b
      refine finite_le hs hs1 a ?_
      rwa [div_le_iff₀ (by positivity), mul_comm] at b)
  have hs2 : s ≤ 1 := by
    by_contra h
    push Not at h
    have : 1 < s^2 := by nlinarith
    norm_num at hs1; linarith
  have hG0 : 0 ≤ gridC 1 1 (s^2) := gridC_nonneg 1 zero_le_one (by positivity)
  refine h5.trans ?_
  set G := gridC 1 1 (s^2)
  have h6 : (G + (8*s + 0))*(8000*(96*s + s^2)) ≤ 11*(8000*(97*s)) := by
    refine mul_le_mul (by linarith) ?_ (by positivity) (by norm_num)
    nlinarith
  linarith

/-- Constant of one step. -/
def cstep : ℝ := 8 + 8000*(97*11 + cweight + 1)

theorem cstep_pos : 0 < cstep := by have := cweight_pos; unfold cstep; positivity

theorem phi_three {r : ℝ} (hr : 1 ≤ r) : GridGeneral.phi r ≤ 3 := by
  have h1 := phi_le_two one_pos hr
  have h2 := phi_le (r := 1) one_pos
  norm_num at h2
  linarith

theorem phi_step {r : ℝ} (hr : 2^16 ≤ r) :
    GridGeneral.phi r ≤ GridGeneral.phi (2*r) + cstep/√r := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hr1 : 1 ≤ 2*r := by norm_num at hr; linarith
  have hsq : (√(1/(2*r)))^2 = 1/(2*r) := Real.sq_sqrt (by positivity)
  have h1 := coarse_le (s := √(1/(2*r))) (Real.sqrt_pos.2 (by positivity))
    (by rw [hsq]; exact one_div_le_one_div_of_le (by norm_num) (by linarith))
    (by rw [hsq]; exact phi_three hr1)
  rw [hsq, show 2*(1/(2*r)) = 1/r by field_simp] at h1
  have h2 : √(1/(2*r)) ≤ 1/√r := by
    rw [← Real.sqrt_one, ← Real.sqrt_div' _ hr0.le, Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_div_le_one_div_of_le hr0 (by linarith))
  have h3 := mul_le_mul_of_nonneg_left h2 cstep_pos.le
  rw [mul_one_div] at h3
  unfold GridGeneral.phi
  unfold cstep at h3 ⊢
  linarith

theorem phi_steps (J : ℕ) {r : ℝ} (hr : 2^16 ≤ r) :
    GridGeneral.phi r ≤ GridGeneral.phi (2^J*r) + 4*cstep/√r := by
  have hc := cstep_pos
  induction J generalizing r with
  | zero => rw [pow_zero, one_mul]; have : 0 ≤ 4*cstep/√r := by positivity
            linarith
  | succ J ih =>
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
    have h1 := phi_step hr
    have h2 := ih (r := 2*r) (by linarith)
    have e : 2^J*(2*r) = 2^(J+1)*r := by ring
    rw [e] at h2
    have h3 : 4*cstep/√(2*r) ≤ 3*cstep/√r := by
      have hq : 0 < √r := Real.sqrt_pos.2 hr0
      have h4 : 4/3*√r ≤ √(2*r) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt hr0.le]; linarith
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) hq]
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3*cstep by positivity)
      linarith
    have e2 : 4*cstep/√r = 3*cstep/√r + cstep/√r := by ring
    linarith

/-- φ comes close to its infimum at all large r. -/
theorem phi_large {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ r, R ≤ r → GridGeneral.phi r ≤ sharpC + ε := by
  obtain ⟨s, hs, h⟩ := phi_near (half_pos hε)
  have hp := GridGeneral.phi_nonneg hs
  set P := GridGeneral.phi s
  refine ⟨s * (2*P/ε + 1), fun r hr => ?_⟩
  have h1 : 2*P/ε + 1 ≤ r/s := by rw [le_div_iff₀ hs]; linarith
  have h0 : 0 ≤ 2*P/ε := by positivity
  have hk : 0 < ⌊r/s⌋₊ := Nat.floor_pos.2 (by linarith)
  have hk0 : (0:ℝ) < ⌊r/s⌋₊ := by exact_mod_cast hk
  have h2 : (⌊r/s⌋₊:ℝ)*s ≤ r := (le_div_iff₀ hs).1 (Nat.floor_le (by linarith))
  have h3 := Nat.lt_floor_add_one (r/s)
  have h4 := phi_finer (mul_pos hk0 hs) h2
  have h5 := phi_refine hs hk
  set k : ℝ := (⌊r/s⌋₊:ℝ)
  have h6 : r/(k*s) ≤ 1 + 1/k := by
    rw [div_lt_iff₀ hs] at h3
    rw [div_le_iff₀ (by positivity)]
    have e : (1 + 1/k)*(k*s) = (k+1)*s := by field_simp
    rw [e]; exact h3.le
  have h7 : 1/k*P ≤ ε/2 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hk0]
    have h8 : 2*P/ε ≤ k := by linarith
    rw [div_le_iff₀ hε] at h8
    linarith
  calc GridGeneral.phi r ≤ r/(k*s) * GridGeneral.phi (k*s) := h4
    _ ≤ (1 + 1/k) * P := by
      refine mul_le_mul h6 h5 (GridGeneral.phi_nonneg (by positivity)) (by positivity)
    _ ≤ _ := by linarith

/-- **The mesh excess is at most of the order 1/√r.** -/
theorem mesh_excess_upper :
    ∃ K : ℝ, ∀ r : ℝ, 1 ≤ r → GridGeneral.phi r - SharpRisk.sharpC ≤ K/√r := by
  have hc := cstep_pos
  refine ⟨4*cstep + 768, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hq : 0 < √r := Real.sqrt_pos.2 hr0
  have hC : 0 ≤ sharpC := SharpRisk.sharpC_nonneg
  rcases le_total (2^16) r with h | h
  · have h1 : GridGeneral.phi r ≤ sharpC + 4*cstep/√r := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨R, hR⟩ := phi_large hε
      obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt R (one_lt_two (α := ℝ))
      have h2 := hR (2^J*r) (hJ.le.trans (le_mul_of_one_le_right (by positivity) hr))
      have h3 := phi_steps J h
      linarith
    have h2 : (4*cstep + 768)/√r = 4*cstep/√r + 768/√r := add_div _ _ _
    have : 0 ≤ 768/√r := by positivity
    linarith
  · have h1 := phi_three hr
    have h2 : √r ≤ 256 := by
      rw [show (256:ℝ) = √(2^16) by
        rw [show (2:ℝ)^16 = 256^2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h
    rw [le_div_iff₀ hq]
    have h3 : (GridGeneral.phi r - sharpC)*√r ≤ 3*√r :=
      mul_le_mul_of_nonneg_right (by linarith) hq.le
    linarith

end OracleCount.MeshExcess
