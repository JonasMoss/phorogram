module

public import HaarRisk.KnotOsc

/-! From a mean lower bound to an exponentially small expected shortfall.
See oracle/notes/knot-stein.md, "Uniformity over the trees". -/
noncomputable section
@[expose] public section
namespace OracleCount.Knot
open MeasureTheory Real RegularSecond.Maxima Set

variable {ι : Type} [Fintype ι]

/-- X is the difference of the two maxima divided by the length. U
controls the exceptional upper tail of the fitted noise. -/
theorem shortfall {X U : (ι → ℝ) → ℝ} {L v a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hL : 1 ≤ L) (hbig : 24000 ≤ a*L)
    (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hX : Integrable X (law ι)) (hU : Integrable U (law ι))
    (hc : Continuous X) (hc' : Continuous U)
    (hx : v ≤ ∫ z, X z ∂law ι) (hu : (∫ z, U z ∂law ι) ≤ 2*exp (-L))
    (hn : ∀ z, 0 ≤ U z)
    (hb : ∀ z, -1 ≤ X z ∧ X z ≤ 5000 + 4 * U z)
    (hosc : ∀ x z, U x ≤ 1 → U z ≤ 1 → nrm (z-x)^2 ≤ (a/10000)^2 * L → X x - X z ≤ a) :
    ∃ V : (ι → ℝ) → ℝ, Integrable V (law ι) ∧ (∀ z, 0 ≤ V z) ∧
      (∫ z, V z ∂law ι) ≤ (30000/a)*exp (-((a/10000)^2/5)*L) ∧
      ∀ z, v - 2*a - V z ≤ X z := by
  classical
  let A := {z | U z ≤ 1 ∧ v - a ≤ X z}
  let B := {z | U z ≤ 1 ∧ X z < v - 2*a}
  have hA : MeasurableSet A := (measurableSet_le hc'.measurable measurable_const).inter
    (measurableSet_le measurable_const hc.measurable)
  have hB : MeasurableSet B := (measurableSet_le hc'.measurable measurable_const).inter
    (measurableSet_lt hc.measurable measurable_const)
  let one := fun _ : ι → ℝ => (1:ℝ)
  have hi := (integrable_const (μ := law ι) (1:ℝ)).indicator hA
  have hj := (integrable_const (μ := law ι) (1:ℝ)).indicator hB
  have he : a/12000 ≤ (law ι).real A := by
    have h : ∀ z, X z ≤ (v-a) + 6000 * (A.indicator one z + U z) := by
      intro z
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]
        unfold one
        linarith [(hb z).2, hn z]
      rw [indicator_of_notMem hz]
      simp only [A, mem_ofPred_eq, not_and] at hz
      rcases le_or_gt (U z) 1 with h|h
      · linarith [hz h, hn z]
      linarith [(hb z).2]
    have hg := hx.trans (integral_mono hX
      ((integrable_const _).fun_add ((hi.fun_add hU).const_mul 6000)) h)
    rw [integral_add (integrable_const _) ((hi.fun_add hU).const_mul 6000), integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_add hi hU, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one] at hg
    have he' : 24000 * exp (-L) ≤ a := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      exact hbig.trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp L]) ha.le)
    linarith
  let c := (a/10000)^2/5
  have hL' : 0 < L := by linarith
  have hf : (law ι).real B * (a/12000) ≤ exp (-c*L) := by
    let r := a/10000 * √L
    have hr : 0 < r := by unfold r; positivity
    have hdist : B ⊆ {z | ∀ x ∈ A, r ≤ nrm (z-x)} := by
      intro z hz x hx
      by_contra! ht
      have hh : nrm (z-x)^2 ≤ (a/10000)^2 * L := by
        have hm := pow_le_pow_left₀ (nrm_nonneg _) ht.le 2
        rwa [show r^2 = (a/10000)^2 * L by unfold r; rw [mul_pow, sq_sqrt hL'.le]] at hm
      linarith [hosc x z hx.1 hz.1 hh, hx.2, hz.2]
    have h := enlarge_coord hA hr
    have heq : -(r^2/5) = -c*L := by unfold c r; rw [mul_pow, sq_sqrt hL'.le]; ring
    rw [heq] at h
    exact (mul_le_mul (measureReal_mono hdist) he (by positivity) measureReal_nonneg).trans h
  refine ⟨fun z => 2*(B.indicator one z + U z), (hj.fun_add hU).const_mul _, ?_, ?_, ?_⟩
  · intro z
    exact mul_nonneg (by norm_num) (add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (hn z))
  · unfold one
    rw [integral_const_mul, integral_add hj hU, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
    have hce : c ≤ 1 := by unfold c; nlinarith
    have hu' : (∫ z, U z ∂law ι) ≤ 2*exp (-c*L) :=
      hu.trans (by gcongr; nlinarith)
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [hf, mul_le_mul_of_nonneg_left hu' ha.le,
      mul_le_mul_of_nonneg_right ha' (exp_pos (-c*L)).le, exp_pos (-c*L)]
  intro z
  dsimp only
  by_cases hz : z ∈ B
  · rw [indicator_of_mem hz]
    unfold one
    linarith [hn z, (hb z).1]
  rw [indicator_of_notMem hz]
  simp only [B, mem_ofPred_eq, not_and, not_lt] at hz
  rcases le_or_gt (U z) 1 with h|h
  · linarith [hz h, hn z]
  linarith [(hb z).1]

end OracleCount.Knot
