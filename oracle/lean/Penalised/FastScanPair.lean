module
public import Penalised.FastScanCovariance
public import Penalised.FastScanSquareLaw
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-! A simultaneous tail estimate for a pair of grid intervals.
The bound gains an exponential in the distance of the two endpoint
pairs, measured in units u⁻². Opposite signs need no separation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCovariance
open MeasureTheory ProbabilityTheory Real OracleCount.Penalised.Local
open scoped NNReal

variable {a b c d p q u M δ : ℝ}

theorem standard (ha : 0 ≤ a) (hab : a < b) : HasLaw (Z a b) (gaussianReal 0 1) wiener := by
  refine (ScanSquare.core_law_path (sub_pos.mpr hab) ha).congr (Filter.Eventually.of_forall
    fun W => ?_)
  simp [Z,ScanSquare.core,inv_mul_eq_div]

theorem nonnegative (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a < b) (hcd : c < d) :
    0 ≤ cov[Z a b,Z c d;wiener] := by
  rw [covariance ha (ha.trans hab.le) hc (hc.trans hcd.le)]
  apply div_nonneg _ (by positivity)
  rcases le_total a c with h | h
  · rw [min_eq_left (h.trans hcd.le),min_eq_left h]
    linarith [min_le_min (le_refl b) hcd.le]
  rw [min_eq_right (h.trans hab.le),min_eq_right h]
  linarith [min_le_min hab.le (le_refl d)]

private theorem combination (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (p q : ℝ) :
    HasGaussianLaw ((fun W => p * Z a b W) + (fun W => q * Z c d W)) wiener := by
  let X := fun _ : Unit => (fun W => p * Z a b W) + (fun W => q * Z c d W)
  suffices h : IsGaussianProcess X wiener from h.hasGaussianLaw_eval ()
  apply wiener_brownian.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess
  intro _
  let A : ℝ≥0 := ⟨a,ha⟩
  let B : ℝ≥0 := ⟨b,hb⟩
  let C : ℝ≥0 := ⟨c,hc⟩
  let D : ℝ≥0 := ⟨d,hd⟩
  refine ⟨{A,B,C,D}, { toFun x :=
    p * ((√(b-a))⁻¹ * (x ⟨B,by simp⟩ - x ⟨A,by simp⟩)) +
    q * ((√(d-c))⁻¹ * (x ⟨D,by simp⟩ - x ⟨C,by simp⟩))
                       map_add' x y := by simp; ring
                       map_smul' k x := by simp; ring },?_⟩
  intro W
  rfl

private theorem variance_Z (ha : 0 ≤ a) (hab : a < b) :
    Var[Z a b; wiener] = 1 := by
  rw [← covariance_self (standard ha hab).aemeasurable,overlap ha ha hab.le hab.le]
  simp only [sub_self,abs_zero,add_zero,sub_zero,
    mul_self_sqrt (sub_nonneg.mpr hab.le)]
  have h := sub_pos.mpr hab
  field_simp
  ring

theorem pair_bound (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a < b) (hcd : c < d)
    (hp : p^2 = 1) (hq : q^2 = 1) (hu : 0 < u) (e : ℝ)
    (hδ : p*q*cov[Z a b,Z c d;wiener] ≤ 1 - δ) :
    wiener.real {W | u-e ≤ p * Z a b W ∧ u-e ≤ q * Z c d W} ≤
      exp (-(u^2)/2 + u*e - δ*u^2/4) := by
  let X := fun W => p * Z a b W
  let Y := fun W => q * Z c d W
  have hX := standard ha hab
  have hY := standard hc hcd
  have h₁ : MemLp X 2 wiener := (hX.hasGaussianLaw.memLp_two).const_mul p
  have h₂ : MemLp Y 2 wiener := (hY.hasGaussianLaw.memLp_two).const_mul q
  have hg : HasGaussianLaw (X+Y) wiener :=
    combination ha (ha.trans hab.le) hc (hc.trans hcd.le) p q
  have hm : (∫ W, (X+Y) W ∂wiener) = 0 := by
    simp only [Pi.add_apply]
    rw [integral_add (h₁.integrable (by norm_num)) (h₂.integrable (by norm_num))]
    unfold X Y
    rw [integral_const_mul, integral_const_mul, hX.integral_eq, hY.integral_eq,
      integral_id_gaussianReal]
    ring
  have hv : Var[X+Y;wiener] ≤ 4-2*δ := by
    rw [variance_add h₁ h₂]
    unfold X Y
    rw [variance_const_mul,variance_const_mul,variance_Z ha hab,variance_Z hc hcd,
      covariance_const_mul_left,covariance_const_mul_right,hp,hq]
    linarith
  have hl : HasLaw (X+Y) (gaussianReal 0 Var[X+Y;wiener].toNNReal) wiener := by
    refine ⟨hg.aemeasurable,?_⟩
    rw [hg.map_eq_gaussianReal,hm]
  have hi : Integrable (fun W => exp (u/2 * (X+Y) W)) wiener := by
    rw [← mgf_pos_iff,mgf_gaussianReal hl]
    exact exp_pos _
  refine (measureReal_mono (μ := wiener) ?_).trans
    ((measure_ge_le_exp_mul_mgf (2*(u-e)) (by positivity) hi).trans ?_)
  · intro W h
    exact (two_mul (u-e)).le.trans (add_le_add h.1 h.2)
  rw [mgf_gaussianReal hl,Real.coe_toNNReal _ (variance_nonneg _ _),← exp_add]
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right hv (sq_nonneg u)]


/-- Either physical separation or opposite signs supplies the variance gap. -/
theorem separated_pair (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a < b) (hcd : c < d)
    (hp : p^2 = 1) (hq : q^2 = 1) (hu : 0 < u)
    (hm : b-a ≤ M) (hn : d-c ≤ M) (hδ : δ ≤ 1)
    (hsep : p*q ≤ 0 ∨ 4*M*δ ≤ |c-a| + |d-b|) :
    wiener.real {W | u-4/u ≤ p * Z a b W ∧ u-4/u ≤ q * Z c d W} ≤
      exp (-(u^2)/2 + 4 - δ*u^2/4) := by
  refine (pair_bound ha hc hab hcd hp hq hu (4/u) (δ := δ) ?_).trans_eq ?_
  · have h := nonnegative ha hc hab hcd
    rcases hsep with hs|hs
    · exact (mul_nonpos_of_nonpos_of_nonneg hs h).trans (sub_nonneg.mpr hδ)
    have hM : 0 < M := by linarith
    have hd : δ ≤ (|c-a| + |d-b|)/(4*M) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have ht := (le_min hδ hd).trans (separation ha hc hab hcd hm hn)
    have hu' : p*q ≤ 1 := by nlinarith [sq_nonneg (p-q)]
    linarith [mul_le_mul_of_nonneg_right hu' h]
  rw [mul_div_cancel₀ _ hu.ne']

end OracleCount.Penalised.Extreme.Fast.ScanCovariance
