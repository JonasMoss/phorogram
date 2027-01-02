module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Tactic

/-! # Common noise against separate noise

Take a Gaussian vector. Add one common Gaussian term to coordinates i and j, or add two independent
ones of the same variance. The common term makes it more likely that all coordinates are positive. -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped Topology NNReal ENNReal InnerProductSpace RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : Matrix ι ι ℝ}

/-- The centred Gaussian law with covariance matrix S. -/
abbrev gam (S : Matrix ι ι ℝ) : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 S

/-- All coordinates are positive. -/
def pos (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) := {x | ∀ k, 0 < x k}

omit [DecidableEq ι] in
theorem pos_meas : MeasurableSet (pos ι) := by
  have : pos ι = ⋂ k, {x | 0 < x k} := by ext; simp [pos]
  rw [this]
  exact MeasurableSet.iInter fun k => measurableSet_lt measurable_const (by fun_prop)

theorem gam_add (hS : S.PosSemidef) (hT : T.PosSemidef) :
    gam (S+T) = ((gam S).prod (gam T)).map fun p => p.1 + p.2 := by
  refine Measure.ext_of_charFun ?_
  rw [charFun_map_add_prod_eq_mul]
  ext x
  rw [Pi.mul_apply, charFun_multivariateGaussian hS, charFun_multivariateGaussian hT,
    charFun_multivariateGaussian (hS.add hT), ← Complex.exp_add]
  congr 1
  rw [Matrix.add_mulVec, dotProduct_add]
  push_cast; simp; ring

omit [Fintype ι] [DecidableEq ι] in
theorem rank_pos (v : ι → ℝ) : (vecMulVec v v).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star (R := ℝ) v

theorem gam_rank (v : ι → ℝ) :
    gam (vecMulVec v v) = (gaussianReal 0 1).map fun ξ : ℝ => ξ • (toLp 2 v : EuclideanSpace ℝ ι) := by
  refine Measure.ext_of_charFun ?_
  ext x
  rw [charFun_multivariateGaussian (rank_pos v), charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  have h : ∀ ξ : ℝ, Complex.exp (⟪ξ • (toLp 2 v : EuclideanSpace ℝ ι), x⟫ * Complex.I) =
      Complex.exp (((v ⬝ᵥ x.ofLp : ℝ) : ℂ) * ξ * Complex.I) := fun ξ => by
    rw [inner_smul_left]
    congr 2
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  simp_rw [h]
  rw [← charFun_apply_real, charFun_gaussianReal]
  congr 1
  rw [vecMulVec_mulVec]
  simp [dotProduct_smul, dotProduct_comm x.ofLp v]
  ring

private theorem nested (x y a : ℝ) (_ha : 0 ≤ a) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ {ξ | 0 < x + ξ*a} * μ {ξ | 0 < y + ξ*a} ≤ μ {ξ | 0 < x + ξ*a ∧ 0 < y + ξ*a} := by
  rcases le_total x y with h | h
  · calc _ ≤ μ {ξ | 0 < x + ξ*a} * 1 := by gcongr; exact prob_le_one
      _ ≤ _ := by
        rw [mul_one]
        exact measure_mono fun ξ hξ => ⟨hξ, lt_of_lt_of_le hξ (by gcongr)⟩
  · calc _ ≤ 1 * μ {ξ | 0 < y + ξ*a} := by gcongr; exact prob_le_one
      _ ≤ _ := by
        rw [one_mul]
        exact measure_mono fun ξ hξ => ⟨lt_of_lt_of_le hξ (by gcongr), hξ⟩

/-- **The elementary move.** -/
theorem common_noise (hS : S.PosSemidef) {i j : ι} (hij : i ≠ j) {a : ℝ} (ha : 0 ≤ a) :
    gam (S + (vecMulVec (Pi.single i a) (Pi.single i a) + vecMulVec (Pi.single j a) (Pi.single j a)))
        (pos ι) ≤
      gam (S + vecMulVec (Pi.single i a + Pi.single j a) (Pi.single i a + Pi.single j a)) (pos ι) := by
  have hm : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => p.1 + p.2 := by fun_prop
  rw [gam_add hS ((rank_pos _).add (rank_pos _)), gam_add hS (rank_pos _),
    gam_add (rank_pos _) (rank_pos _), Measure.map_apply hm pos_meas,
    Measure.map_apply hm pos_meas, Measure.prod_apply (hm pos_meas),
    Measure.prod_apply (hm pos_meas), gam_rank, gam_rank, gam_rank]
  refine lintegral_mono fun x => ?_
  have h1 (x : EuclideanSpace ℝ ι) : MeasurableSet (Prod.mk x ⁻¹'
      ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => p.1 + p.2) ⁻¹' pos ι)) :=
    measurable_prodMk_left (hm pos_meas)
  have hs (v : ι → ℝ) : Measurable fun ξ : ℝ => ξ • (toLp 2 v : EuclideanSpace ℝ ι) := by fun_prop
  rw [Measure.map_prod_map _ _ (hs _) (hs _), Measure.map_map hm ((hs _).prodMap (hs _)),
    Measure.map_apply (hm.comp ((hs _).prodMap (hs _))) (h1 x), Measure.map_apply (hs _) (h1 x)]
  by_cases hC : ∀ k, k ≠ i → k ≠ j → 0 < x k
  · calc _ ≤ ((gaussianReal 0 1).prod (gaussianReal 0 1))
          ({ξ | 0 < x i + ξ*a} ×ˢ {ξ | 0 < x j + ξ*a}) := by
          refine measure_mono fun p hp => ?_
          have hi : (0:ℝ) < _ := hp i
          have hj : (0:ℝ) < _ := hp j
          simp [hij, hij.symm] at hi hj
          exact ⟨hi, hj⟩
      _ ≤ _ := by
          rw [Measure.prod_prod]
          refine (nested _ _ a ha _).trans (measure_mono fun ξ hξ k => ?_)
          change (0:ℝ) < _
          by_cases hi : k = i
          · subst hi; simpa [Pi.single_apply, hij] using hξ.1
          · by_cases hj : k = j
            · subst hj; simpa [Pi.single_apply, hi] using hξ.2
            · simpa [Pi.single_apply, hi, hj] using hC k hi hj
  · push Not at hC
    obtain ⟨k, hi, hj, hk⟩ := hC
    refine (measure_mono_null (fun p hp => ?_) measure_empty).trans_le zero_le
    have h : (0:ℝ) < _ := hp k
    simp [hi, hj] at h
    exact absurd h (not_lt.2 hk)

end OracleCount.BrownianRange
