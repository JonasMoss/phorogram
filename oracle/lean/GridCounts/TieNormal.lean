module
public import GridCounts.TieNormalShift
import Mathlib.Tactic

/-! # From length along a line to Gaussian probability

For oracle/notes/ratio-one-general.md, §5, Step 3a(c).
Transferring mass from one increment to the next varies just one
cumulative height. Average the opposite-translation estimate along
this direction and integrate the fiber lengths by Tonelli.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {m : Fin k → ℝ} {v : Fin k → ℝ≥0} {h D : ℝ}
  {i j : Fin k} {E : Set (Fin k → ℝ)}

private theorem average_opposite {F : ℝ → ℝ≥0∞} {P : ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (hm : Measurable F) (hF : (∫⁻ z, F z) ≤ ENNReal.ofReal D)
    (hp : ∀ z ∈ Icc (-r) r, P ≤ ENNReal.ofReal (exp 1) * (F z + F (-z))) :
    P ≤ ENNReal.ofReal (exp 1 * D / r) := by
  have h₁ := (setLIntegral_mono' (μ := volume) measurableSet_Icc hp).trans
    (setLIntegral_le_lintegral _ _)
  rw [setLIntegral_const, Real.volume_Icc, show r - -r = r*2 by ring,
    ENNReal.ofReal_mul hr.le, ← mul_assoc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left hm, lintegral_neg_eq_self, ← mul_two, ← mul_assoc] at h₁
  rw [ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_mul (exp_pos 1).le,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_ne_zero_iff.mpr hr))
      (.inl ENNReal.ofReal_ne_top)]
  rw [ENNReal.ofReal_ofNat] at h₁
  exact ((ENNReal.mul_le_mul_iff_left (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num)).mp h₁).trans (mul_le_mul_right hF _)

/-- The shifts can be in any direction whose quadratic cost is at most one
on the averaging interval. -/
theorem normalProduct_direction {r : ℝ} (hv : ∀ t, 0 < v t) (hr : 0 < r)
    (δ : ℝ → Fin k → ℝ) (hm : Measurable δ) (hn : ∀ z, δ (-z) = -δ z)
    (hc : ∀ z ∈ Icc (-r) r, ∑ t, (δ z t)^2 / (2*(v t:ℝ)) ≤ 1)
    (hE : MeasurableSet E)
    (hf : ∀ u : Fin k → ℝ, volume {z | u + δ z ∈ E} ≤ ENNReal.ofReal D) :
    normalProduct m v E ≤ ENNReal.ofReal (exp 1 * D / r) := by
  let S : Set (ℝ × (Fin k → ℝ)) := {p | p.2 + δ p.1 ∈ E}
  have hS : MeasurableSet S := hE.preimage (measurable_snd.add (hm.comp measurable_fst))
  let F := fun z => normalProduct m v (Prod.mk z ⁻¹' S)
  have hF : Measurable F := measurable_measure_prodMk_left hS
  have hint : (∫⁻ z, F z) ≤ ENNReal.ofReal D := by
    unfold F
    rw [← Measure.prod_apply hS, Measure.prod_apply_symm hS]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal D) hf).trans ?_
    simp
  refine average_opposite hr hF hint fun z hz => ?_
  change normalProduct m v E ≤ ENNReal.ofReal (exp 1) *
    (normalProduct m v {u | u + δ z ∈ E} + normalProduct m v {u | u + δ (-z) ∈ E})
  simp only [hn, ← sub_eq_add_neg]
  exact normalProduct_opposite m hv hE _ (hc z hz)

/-- Oppositely shifting any two increments of variances at least h.
The remaining variances need only be strictly positive. -/
theorem normalProduct_fiber (hv : ∀ t, 0 < v t) (hh : 0 < h)
    (hi : h ≤ (v i:ℝ)) (hj : h ≤ (v j:ℝ)) (hij : i ≠ j) (hE : MeasurableSet E)
    (hf : ∀ u : Fin k → ℝ, volume {z : ℝ |
      (fun t => u t + if t = i then z else if t = j then -z else 0) ∈ E} ≤ ENNReal.ofReal D) :
    normalProduct m v E ≤ ENNReal.ofReal (exp 1 * D / √h) := by
  let δ := fun (z : ℝ) (t : Fin k) => if t = i then z else if t = j then -z else 0
  have hm : Measurable δ := by
    refine measurable_pi_iff.mpr fun t => ?_
    unfold δ
    split_ifs <;> fun_prop
  have hn : ∀ z, δ (-z) = -δ z := by
    intro z
    ext t
    simp only [δ, Pi.neg_apply]
    split_ifs <;> simp
  refine normalProduct_direction hv (sqrt_pos.mpr hh) δ hm hn ?_ hE hf
  intro z hz
  have hz' : z^2 ≤ h := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hz) 2
    rwa [sq_abs,sq_sqrt hh.le] at h₁
  have he (t : Fin k) : (δ z t)^2 / (2*(v t:ℝ)) =
      (if t = i then z^2/(2*(v t:ℝ)) else 0) +
      (if t = j then z^2/(2*(v t:ℝ)) else 0) := by
    by_cases ht : t = i
    · simp [δ,ht,hij]
    · by_cases ht' : t = j <;> simp [δ,ht,ht',hij.symm]
  have hb (t : Fin k) (ht : h ≤ (v t:ℝ)) : z^2 / (2*(v t:ℝ)) ≤ 1/2 := by
    rw [div_le_iff₀ (mul_pos (by norm_num) (hh.trans_le ht))]
    linarith only [hz',ht]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  linarith only [hb i hi, hb j hj]

end OracleCount.GridCone
