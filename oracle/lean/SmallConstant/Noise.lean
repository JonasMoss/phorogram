module

public import SmallConstant.Levels
public import PhiFinite.ConstPlain
import Mathlib.Tactic

/-! # The noise of a nearly optimal partition

The noise of a partition is the integral of the square of its slope. If the mean cost per unit
length is close to C, then the noise is at least about 2C/3 (`noise_ge`). This is the scaling
argument of `SharpRisk.Shares`, for partitions given as finite sets and with an explicit error. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
@[expose] public section
noncomputable section
namespace OracleCount.SmallConstant
open SharpRisk SharpCount.Mesh PhiFinite

/-- The integral of the squared slope. -/
def noise (δ : ℝ) (W : ℕ → ℝ) (π : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ico 0 m, δ * Slp δ W π x ^ 2

variable {δ : ℝ} {m : ℕ} {π : (ℕ → ℝ) → Finset ℕ}

theorem noise_nonneg (hδ : 0 < δ) (W : ℕ → ℝ) (P : Finset ℕ) (m : ℕ) : 0 ≤ noise δ W P m :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem noise_le (hδ : 0 < δ) (W : ℕ → ℝ) (P : Finset ℕ) (m : ℕ) :
    noise δ W P m ≤ tot (cst δ W) P 0 m := energy_le hδ P 0 m

theorem noise_int (hδ : 0 < δ) (hm : ∀ P, MeasurableSet {g | π g = P})
    (hi : Integrable (fun g => tot (cst δ (path δ g)) (π g) 0 m) gaussLaw) :
    Integrable (fun g => noise δ (path δ g) (π g) m) gaussLaw := by
  refine hi.mono' (partition_measurable hm (f := fun P g => noise δ (path δ g) P m)
    fun P => ?_).aestronglyMeasurable (ae_of_all _ fun g => ?_)
  · refine Finset.measurable_fun_sum _ fun x _ => ?_
    have h1 (k : ℕ) := path_measurable δ k
    unfold Slp slp
    exact (((h1 _).sub (h1 _)).div_const _).pow_const 2 |>.const_mul _
  · rw [Real.norm_of_nonneg (noise_nonneg hδ _ _ _)]; exact noise_le hδ _ _ _

/-- The cost with the weight w on the bias. -/
def wcst (w δ : ℝ) (W : ℕ → ℝ) (i j _x : ℕ) : ℝ := δ * (slp δ W i j ^ 2 + w * (wid δ i j ^ 2 / 12))

theorem wcst_tot (w δ : ℝ) (W : ℕ → ℝ) (P : Finset ℕ) (m : ℕ) : tot (wcst w δ W) P 0 m =
    w * tot (cst δ W) P 0 m + (1-w) * noise δ W P m := by
  rw [tot_cst, noise, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [wcst, Slp]; ring

theorem weighted_le {r : ℝ} (hr : 0 < r) (hδ : 0 < δ) (g : ℕ → ℝ) {P : Finset ℕ} (h : Part P m) :
    opt (modelCost (√(r^3)) 1 δ g) m ≤
      r^3 * tot (cst δ (path δ g)) P 0 m + (1-r^3) * noise δ (path δ g) P m := by
  rw [← wcst_tot]
  refine le_trans ?_ (best_le_tot h.1 h.2.1 (Nat.zero_le m))
  rw [best_zero]
  refine opt_mono fun i j hij _ => le_of_eq ?_
  have h1 : (0:ℝ) < (j:ℝ) - i := sub_pos.2 (Nat.cast_lt.2 hij)
  have h2 : (√(r^3))^2 = r^3 := Real.sq_sqrt (by positivity)
  have h3 : stepOf (wcst (r^3) δ (path δ g)) i j =
      wid δ i j * (slp δ (path δ g) i j ^ 2 + r^3 * (wid δ i j ^ 2 / 12)) :=
    sum_const_cells hij.le _
  rw [h3, slp, path_sub δ g hij.le, modelCost, h2, wid, div_pow, mul_pow √δ, Real.sq_sqrt hδ.le]
  field_simp
  ring

/-- **The noise is at least 2C/3 per unit length**, up to ε, if the mean cost is at most C + x. -/
theorem noise_ge {ε : ℝ} (hε : 0 < ε) : ∃ x > 0, ∀ {δ : ℝ} {m : ℕ} {π : (ℕ → ℝ) → Finset ℕ},
    0 < δ → 0 < m → (∀ g, Part (π g) m) → (∀ P, MeasurableSet {g | π g = P}) →
    Integrable (fun g => tot (cst δ (path δ g)) (π g) 0 m) gaussLaw →
    ∫ g, tot (cst δ (path δ g)) (π g) 0 m ∂gaussLaw ≤ (sharpC + x) * (δ*m) →
      (2*sharpC/3 - ε) * (δ*m) ≤ ∫ g, noise δ (path δ g) (π g) m ∂gaussLaw := by
  have hcont : Tendsto (fun r : ℝ => sharpC * (r*(1+r)/(1+r+r^2))) (𝓝 1) (𝓝 (2*sharpC/3)) := by
    have : ContinuousAt (fun r : ℝ => sharpC * (r*(1+r)/(1+r+r^2))) 1 :=
      continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    have h1 := this.tendsto
    norm_num at h1
    convert h1 using 2; ring
  obtain ⟨r, h1, hr⟩ := (((hcont.mono_left nhdsWithin_le_nhds).eventually_const_lt
    (show 2*sharpC/3 - ε/2 < 2*sharpC/3 by linarith)).and
      (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
  have h0 : 0 < 1 - r^3 := by
    have := pow_lt_one₀ hr.1.le hr.2 three_ne_zero
    linarith
  refine ⟨ε/2*(1-r^3), by positivity, fun {δ m π} hδ hm hP hM hi hc => ?_⟩
  have hT : 0 < δ*m := mul_pos hδ (Nat.cast_pos.2 hm)
  have h2 := modelRisk_ge (Real.sqrt_nonneg (r^3)) zero_le_one hδ hm
  have h3 : (√(r^3) * 1)^(2/3:ℝ) = r := by
    rw [mul_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.1.le,
      ← Real.rpow_mul hr.1.le]
    norm_num
  have iN := noise_int hδ hM hi
  have h4 := integral_mono (modelOpt_integrable (√(r^3)) 1 δ m)
    ((hi.const_mul (r^3)).add (iN.const_mul (1-r^3))) fun g => weighted_le hr.1 hδ g (hP g)
  have h5 := integral_add (hi.const_mul (r^3)) (iN.const_mul (1-r^3))
  simp only [Pi.add_apply] at h4 h5
  rw [h5, integral_const_mul, integral_const_mul] at h4
  rw [h3, modelRisk] at h2
  have h6 : r^3 * ∫ g, tot (cst δ (path δ g)) (π g) 0 m ∂gaussLaw ≤
      r^3 * ((sharpC + ε/2*(1-r^3)) * (δ*m)) :=
    mul_le_mul_of_nonneg_left hc (pow_nonneg hr.1.le 3)
  have h7 : r^3 * (ε/2*(1-r^3)) ≤ ε/2*(1-r^3) :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  have h8 : (1-r^3) * (sharpC * (r*(1+r)/(1+r+r^2))) = r*sharpC - r^3*sharpC := by
    have : 1+r+r^2 ≠ 0 := by have := hr.1; positivity
    field_simp; ring
  have h9 := mul_le_mul_of_nonneg_left h1.le h0.le
  rw [h8] at h9
  refine le_of_mul_le_mul_left ?_ h0
  have h10 := mul_le_mul_of_nonneg_right (add_le_add h9 (neg_le_neg h7)) hT.le
  linarith

end OracleCount.SmallConstant
