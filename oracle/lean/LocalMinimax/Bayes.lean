import GeneralPilot.Basic
import NoUniform.Ratio
import Mathlib.Tactic

/-! # A lower bound for the summed risk of finitely many densities

`bayes_bound`: let p k be finitely many bounded densities on [0,1] and let the statistic T of a sample
of size n estimate the number a k when p k is true. For every antisymmetric matrix K the risks add up to at
least 2 ∑ a k K k j A k j - ∑ K k j K k l A j l. Here A k j is the affinity ∫ √(p k) √(p j) to the
power n. The proof is one completed square for each k. No limit and no normal approximation is used. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OracleCount.LocalMinimax
open NoUniform GeneralPilot

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℝ → ℝ} {K : ι → ι → ℝ} {C : ℝ}

/-- The uniform law on [0,1]. -/
abbrev unif : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp⟩

/-- The affinity ∫ √p √q of two densities on [0,1]. -/
def affinity (p q : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, √(p x) * √(q x)

/-- The bound for the summed risk. It depends on the affinities A and the targets a. -/
def bound (K A : ι → ι → ℝ) (a : ι → ℝ) : ℝ :=
  ∑ k, (2 * a k * ∑ j, K k j * A k j) - ∑ k, ∑ j, ∑ l, K k j * K k l * A j l

theorem square_bound (hK : ∀ k j, K k j = - K j k) (r a : ι → ℝ) (t : ℝ) :
    bound K (fun k j => r k * r j) a ≤ ∑ k, r k ^ 2 * (t - a k) ^ 2 := by
  have h0 : ∑ k, r k * ∑ j, K k j * r j = 0 := by
    have h1 : ∑ k, r k * ∑ j, K k j * r j = -∑ k, r k * ∑ j, K k j * r j := by
      conv_lhs => simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hK j k]; ring
    linarith
  have h2 : bound K (fun k j => r k * r j) a =
      ∑ k, (2 * a k * (r k * ∑ j, K k j * r j) - (∑ j, K k j * r j) ^ 2) := by
    rw [bound, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · rw [Finset.mul_sum (s := Finset.univ) (a := r k)]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    · rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have h3 : ∑ k, 2 * t * (r k * ∑ j, K k j * r j) = 0 := by rw [← Finset.mul_sum, h0, mul_zero]
  rw [h2, ← sub_zero (∑ k, (_ - _)), ← h3, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  nlinarith [sq_nonneg (r k * (t - a k) + ∑ j, K k j * r j)]

theorem ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : Integrable g μ) : ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  calc _ ≤ ENNReal.ofReal (∫ x, max (g x) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono hg hg.pos_part fun x => le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hg.pos_part (ae_of_all _ fun x => le_max_right _ _)
    _ = _ := by simp

theorem bayes_bound (hm : ∀ k, Measurable (p k)) (h0 : ∀ k x, 0 ≤ p k x) (hC : ∀ k x, p k x ≤ C)
    (hK : ∀ k j, K k j = - K j k) (a : ι → ℝ) {T : (Fin n → ℝ) → ℝ} (hT : Measurable T) :
    ENNReal.ofReal (bound K (fun k j => affinity (p k) (p j) ^ n) a) ≤
      ∑ k, ∫⁻ X, ENNReal.ofReal ((T X - a k) ^ 2) ∂sampleLaw (p k) n := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ => unif
  let r (k : ι) (X : Fin n → ℝ) : ℝ := dens (fun x => √(p k x)) X
  have hrm (k : ι) : Measurable (r k) := dens_meas (hm k).sqrt
  have hsq (k : ι) (X : Fin n → ℝ) : r k X ^ 2 = dens (p k) X := by
    simp only [r, dens, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (h0 k _)
  have hrr (k j : ι) : (fun X => r k X * r j X) = dens (n := n) fun x => √(p k x) * √(p j x) := by
    funext X; simp only [r, dens, Finset.prod_mul_distrib]
  have hbd (k j : ι) (x : ℝ) : √(p k x) * √(p j x) ≤ C := by
    have hC0 : 0 ≤ C := (h0 k x).trans (hC k x)
    calc _ ≤ √C * √C := mul_le_mul (Real.sqrt_le_sqrt (hC k x)) (Real.sqrt_le_sqrt (hC j x))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = C := Real.mul_self_sqrt hC0
  have hi (k j : ι) : Integrable (fun X => r k X * r j X) μ := by
    rw [hrr]
    exact dens_int ((hm k).sqrt.mul (hm j).sqrt)
      (fun x => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hbd k j)
  have hA (k j : ι) : ∫ X, r k X * r j X ∂μ = affinity (p k) (p j) ^ n := by
    rw [hrr, dens_integral, affinity, intervalIntegral.integral_of_le zero_le_one]
  have hrow (k j : ι) : Integrable (fun X => K k j * (r k X * r j X)) μ := (hi k j).const_mul _
  have i1 : Integrable (fun X => ∑ k, (2 * a k * ∑ j, K k j * (r k X * r j X))) μ :=
    integrable_finsetSum _ fun k _ => (integrable_finsetSum _ fun j _ => hrow k j).const_mul _
  have i2 : Integrable (fun X => ∑ k, ∑ j, ∑ l, K k j * K k l * (r j X * r l X)) μ :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun l _ => (hi j l).const_mul _
  have hint : ∫ X, bound K (fun k j => r k X * r j X) a ∂μ =
      bound K (fun k j => affinity (p k) (p j) ^ n) a := by
    simp only [bound]
    rw [integral_sub i1 i2, integral_finsetSum _ fun k _ =>
      (integrable_finsetSum _ fun j _ => hrow k j).const_mul _,
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun l _ => (hi j l).const_mul _]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_finsetSum _ fun j _ => hrow k j]
      simp only [integral_const_mul, hA]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hi j l).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun l _ => (hi j l).const_mul _]
      simp only [integral_const_mul, hA]
  have hlaw (k : ι) : ∫⁻ X, ENNReal.ofReal ((T X - a k) ^ 2) ∂sampleLaw (p k) n =
      ∫⁻ X, ENNReal.ofReal (r k X ^ 2 * (T X - a k) ^ 2) ∂μ := by
    have e : sampleLaw (p k) n = μ.withDensity fun X => ENNReal.ofReal (dens (p k) X) :=
      iid_density (μ := unif) (hm k) (h0 k) (hC k)
    rw [e, lintegral_withDensity_eq_lintegral_mul _ (dens_meas (hm k)).ennreal_ofReal
      ((hT.sub_const _).pow_const 2).ennreal_ofReal]
    refine lintegral_congr fun X => ?_
    simp only [Pi.mul_apply]
    rw [hsq, ENNReal.ofReal_mul (dens_nonneg (h0 k) X)]
  have hmk (k : ι) : Measurable fun X => ENNReal.ofReal (r k X ^ 2 * (T X - a k) ^ 2) :=
    (((hrm k).pow_const 2).mul ((hT.sub_const _).pow_const 2)).ennreal_ofReal
  simp only [hlaw]
  rw [← lintegral_finsetSum _ fun k _ => hmk k, ← hint]
  refine (ofReal_integral_le (i1.sub i2)).trans (lintegral_mono fun X => ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  exact ENNReal.ofReal_le_ofReal (square_bound hK _ a (T X))

/-- A shift of the targets does not matter, and a common factor of the targets can be taken out. -/
theorem bound_scale {A : ι → ι → ℝ} (hK : ∀ k j, K k j = - K j k) (hA : ∀ k j, A k j = A j k)
    (a : ι → ℝ) (y V : ℝ) :
    bound (fun k j => V * K k j) A (fun k => y + V * a k) = V ^ 2 * bound K A a := by
  have h0 : ∑ k, ∑ j, K k j * A k j = 0 := by
    have h1 : ∑ k, ∑ j, K k j * A k j = -∑ k, ∑ j, K k j * A k j := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
        rw [hK j k, hA j k]; ring
    linarith
  have h2 : ∑ k, (2 * (y + V * a k) * ∑ j, V * K k j * A k j) =
      2 * y * V * ∑ k, ∑ j, K k j * A k j + V ^ 2 * ∑ k, (2 * a k * ∑ j, K k j * A k j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show ∑ j, V * K k j * A k j = V * ∑ j, K k j * A k j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  have h3 : ∑ k, ∑ j, ∑ l, V * K k j * (V * K k l) * A j l =
      V ^ 2 * ∑ k, ∑ j, ∑ l, K k j * K k l * A j l := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  rw [bound, h2, h3, h0, bound]; ring

end OracleCount.LocalMinimax
