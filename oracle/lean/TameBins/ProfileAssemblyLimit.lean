module

public import TameBins.ProfileLawInterface
public import SharpCount.Contents
import Mathlib.Tactic

/-!
# Section 7 of the contents law: the limit of the window integrals, and the shares

The integral over a window tends to `weight ρ p k / p`, by the substitution `s = w^(-p)`. If
finitely many counts are close to multiples of one number, the shares are close to the law in total
variation.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Assembly
open OracleCount (Bins sampleMass occupied sizeCount)

variable {p : ℝ}

/-- The integrand after the substitution `s = w^(-p)`. -/
theorem subst_eq (hp : 0 < p) (g : ℝ → ℝ) {w : ℝ} (hw : w ∈ Ioi (0 : ℝ)) :
    (|-p| * w ^ (-p - 1)) • (g (w ^ (-p)) * (w ^ (-p)) ^ (-(1 / p))) =
      p * (g (w ^ (-p)) * w ^ (-p)) := by
  have hw : 0 < w := hw
  rw [← Real.rpow_mul hw.le, show -p * -(1 / p) = 1 by field_simp, Real.rpow_one, abs_neg,
    abs_of_pos hp, Real.rpow_sub_one hw.ne', smul_eq_mul]
  field_simp

/-- **Substitution.** -/
theorem subst (hp : 0 < p) (g : ℝ → ℝ) :
    ∫ w in Ioi (0 : ℝ), g (w ^ (-p)) * w ^ (-p) =
      (∫ s in Ioi (0 : ℝ), g s * s ^ (-(1 / p))) / p := by
  rw [← integral_comp_rpow_Ioi (fun s => g s * s ^ (-(1 / p))) (neg_ne_zero.2 hp.ne'),
    setIntegral_congr_fun measurableSet_Ioi fun w hw => subst_eq hp g hw, integral_const_mul]
  field_simp

theorem subst_integrable (hp : 0 < p) {g : ℝ → ℝ}
    (h : IntegrableOn (fun s => g s * s ^ (-(1 / p))) (Ioi 0)) :
    IntegrableOn (fun w => g (w ^ (-p)) * w ^ (-p)) (Ioi 0) := by
  have h1 := (integrableOn_Ioi_comp_rpow_iff (fun s => g s * s ^ (-(1 / p)))
    (neg_ne_zero.2 hp.ne')).2 h
  have h2 := (integrableOn_congr_fun (fun w hw => subst_eq hp g hw) measurableSet_Ioi).1 h1
  refine (h2.const_mul p⁻¹).congr (.of_forall fun w => ?_)
  field_simp

/-- The windows exhaust the half line. -/
theorem window_lim {h : ℝ → ℝ} (hi : IntegrableOn h (Ioi 0)) :
    Tendsto (fun v : ℝ => ∫ w in 2 * v..1 / v, h w) (𝓝[>] 0) (𝓝 (∫ w in Ioi 0, h w)) := by
  have hc : AECover (volume.restrict (Ioi (0 : ℝ))) (𝓝[>] 0) fun v : ℝ => Ioc (2 * v) (1 / v) := by
    refine ⟨?_, fun _ => measurableSet_Ioc⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx : 0 < x := hx
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hx)),
      nhdsWithin_le_nhds (Iio_mem_nhds (inv_pos.2 hx))] with v h1 h2 h3
    have h1 : 0 < v := h1
    refine ⟨by linarith [show v < x / 2 from h2], ?_⟩
    rw [one_div]
    exact (le_inv_comm₀ hx h1).2 (le_of_lt h3)
  refine (hc.integral_tendsto_of_countably_generated hi).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by
    norm_num))] with v h1 h2
  have h1 : 0 < v := h1
  have h2 : v < 1 / 2 := h2
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 fun x hx =>
    (by have := hx.1; exact mem_Ioi.2 (by linarith)), intervalIntegral.integral_of_le]
  rw [le_div_iff₀ h1]; nlinarith

/-- **The limit of the window integrals.** -/
theorem window_weight (hp : 0 < p) {ρ : ℕ → ℝ → ℝ} {k : ℕ}
    (h : IntegrableOn (fun s => ρ k s * s ^ (-(1 / p))) (Ioi 0)) :
    Tendsto (fun v : ℝ => ∫ w in 2 * v..1 / v, ρ k (w ^ (-p)) * w ^ (-p)) (𝓝[>] 0)
      (𝓝 (weight ρ p k / p)) := by
  have h1 := window_lim (subst_integrable hp h)
  rwa [subst hp (ρ k)] at h1

/-- One share, from the two counts. -/
theorem share_close {x y w w₀ A δ : ℝ} (hA : 0 < A) (hw₀ : 0 < w₀) (hw : 0 ≤ w) (hw1 : w ≤ w₀)
    (hδ : 2 * δ ≤ w₀) (hy : |y - w₀ * A| ≤ δ * A) (hx : |x - w * A| ≤ δ * A) :
    |x / y - w / w₀| ≤ 4 * δ / w₀ := by
  have h1 := abs_le.1 hy
  have hy0 : w₀ / 2 * A ≤ y := by nlinarith
  have hy1 : 0 < y := lt_of_lt_of_le (by positivity) hy0
  have e : x / y - w / w₀ = ((x - w * A) - w / w₀ * (y - w₀ * A)) / y := by field_simp; ring
  have h2 : |w / w₀ * (y - w₀ * A)| ≤ δ * A := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hw₀).2 hw1)).trans hy
  have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hy) hA
  rw [e, abs_div, abs_of_pos hy1, div_le_div_iff₀ hy1 hw₀]
  have h3 : |x - w * A - w / w₀ * (y - w₀ * A)| ≤ 2 * δ * A := by
    linarith [abs_sub (x - w * A) (w / w₀ * (y - w₀ * A))]
  nlinarith [mul_le_mul_of_nonneg_right h3 hw₀.le, mul_le_mul_of_nonneg_left hy0 hδ0]

/-- All occupied bins, as a sum over the sizes. -/
theorem occupied_sum {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ) (B : Bins) (hB : 0 < occupied X B) :
    (occupied X B : ℝ) = ∑ k ∈ Finset.range n, (sizeCount X B (k + 1) : ℝ) := by
  have h1 := (OracleCount.SharpCount.hasSum_shares hn X B hB).tsum_eq
  rw [tsum_eq_sum (s := Finset.range n), ← Finset.sum_div, div_eq_one_iff_eq] at h1
  · exact h1.symm
  · exact_mod_cast hB.ne'
  · intro k hk
    have h2 : sizeCount X B (k + 1) = 0 := by
      rw [sizeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ h
      have h3 : (n : ℝ) * sampleMass X e.1 e.2 ≤ n := by
        rw [OracleCount.sampleMass_card, mul_div_cancel₀ _ (by positivity)]
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      rw [h] at h3
      have : k + 1 ≤ n := by exact_mod_cast h3
      exact hk (Finset.mem_range.2 this)
    rw [h2]; simp

/-- **The shares.** If the number of bins and `K` of the counts are close to multiples of `A`, the
shares are close to the law, summed over all sizes. -/
theorem shares_law {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ} {B : Bins} (hB : 0 < occupied X B)
    {W : ℕ → ℝ} {A δ ε : ℝ} {K : ℕ} (hA : 0 < A) (hW0 : 0 < W 0) (hW : ∀ k, 0 ≤ W (k + 1) / W 0)
    (hs : HasSum (fun k => W (k + 1) / W 0) 1)
    (hK : 1 - ε / 4 ≤ ∑ k ∈ Finset.range K, W (k + 1) / W 0) (hδ : 2 * δ ≤ W 0)
    (hδK : K * (4 * δ / W 0) ≤ ε / 4) (h0 : |(occupied X B : ℝ) - W 0 * A| ≤ δ * A)
    (h : ∀ k < K, |(sizeCount X B (k + 1) : ℝ) - W (k + 1) * A| ≤ δ * A) :
    ∑' k, |(sizeCount X B (k + 1) : ℝ) / occupied X B - W (k + 1) / W 0| ≤ ε := by
  refine (OracleCount.SharpCount.scheffe hW (fun k => by positivity) hs
    (OracleCount.SharpCount.hasSum_shares hn X B hB) hK ?_).2.trans_eq (by ring)
  refine (Finset.sum_le_card_nsmul _ _ _ fun k hk => share_close hA hW0 ?_ ?_ hδ h0
    (h k (Finset.mem_range.1 hk))).trans ?_
  · have := mul_nonneg (hW k) hW0.le
    rwa [div_mul_cancel₀ _ hW0.ne'] at this
  · exact (div_le_one hW0).1 (le_hasSum hs k fun j _ => hW j)
  · rwa [Finset.card_range, nsmul_eq_mul]

end TameBins.Profile.Assembly
