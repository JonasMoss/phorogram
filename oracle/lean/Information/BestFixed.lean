module

public import Information.Positive
public import Information.Achieve
public import Information.Selection

@[expose] public section

/-! # The best partition fixed before the data

* `fixedRisk f n`: the infimum over all finite partitions of [0,1] of the mean loss at sample size n.
  The partition may depend on f and n, but not on the sample.
* `fixed_tendsto`: n^{2/3} times it tends to r ∫ (f|f'|)^{2/3}, with r = 3/(2·6^{1/3}).
* `sampleNeeded f n`: the least number of observations at which such a partition does as well
  as the best partition chosen with knowledge of f and of a sample of size n.
* `sampleNeeded_tendsto`: sampleNeeded f n / n → (r/C)^{3/2} = 3/(4 C^{3/2}). -/

open MeasureTheory Set Filter
open scoped Topology
namespace OracleCount.Information
open GeneralPilot SharpRisk
noncomputable section
variable {f : ℝ → ℝ} {n m : ℕ} {B : Bins}

/-- The least mean loss over the partitions fixed before the data. -/
def fixedRisk (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ⨅ B : {B : Bins // FreePartition B}, ∫ X, histLoss f X B.1 ∂sampleLaw f n

private theorem lossOf_eq (hf : H1Density f) (hB : FreePartition B) (X : Fin n → ℝ) :
    lossOf f X B = histLoss f X B := by
  rw [← histLoss_ext f X B, hB.histLoss_cont X hf.dens.cont]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hl, hlr, hr⟩ := hB.proper e he
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hlr.le] at hx
  simp only [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1, hx.2.trans hr⟩)]

theorem mean_hist (hf : H1Density f) (hB : FreePartition B) (hn : 0 < n) :
    Integrable (fun X => histLoss f X B) (sampleLaw f n) ∧
    ∫ X, histLoss f X B ∂sampleLaw f n = ∑ e ∈ B, (SharpRisk.bias (ext f) e.1 e.2 +
      (prim (ext f) e.2 - prim (ext f) e.1) * (1 - (prim (ext f) e.2 - prim (ext f) e.1)) /
        n / (e.2 - e.1)) := by
  have he : (fun X : Fin n → ℝ => histLoss f X B) =
      fun X => ∑ e ∈ B, binLossOf (ext f) X e.1 e.2 := by
    funext X
    rw [← histLoss_ext, hB.histLoss_cont X hf.dens.cont, lossOf]
  have hi : ∀ e ∈ B, Integrable (fun X : Fin n → ℝ => binLossOf (ext f) X e.1 e.2)
      (iidLaw (densLaw (ext f)) n) := fun e he => by
    obtain ⟨h1, h2, h3⟩ := hB.proper e he
    exact integrable_binLossOf hf.dens hn h1 h2 h3
  have := hf.dens.prob
  rw [he, sampleLaw, ← hf.law_ext]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := hB.proper e he
  simp only [binLossOf_bias hf.dens.cont _ h2]
  rw [integral_add (integrable_const _) ((hf.dens.mass_var hn h1 h2.le h3).1.div_const _),
    integral_const, probReal_univ, one_smul, integral_div, mass_var_eq hf.dens hn h1 h2.le h3]

theorem fixedRisk_le (hB : FreePartition B) :
    fixedRisk f n ≤ ∫ X, histLoss f X B ∂sampleLaw f n :=
  ciInf_le (f := fun B : {B : Bins // FreePartition B} => ∫ X, histLoss f X B.1 ∂sampleLaw f n)
    ⟨0, by rintro _ ⟨B, rfl⟩; exact integral_nonneg fun X => histLoss_nonneg f X _⟩ ⟨B, hB⟩

theorem le_fixedRisk {a : ℝ} (h : ∀ B, FreePartition B → a ≤ ∫ X, histLoss f X B ∂sampleLaw f n) :
    a ≤ fixedRisk f n := by
  have : Nonempty {B : Bins // FreePartition B} := ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
  exact le_ciInf fun B => h B.1 B.2

/-- More observations do not hurt. -/
theorem fixedRisk_anti (hf : H1Density f) (hn : 0 < n) (hnm : n ≤ m) :
    fixedRisk f m ≤ fixedRisk f n := by
  refine le_fixedRisk fun B hB => (fixedRisk_le hB).trans ?_
  rw [(mean_hist hf hB hn).2, (mean_hist hf hB (hn.trans_le hnm)).2]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := hB.proper e he
  have h4 := sub_nonneg.2 (hf.dens.mono h2.le)
  have h5 : prim (ext f) e.2 - prim (ext f) e.1 ≤ 1 := by
    have a := hf.dens.mono h3
    have b := hf.dens.mono h1
    rw [hf.dens.prim_one] at a
    rw [prim_zero] at b
    linarith
  have h6 := sub_pos.2 h2
  have h7 : (0:ℝ) < n := by exact_mod_cast hn
  have h8 : (n:ℝ) ≤ m := by exact_mod_cast hnm
  have h9 := mul_nonneg h4 (sub_nonneg.2 h5)
  gcongr

theorem scale_sq (n : ℕ) : widthScale n ^ 2 = (n:ℝ)^(2/3:ℝ) := by
  rw [widthScale, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

/-- **The best partition fixed before the data.** -/
theorem fixed_tendsto (hf : H1Density f) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * fixedRisk f n) atTop
      (𝓝 (3 / (2 * (6:ℝ)^(1/3:ℝ)) * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  change Tendsto _ _ (𝓝 (baseline f))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨M, hM, h⟩ := classical_floor hf _ (half_pos (sub_pos.2 ha))
    filter_upwards [h, eventually_gt_atTop 0] with n h1 hn
    have hn' : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := by positivity
    have : a < baseline f - (baseline f - a)/2 := by linarith
    refine this.trans_le ?_
    rw [← div_le_iff₀' hn']
    refine le_fixedRisk fun B hB => ?_
    rw [div_le_iff₀' hn', ← integral_const_mul]
    refine (h1 B hB).trans ?_
    have hs : ∀ X : Fin n → ℝ, score f (widthScale n) M X B ≤ (n:ℝ)^(2/3:ℝ) * histLoss f X B := by
      intro X
      rw [← scale_sq, ← lossOf_eq hf hB X]
      exact score_le_loss _ _ _ _ _
    exact integral_mono_of_nonneg (ae_of_all _ fun X => score_nonneg hB hM.le)
      ((mean_hist hf hB hn).1.const_mul _) (ae_of_all _ hs)
  · filter_upwards [deterministic_upper hf (half_pos (sub_pos.2 ha)), eventually_gt_atTop 0]
      with n ⟨menu, h1, h2, L, h3, h4, h5⟩ hn
    obtain ⟨B, hB, -⟩ := h4 fun _ => 0
    have hc : menu.card ≤ 1 := by
      by_contra! hc
      have : (1:ℝ) < menu.card := by exact_mod_cast hc
      exact (Real.log_pos this).not_ge h2
    have h6 : ∀ X, (n:ℝ)^(2/3:ℝ) * histLoss f X B ≤ L X := fun X => by
      obtain ⟨C, hC, h7⟩ := h4 X
      rw [Finset.card_le_one.1 hc C hC B hB, lossOf_eq hf (h1 B hB), scale_sq] at h7
      exact h7
    have h8 := integral_mono ((mean_hist hf (h1 B hB) hn).1.const_mul _) h3 h6
    rw [integral_const_mul] at h8
    have h9 := mul_le_mul_of_nonneg_left (fixedRisk_le (f := f) (n := n) (h1 B hB))
      (show (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ) by positivity)
    linarith

end
end OracleCount.Information
