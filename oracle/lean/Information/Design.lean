module

public import Information.Deterministic
public import Information.Spread
public import Information.Critical
public import Information.Threshold

@[expose] public section

open Filter MeasureTheory
open scoped Topology
namespace OracleCount.Information
open SharpRisk GeneralPilot
noncomputable section
variable {n T k d N : ℕ} {f g : ℝ → ℝ}

def adaptive (f : ℝ → ℝ) (T k n J : ℕ) : ℝ :=
  ∫ X, blockOpt f X (blocks T n) (T*k) J ∂sampleLaw f n

def blockTotal (T : ℕ) (F : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (blocks T n), F n j) / widthScale n

def mix (d : ℕ) (a b : ℝ) := (a-b)/d+b

def designLoss (f : ℝ → ℝ) (T k n : ℕ) (b : ℕ → ℕ) (S : Finset ℕ)
    (X : Fin n → ℝ) (j : ℕ) :=
  if j ∈ S then blockOpt f X (blocks T n) (T*k) j
  else ∑ i ∈ Finset.range (b j), blockCost f X (blocks T n) (b j) j i (i+1)

theorem design_integral (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (hn : 0 < n)
    {b : ℕ → ℕ} (hb : ∀ j, 0 < b j)
    (he : ∀ j, detBlock f T n j = equalCost f n (blocks T n) j (b j))
    (S : Finset ℕ) {j : ℕ} (hj : j < blocks T n) :
    Integrable (fun X => designLoss f T k n b S X j) (sampleLaw f n) ∧
    (∫ X, designLoss f T k n b S X j ∂sampleLaw f n) =
      if j ∈ S then adaptive f T k n j else detBlock f T n j := by
  unfold designLoss
  by_cases h : j ∈ S
  · simp only [ite_eq_left h]
    exact ⟨integrable_blockOpt hD hn (Nat.mul_pos hT hk) hj,rfl⟩
  simp only [ite_eq_right h, he j]
  have hi : ∀ i ∈ Finset.range (b j), Integrable (fun X : Fin n → ℝ =>
      blockCost f X (blocks T n) (b j) j i (i+1)) (sampleLaw f n) := by
    intro i hi
    have h0 : 0 ≤ node (blocks T n) (b j) j i :=
      le_trans (by positivity) (node_ge_first _ _ _ _)
    exact (integrable_binLossOf hD hn h0 (node_strict (blocks_pos hT hn)
      (hb j) j (Nat.lt_succ_self i)) (node_le_one hj (hb j) (Finset.mem_range.mp hi))).const_mul _
  exact ⟨integrable_finsetSum _ hi, integral_finsetSum _ hi⟩

/-- An integrable upper envelope for the samplewise minimum on a finite menu. -/
def menuBound (f : ℝ → ℝ) (n : ℕ) (budget risk : ℝ) : Prop :=
  ∃ menu : Finset Bins, (∀ B ∈ menu, FreePartition B) ∧ Real.log menu.card ≤ budget ∧
    ∃ L : (Fin n → ℝ) → ℝ, Integrable L (sampleLaw f n) ∧
      (∀ X, ∃ B ∈ menu, widthScale n ^ 2 * lossOf f X B ≤ L X) ∧
      (∫ X, L X ∂sampleLaw f n) ≤ risk

theorem adaptive_limit (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) :
    Tendsto (blockTotal T (adaptive f T k)) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, modelRisk |g x| (f x) (1/k) (T*k)) / T)) :=
  SharpRisk.blockSum_tendsto hD hT hk

theorem adaptive_model_limit (hf : H1Density f) (hk : 0 < k) :
    Tendsto (fun T : ℕ => (∫ x in (0:ℝ)..1,
      modelRisk |(Set.Ioc (0:ℝ) 1).indicator (deriv f) x| (ext f x) (1/k) (T*k)) / T)
      atTop (𝓝 (criticalRisk f k)) := by
  have h := (GridGeneral.gridC_integral hf.dens
    (show 0 < 1/(k:ℝ) by positivity)).comp (show Tendsto (fun T : ℕ => T*k) atTop atTop from tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_right T hk) tendsto_id)
  have he : (∫ x in (0:ℝ)..1, GridGeneral.gridC |(Set.Ioc (0:ℝ) 1).indicator (deriv f) x|
      (ext f x) (1/(k:ℝ))) = criticalRisk f k := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [ext_eq (Set.Ioc_subset_Icc_self hx), Set.indicator_of_mem hx]
  rw [he] at h
  refine h.congr fun T => ?_
  simp only [Function.comp_apply, Nat.cast_mul, mul_assoc, mul_one_div_cancel
    (show (k:ℝ) ≠ 0 by positivity), mul_one, intervalIntegral.integral_div]

end
end OracleCount.Information
