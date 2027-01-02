module
public import GridCounts.ConeGaussianRate
public import Penalised.Mean
import Mathlib.Tactic

/-! # The Gaussian lattice at the price in the count theorem

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Use the project's
Wiener measure and θ = u³. The normalized price divided by the mesh is
β times the fifth root of u, uniformly small for bounded β.
-/

open Set MeasureTheory Real OracleCount.Penalised.Local
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem lattice_prices (β₀ : ℝ) :
    ∃ v : ℝ, 0 < v ∧ ∀ {u β : ℝ}, 0 < u → u ≤ v → |β| ≤ β₀ →
      β * (u^3) ^ ((2:ℝ)/5) ∈ Icc (-(u/10^13)) (1/10^26) := by
  let r := 1/10^13 / (|β₀|+1)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨min (1/10^13) (r^5), lt_min (by norm_num) (by positivity), ?_⟩
  intro u β hu hv hβ
  obtain ⟨hu',hu''⟩ := le_min_iff.mp hv
  have hroot : u ^ ((1:ℝ)/5) ≤ r := by
    apply le_trans (Real.rpow_le_rpow hu.le hu'' (by norm_num : (0:ℝ) ≤ 1/5))
    rw [← Real.rpow_natCast_mul hr.le]
    norm_num
  have hsmall : |β| * u ^ ((1:ℝ)/5) ≤ 1/10^13 := by
    rw [mul_comm]
    refine (mul_le_mul hroot (show |β| ≤ |β₀|+1 by linarith [le_abs_self β₀])
      (abs_nonneg _) hr.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  have habs : |β * (u^3) ^ ((2:ℝ)/5)| ≤ u/10^13 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (u^3) ^ ((2:ℝ)/5)),
      ← Real.rpow_natCast_mul hu.le, show (↑(3:ℕ) : ℝ)*(2/5) = 1/5+1 by norm_num,
      Real.rpow_add hu, Real.rpow_one, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hsmall hu.le).trans_eq (by ring)
  exact ⟨(abs_le.mp habs).1, (abs_le.mp habs).2.trans (by linarith)⟩

/-- A single site for all bounded tilts and all eligible finite fits.
Here u is the lattice spacing and θ = u³ in the integer formulation. -/
theorem wiener_common_knot (β₀ : ℝ) :
    ∃ C c u₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < u₀ ∧
      ∀ a u T L d : ℝ, 0 < u → u ≤ u₀ → 0 ≤ L → L+d ≤ T → 1 ≤ d →
      wiener.real {W | ¬ ∃ t ∈ latticeSites a u, t ∈ Icc L (L+d) ∧
        ∀ {β : ℝ} {x : ℕ → ℝ} {n : ℕ}, |β| ≤ β₀ →
          latticeFit (fun z => W z.toNNReal) a u (β * (u^3) ^ ((2:ℝ)/5)) x n →
          0 ≤ x 0 → x n ≤ T → x 0 ≤ L → L+d ≤ x n →
          ∃ k, 0 < k ∧ k < n ∧ x k = t} ≤ C * exp (-c*√d) := by
  obtain ⟨C,c,u₀,hC,hc,hu₀,h⟩ := gaussian_common_knot wiener_brownian
  obtain ⟨v,hv,hp⟩ := lattice_prices β₀
  refine ⟨C,c,min u₀ v,hC,hc,lt_min hu₀ hv,?_⟩
  intro a u T L d hu hf hL hT hd
  obtain ⟨hf,hv'⟩ := le_min_iff.mp hf
  refine le_trans (measureReal_mono ?_) (h a u T L d hu hf hL hT hd)
  rintro W hw ⟨t,ht,hI,hfit⟩
  apply hw
  refine ⟨t,ht,hI,?_⟩
  intro β x n hβ
  exact hfit (hp hu hv' hβ).1 (hp hu hv' hβ).2

end OracleCount.GridCone
