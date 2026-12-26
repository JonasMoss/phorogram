module

public import CantorBins.SmoothStage
public import TameBins.GapAudit
public import TameBins.NormalPieces
import Mathlib.Tactic

/-!
# Many short flat intervals give a large gap

By the gap law `m⁺ - m⁻` is about `√n ∑ √p_k R_k` with independent Rayleigh variables `R_k`. The
mean of the sum is at least `∑ √p_k`, and its variance is at most that of one `R_k`, as `∑ p_k ≤ 1`.
So for a large `∑ √p_k` Chebyshev's inequality gives a large gap (`wide_likely`).
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace CantorBins.Bumps
open TameBins
open FlatPiece (rayleigh_sq rayleigh_mean)

variable {f : ℝ → ℝ} {K : ℕ} {F : Fin K → Set ℝ} {ε : ℝ}

/-- The law of the limit of the gap. -/
def sumLaw (K : ℕ) (p : Fin K → ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin K => rayleigh).map fun z => ∑ k, p k * z k

theorem ray_mem : MemLp (fun z : ℝ => z) 2 rayleigh :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 rayleigh_sq

/-- The variance of the sum. -/
theorem sum_var (K : ℕ) (p : Fin K → ℝ) :
    ∫ z, (z - √(Real.pi / 2) * ∑ k, p k) ^ 2 ∂sumLaw K p =
      (∑ k, p k ^ 2) * variance (fun z => z) rayleigh := by
  have h1 := variance_sum_pi (μ := fun _ : Fin K => rayleigh) (X := fun k z => p k * z)
    fun k => ray_mem.const_mul (p k)
  have h2 : variance (fun z => z) (sumLaw K p) =
      (∑ k, p k ^ 2) * variance (fun z => z) rayleigh := by
    rw [sumLaw, variance_map (by fun_prop) (Measurable.aemeasurable (by fun_prop)), Finset.sum_mul]
    refine Eq.trans ?_ (h1.trans (Finset.sum_congr rfl fun k _ => variance_const_mul _ _ _))
    congr 1
    funext z; simp
  rw [← h2, variance_eq_integral (by fun_prop), sumLaw, GapAudit.sum_mean]

theorem flats_total (hf : Density f) (hF : Flats f F) : ∑ k, (law f).real (F k) ≤ 1 := by
  have := hf.prob
  rw [← measureReal_iUnion_fintype (fun k l hkl => flats_disjoint hF hkl)
    fun k => (hF.flat k).isOpen.measurableSet]
  exact measureReal_le_one

/-- **A large gap is likely** if the sum of the roots is large. -/
theorem wide_likely (j : ℕ) (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ f, Shape f → GapEnds f →
    IsDomain f (Icc 0 1) → ∀ (K : ℕ) (F : Fin K → Set ℝ), Flats f F →
      ρ ≤ ∑ k, √((law f).real (F k)) →
        ∀ᶠ n : ℕ in atTop, 1 - ε ≤ (samples f n).real (wide f n (j * √n)) := by
  set v := variance (fun z => z) rayleigh
  have hv : 0 ≤ v := variance_nonneg _ _
  obtain ⟨V, -, law'⟩ := Last.gapLaw
  refine ⟨2 * j + (4 * (v + 1) / ε + 1), by positivity, fun f hf hg hD K F hF hρ => ?_⟩
  set m := ∑ k, √((law f).real (F k)) with hm
  set a := √(Real.pi / 2) * m with ha
  have hpi : 1 ≤ √(Real.pi / 2) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
  have hR : 0 ≤ 4 * (v + 1) / ε := by positivity
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hma : m ≤ a := le_mul_of_one_le_left (by linarith) hpi
  have hT := gapTo_sum (law' f _ hf hg hD) hF
  have h1 := hT.2 (fun z => (z - a) ^ 2) (by fun_prop) ⟨2 + 2 * a ^ 2, fun z => by
    rw [abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z + a), sq_nonneg (a * z)]⟩
  have e := sum_var K fun k => √((law f).real (F k))
  rw [sumLaw, ← hm, ← ha] at e
  rw [e] at h1
  have hle : (∑ k, √((law f).real (F k)) ^ 2) * v < v + 1 := by
    simp only [Real.sq_sqrt measureReal_nonneg]
    have := mul_le_mul_of_nonneg_right (flats_total hf.density hF) hv
    linarith
  filter_upwards [h1.eventually_lt_const hle, eventually_gt_atTop 0] with n h2 hn
  have hP := hf.density.prob_samples n
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set Y : (Fin n → ℝ) → ℝ := fun X => ((greatest f (Icc 0 1) X : ℝ) - least f (Icc 0 1) X) / √n
  have hY : AEMeasurable Y (samples f n) := hT.1 n
  have hi : Integrable (fun X => (Y X - a) ^ 2) (samples f n) := by
    refine Integrable.of_bound ((hY.sub_const a).pow_const 2).aestronglyMeasurable
      ((n / √n + |a|) ^ 2) ?_
    filter_upwards [ae_best_nonempty hf.density hD n] with X hX
    have k1 : (least f (Icc 0 1) X : ℝ) ≤ greatest f (Icc 0 1) X := by exact_mod_cast hX.2.2.2.2.1
    have k2 : (greatest f (Icc 0 1) X : ℝ) ≤ n := by exact_mod_cast hX.2.2.2.2.2
    have k3 : (0 : ℝ) ≤ least f (Icc 0 1) X := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left ?_ _)) 2
    rw [abs_of_nonneg (div_nonneg (by linarith) hs.le)]
    gcongr
    linarith
  have h3 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun X => sq_nonneg (Y X - a)) hi
    ((a / 2) ^ 2)
  have h4 : (wide f n (j * √n))ᶜ ⊆ {X | (a / 2) ^ 2 ≤ (Y X - a) ^ 2} := fun X hX => by
    have k : Y X < j := (div_lt_iff₀ hs).2 (not_le.1 hX)
    change (a / 2) ^ 2 ≤ (Y X - a) ^ 2
    have : a / 2 ≤ a - Y X := by linarith
    calc _ ≤ (a - Y X) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
      _ = _ := by ring
  have h5 := measureReal_mono (μ := samples f n) h4
  rw [probReal_compl_eq_one_sub₀ (null_wide hf.density.integrable f n _)] at h5
  have h6 : v + 1 ≤ (a / 2) ^ 2 * ε := by
    have k1 : 4 * (v + 1) ≤ (4 * (v + 1) / ε) * ε := by rw [div_mul_cancel₀ _ hε.ne']
    have k2 : 4 * (v + 1) / ε ≤ a ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right k2 hε.le]
  have h7 : (a / 2) ^ 2 * (samples f n).real {X | (a / 2) ^ 2 ≤ (Y X - a) ^ 2} ≤ (a / 2) ^ 2 * ε :=
    (h3.trans h2.le).trans h6
  have h8 := le_of_mul_le_mul_left h7 (by have : 0 < a := by linarith
                                          positivity)
  linarith

/-- The same for a stage: all intervals of a small length `ℓ` meet a gap. -/
theorem Fine.wide_likely (j : ℕ) (hε : 0 < ε) : ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ (κ : ℝ) (G : Finset (ℝ × ℝ))
    (u : ℝ → ℝ), κ ≤ 1 / 100 → Fine κ G u →
      (∀ x y, 0 ≤ x → y ≤ 1 → ℓ ≤ y - x → ∃ J ∈ G, (Ioo x y ∩ Ioo J.1 (J.1 + J.2)).Nonempty) →
        ∀ᶠ n : ℕ in atTop, 1 - ε ≤ (samples (dens u) n).real (wide (dens u) n (j * √n)) := by
  obtain ⟨ρ, hρ, H⟩ := Bumps.wide_likely j hε
  refine ⟨(1 / (4 * ρ)) ^ 2, by positivity, fun κ G u hκ h hd => ?_⟩
  obtain ⟨h1, h2⟩ := h.shape hκ
  obtain ⟨K, F, hF⟩ := exists_flats h1
  refine H _ h1 h2 (h.nice hκ).domain K F hF ((h.roots hκ (by positivity) hd hF).trans' ?_)
  rw [Real.sqrt_sq (by positivity)]
  field_simp
  exact le_rfl

end CantorBins.Bumps
