import PilotJump.Pieces
import JumpRisk.Fit
import JumpRisk.Measurable

/-! # Kernel pilots at jumps

`jump_order`: f is a density on [0,1], piecewise H¹, with a jump. The histogram is a best fit, up to
an error of at most K/n, to the reflected Gaussian kernel estimate with bandwidth b. Its mean loss is
between two multiples of 1/(nb) + b. The bounds hold for all n and all small b.
`jump_floor`: so no choice of b gives a faster rate than n^{-1/2}.
`half_rule`: the case of the density 3/2 on [0,1/2) and 1/2 on [1/2,1], with a rule that exists.

Proof idea. Two fixed partitions are on average closer to the kernel estimate than f is: long bins
gain 1/(nb), as they average more points, and one bin across the jump gains b. The best fit is at
least as close as both. Then it cannot be too close to f. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.PilotJump
open KernelSlope GeneralPilot

variable {θ u v : ℝ} {f f' : ℝ → ℝ} {Θ : Finset ℝ}

/-- **The mean loss has order 1/(nb) + b.** -/
theorem jump_order (h : PieceH1 f f' Θ) (hθ : θ ∈ Θ) (hu : Tendsto f (𝓝[<] θ) (𝓝 u))
    (hv : Tendsto f (𝓝[>] θ) (𝓝 v)) (huv : u ≠ v) {K : ℝ} (hK : 0 ≤ K) :
    ∃ b₀ c C : ℝ, 0 < b₀ ∧ 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (b : ℝ), 0 < n → 0 < b → b ≤ b₀ →
      ∀ (B : (Fin n → ℝ) → Bins) (τ : ℝ), τ ≤ K/n → (∀ X, PilotNear (kernelPilot b X) X (B X) τ) →
        AEStronglyMeasurable (fun X => histLoss f X (B X)) (GeneralPilot.sampleLaw f n) →
        c*(1/(n*b) + b) ≤ ∫ X, histLoss f X (B X) ∂GeneralPilot.sampleLaw f n ∧
        ∫ X, histLoss f X (B X) ∂GeneralPilot.sampleLaw f n ≤ C*(1/(n*b) + b) := by
  obtain ⟨M, hM⟩ := h.nice
  have hs := fun η (hη : 0 < η) => step_of (h.inner θ hθ) hu hv hη
  have hd : |v - u| ≤ M := by
    have t0 := h.inner θ hθ
    have b1 : ∀ᶠ y in 𝓝[<] θ, f y ∈ Icc 0 M := by
      filter_upwards [Ioo_mem_nhdsLT t0.1] with y hy
      have : y ∈ Icc (0:ℝ) 1 := ⟨hy.1.le, hy.2.le.trans t0.2.le⟩
      exact cut_of (f := f) this ▸ ⟨hM.nonneg y, hM.le y⟩
    have b2 : ∀ᶠ y in 𝓝[>] θ, f y ∈ Icc 0 M := by
      filter_upwards [Ioo_mem_nhdsGT t0.2] with y hy
      have : y ∈ Icc (0:ℝ) 1 := ⟨t0.1.le.trans hy.1.le, hy.2.le⟩
      exact cut_of (f := f) this ▸ ⟨hM.nonneg y, hM.le y⟩
    have u1 := isClosed_Icc.mem_of_tendsto hu b1
    have v1 := isClosed_Icc.mem_of_tendsto hv b2
    exact abs_sub_le_of_nonneg_of_le v1.1 v1.2 u1.1 u1.2
  obtain ⟨c, C, hc, hC, hev⟩ := hM.order h.inner hθ huv hd hs hK
  obtain ⟨b₁, hb₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hb₁' : (0:ℝ) < b₁ := hb₁
  refine ⟨b₁/2, c, C, by positivity, hc, hC, fun n b hn hb hbb B τ hτ hB hmeas => ?_⟩
  have := hsub (show b ∈ Ioo 0 b₁ from ⟨hb, by linarith⟩) n hn B τ hτ hB
  simp only [histLoss_cut, GeneralPilot.sampleLaw, law_cut] at this
  exact this hmeas

theorem balance {n : ℕ} {b : ℝ} (hn : 0 < n) (hb : 0 < b) : 2/√n ≤ 1/(n*b) + b := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.2 hn'
  have e : 1/(n*b) + b - 2/√n = (1 - √n*b)^2/(n*b) := by
    have h2 : √(n:ℝ)^2 = n := Real.sq_sqrt hn'.le
    have h3 : 1/(n*b) = 1/(√n^2*b) := by rw [h2]
    have h4 : (1 - √n*b)^2/(n*b) = (1 - √n*b)^2/(√n^2*b) := by rw [h2]
    rw [h3, h4]; field_simp; ring
  have : 0 ≤ (1 - √n*b)^2/(n*b) := by positivity
  linarith

/-- **No bandwidth gives more than n^{-1/2}.** -/
theorem jump_floor (h : PieceH1 f f' Θ) (hθ : θ ∈ Θ) (hu : Tendsto f (𝓝[<] θ) (𝓝 u))
    (hv : Tendsto f (𝓝[>] θ) (𝓝 v)) (huv : u ≠ v) {K : ℝ} (hK : 0 ≤ K) :
    ∃ b₀ c : ℝ, 0 < b₀ ∧ 0 < c ∧ ∀ (n : ℕ) (b : ℝ), 0 < n → 0 < b → b ≤ b₀ →
      ∀ (B : (Fin n → ℝ) → Bins) (τ : ℝ), τ ≤ K/n → (∀ X, PilotNear (kernelPilot b X) X (B X) τ) →
        AEStronglyMeasurable (fun X => histLoss f X (B X)) (GeneralPilot.sampleLaw f n) →
        c/√n ≤ ∫ X, histLoss f X (B X) ∂GeneralPilot.sampleLaw f n := by
  obtain ⟨b₀, c, C, hb₀, hc, -, H⟩ := jump_order h hθ hu hv huv hK
  refine ⟨b₀, 2*c, hb₀, by positivity, fun n b hn hb hbb B τ hτ hB hm => ?_⟩
  refine le_trans ?_ (H n b hn hb hbb B τ hτ hB hm).1
  have := mul_le_mul_of_nonneg_left (balance hn hb) hc.le
  calc 2*c/√n = c*(2/√n) := by ring
    _ ≤ _ := this

/-! ### An example -/

/-- The density 3/2 on [0,1/2) and 1/2 on [1/2,1]. -/
def halfStep (x : ℝ) : ℝ := if x < 1/2 then 3/2 else 1/2

theorem halfStep_mono : Antitone halfStep := fun x y hxy => by
  unfold halfStep
  split_ifs with p q <;> first | exact absurd (hxy.trans_lt p) q | norm_num

theorem halfStep_piece : PieceH1 halfStep (fun _ => 0) {1/2} where
  nonneg x _ := by unfold halfStep; split_ifs <;> norm_num
  mass := by
    have hi (a b : ℝ) : IntervalIntegrable halfStep volume a b := halfStep_mono.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/2)) (hi (1/2) 1)]
    have e1 : ∫ x in (0:ℝ)..1/2, halfStep x = ∫ _ in (0:ℝ)..1/2, (3/2:ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (1/2:ℝ)] with x hx hx2
      rw [uIoc_of_le (by norm_num)] at hx2
      exact ite_eq_left (lt_of_le_of_ne hx2.2 hx)
    have e2 : ∫ x in (1/2:ℝ)..1, halfStep x = ∫ _ in (1/2:ℝ)..1, (1/2:ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by norm_num)] at hx
      exact ite_eq_right (not_lt.2 hx.1)
    rw [e1, e2, intervalIntegral.integral_const, intervalIntegral.integral_const]; norm_num
  inner θ hθ := by rw [Finset.mem_singleton.1 hθ]; constructor <;> norm_num
  slope := MemLp.zero'
  move x y _ hxy _ hθ := by
    have h1 := hθ _ (Finset.mem_singleton_self _)
    have : (x < 1/2 ∧ y < 1/2) ∨ (¬ x < 1/2 ∧ ¬ y < 1/2) := by
      by_cases hx : x < 1/2
      · left; exact ⟨hx, not_le.1 fun h2 => h1 ⟨hx.le, h2⟩⟩
      · right; exact ⟨hx, fun h2 => hx (hxy.trans_lt h2)⟩
    rcases this with ⟨p, q⟩ | ⟨p, q⟩ <;>
      simp only [halfStep, p, q, ite_true, ite_false, sub_self, intervalIntegral.integral_zero]

theorem kernel_l2 {n : ℕ} {b : ℝ} (hb : 0 < b) : L2Pilot fun X : Fin n → ℝ => kernelPilot b X := by
  have := unitVol_isProb
  obtain ⟨C, hC⟩ := ref_bd hb
  have hm : Measurable (Function.uncurry fun X : Fin n → ℝ => kernelPilot b X) :=
    linPilot_meas (PilotCv.refKernel_cont hb).measurable
  exact ⟨hm, fun X => MemLp.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable C
    (ae_of_all _ fun x => avg_bd hC X x)⟩

/-- **The hypotheses can be met.** For the density `halfStep` and any bandwidths there are measurable
rules that fit the kernel estimate up to 1/n, and their mean loss has order 1/(nb) + b. -/
theorem half_rule : ∃ b₀ c C : ℝ, 0 < b₀ ∧ 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (b : ℝ), 0 < n → 0 < b → b ≤ b₀ →
    ∃ B : (Fin n → ℝ) → Bins, CountableRule B ∧ (∀ X, PilotNear (kernelPilot b X) X (B X) (1/n)) ∧
      c*(1/(n*b) + b) ≤ ∫ X, histLoss halfStep X (B X) ∂GeneralPilot.sampleLaw halfStep n ∧
      ∫ X, histLoss halfStep X (B X) ∂GeneralPilot.sampleLaw halfStep n ≤ C*(1/(n*b) + b) := by
  have l1 : Tendsto halfStep (𝓝[<] (1/2)) (𝓝 (3/2)) := tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (ite_eq_left (show x < 1/2 from hx)).symm)
  have l2 : Tendsto halfStep (𝓝[>] (1/2)) (𝓝 (1/2)) := tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (ite_eq_right (not_lt.2 (le_of_lt (show 1/2 < x from hx)))).symm)
  obtain ⟨b₀, c, C, hb₀, hc, hC, H⟩ := jump_order halfStep_piece (Finset.mem_singleton_self _) l1 l2
    (by norm_num) zero_le_one
  refine ⟨b₀, c, C, hb₀, hc, hC, fun n b hn hb hbb => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨B, hR, hB⟩ := JumpRisk.exists_near_rule (kernel_l2 (n := n) hb) (show 0 < 1/(n:ℝ) by positivity)
  have hl : MemLp halfStep 2 unitVol := by
    have := unitVol_isProb
    refine MemLp.of_bound halfStep_mono.measurable.aestronglyMeasurable (3/2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; unfold halfStep; split_ifs <;> norm_num [abs_of_pos]
  exact ⟨B, hR, hB, H n b hn hb hbb B _ le_rfl hB
    (hR.measurable_comp fun b => JumpRisk.measurable_histLoss_memLp hl b).aestronglyMeasurable⟩

end OracleCount.PilotJump
