module
public import KernelSlope.Uniform
public import KernelSlope.UniformBias
public import KernelSlope.UniformNoiseRate
public import KernelSlope.UniformFifthRate
import Mathlib.Tactic

/-! # Uniform slope rate and the scaled condition of the count theorems

For oracle/notes/ratio-one-general.md, §1, Theorems 1 and 2. A
Lipschitz density derivative gives an interior bias of order b.
The stochastic term is uniform even at the reflection points.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open scoped NNReal
open Real

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {L : ℝ≥0} {s : ℝ}

theorem kernel_uniform_rate {b : ℕ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop)
    (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ 4/(n:ℝ) ∧
        ∀ X ∉ bad, ∀ x ∈ Icc s (1-s), |deriv (kernelPilot (b n) X) x - deriv f x| ≤
          C * (b n + √(log (n:ℝ)/((n:ℝ)*b n^3))) := by
  have h := smooth_h1_density hf hp
  obtain ⟨A,hA,ha⟩ := uniform_bias h hf hl hs
  obtain ⟨D,hD,hd⟩ := uniform_noise_rate h hb hnb
  refine ⟨max A D,le_max_of_le_left hA,?_⟩
  filter_upwards [hd,hb.eventually self_mem_nhdsWithin,
    (hb.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)] with n hn hpos hlt
  change 0 < b n at hpos
  change b n < 1 at hlt
  obtain ⟨bad,hm,hprob,hw⟩ := hn
  refine ⟨bad,hm,hprob,?_⟩
  intro X hx x ht
  have ht' : x ∈ Icc (0:ℝ) 1 := ⟨hs.le.trans ht.1,ht.2.trans (sub_le_self 1 hs.le)⟩
  rw [mul_add,add_comm]
  refine (abs_sub_le _ _ _).trans ((add_le_add (hw X hx x ht') (ha hpos hlt.le x ht)).trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)

/-- The slope condition in Theorems 1 and 2 for b = n^(-1/5). -/
theorem kernel_fifth_scaled {l : ℕ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hl₀ : ∀ᶠ n in atTop, 0 ≤ l n)
    (h : Tendsto (fun n : ℕ => l n * log (n:ℝ) / (n:ℝ)^((2:ℝ)/5)) atTop (𝓝 0))
    (hs : 0 < s) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n : ℕ => (iidLaw (densLaw f) n).real {X | ∃ x ∈ Icc s (1-s),
      ε < √(l n) * |deriv (kernelPilot (fifthBandwidth n) X) x - deriv f x|}) atTop (𝓝 0) := by
  obtain ⟨C,_,hw⟩ := kernel_uniform_rate hf hp hl fifth_bandwidth.1 fifth_bandwidth.2 hs
  have ht := (fifth_rate hl₀ h).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) ?_
    (show Tendsto (fun n : ℕ => 4/(n:ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [hw,ht.eventually (gt_mem_nhds he)] with n hn hsmall
  obtain ⟨bad,_,hm,hgood⟩ := hn
  refine (measureReal_mono ?_).trans hm
  rintro X ⟨x,hx,hx'⟩
  by_contra hX
  have hle := mul_le_mul_of_nonneg_left (hgood X hX x hx) (sqrt_nonneg (l n))
  rw [mul_left_comm (√(l n)) C] at hle
  exact hx'.not_ge (hle.trans (le_of_lt hsmall))

end OracleCount.KernelSlope
