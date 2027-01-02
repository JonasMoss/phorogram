module
public import KernelSlope.OscFifth
public import KernelSlope.OscGridScale
public import KernelSlope.UniformRate
import Mathlib.Tactic

/-! # Simultaneous slope and window estimates on growing grids

For oracle/notes/ratio-one-general.md, §1, Theorems 1 and 2.
The powers q and r control the log term and the oscillation term
respectively. These are hypotheses on the pilot and grid only.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open scoped NNReal
open Real

/-- With T = n^(1/3) and l = G/T, all three tolerances hold on the same sample. -/
def ReflectedRates (f : ℝ → ℝ) [IsProbabilityMeasure (densLaw f)] (b G : ℕ → ℝ)
    (q r : ℝ) : Prop :=
  ∀ {s R ε : ℝ}, 0 < s → 0 < R → 0 < ε → ∀ᶠ n : ℕ in atTop,
    let T := (n:ℝ)^((1:ℝ)/3)
    let l := G n/T
    l^q * log (n:ℝ)/T ≤ ε ∧
    ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ 8/(n:ℝ) ∧
      ∀ X ∉ bad, (∀ x ∈ Icc s (1-s), √l * |deriv (kernelPilot (b n) X) x - deriv f x| ≤ ε) ∧
        ∀ x ∈ Icc s (1-s), ∀ y ∈ Icc s (1-s), T*|x-y| ≤ 2*R →
          l^r * |deriv (kernelPilot (b n) X) x - deriv (kernelPilot (b n) X) y| ≤ ε

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {L : ℝ≥0} {b G : ℕ → ℝ}

theorem reflected_rates (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) {a q r : ℝ} (hG : ∀ᶠ n : ℕ in atTop, 0 ≤ G n ∧ G n ≤ (n:ℝ)^a)
    (hq : 0 < q) (hr : 0 < r) (haq : (a-1/3)*q < 1/3) (har : (a-1/3)*r < 1/3)
    (ha : a-1/3 < 2/5) : ReflectedRates f b G q r := by
  intro s R ε hs hR he
  let T := fun n : ℕ => (n:ℝ)^((1:ℝ)/3)
  let l := fun n => G n/T n
  obtain ⟨hnn,hlog,hsl⟩ := osc_grid_scale hG hq haq ha
  have hosc := (osc_grid_scale hG hr har ha).2.1
  obtain ⟨C,hC,hc⟩ := hb.oscillation hf hp hl hs hR
  obtain ⟨D,_,hd⟩ := kernel_uniform_rate hf hp hl hb.bandwidth.1 hb.bandwidth.2 hs
  have h₁ := (hb.scaled hnn hsl).const_mul D
  have h₂ := hosc.const_mul C
  rw [mul_zero] at h₁ h₂
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hc,hd,hnn,hcast.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp hcast).eventually_ge_atTop 1,hlog.eventually (gt_mem_nhds he),
    h₁.eventually (gt_mem_nhds he),h₂.eventually (gt_mem_nhds he)]
    with n ho hu hn hp' ht hh h₁' h₂'
  obtain ⟨A,hm,ha,hw⟩ := ho
  obtain ⟨B,hm',hb',hv⟩ := hu
  refine ⟨le_of_lt hh,A ∪ B,hm.union hm',(measureReal_union_le _ _).trans
    ((add_le_add ha hb').trans_eq (by ring)),?_⟩
  intro X hx
  constructor
  · intro x hxs
    have h := mul_le_mul_of_nonneg_left (hv X (fun h => hx (.inr h)) x hxs) (sqrt_nonneg (l n))
    rw [mul_left_comm (√(l n)) D] at h
    exact h.trans (le_of_lt h₁')
  · intro x hxs y hys hxy
    have hT : 0 < T n := rpow_pos_of_pos hp' _
    have h := hw X (fun h => hx (.inl h)) hT x hxs y hys hxy
    change 1 ≤ log (n:ℝ) at ht
    have hsqrt : √(log (n:ℝ)) ≤ log (n:ℝ) := by
      nlinarith [sq_sqrt (zero_le_one.trans ht)]
    have hu' := h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt hC) hT.le)
    have hle := mul_le_mul_of_nonneg_left hu' (rpow_nonneg hn r)
    rw [← mul_div_assoc,mul_left_comm _ C,mul_div_assoc C] at hle
    exact hle.trans (le_of_lt h₂')

/-- The grid, slope and oscillation estimates for Theorem 1. -/
theorem reflected_rates_one (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) {a : ℝ} (ha : a < 22/51)
    (hG : ∀ᶠ n : ℕ in atTop, 0 ≤ G n ∧ G n ≤ (n:ℝ)^a) :
    ReflectedRates f b G (17/5) (17/5) :=
  reflected_rates hf hp hl hb hG (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith)

/-- The grid, slope and oscillation estimates for Theorem 2. -/
theorem reflected_rates_two (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) {a : ℝ} (ha : a < 7/11)
    (hG : ∀ᶠ n : ℕ in atTop, 0 ≤ G n ∧ G n ≤ (n:ℝ)^a) :
    ReflectedRates f b G (11/10) 1 :=
  reflected_rates hf hp hl hb hG (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith)

end OracleCount.KernelSlope
