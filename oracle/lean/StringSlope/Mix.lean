module

public import StringSlope.Program
public import SlopeRule.Level
import Mathlib.Tactic

/-! # Between two consistent slopes

`between_consistent`: if two slopes are consistent in probability, so is every slope that lies
between them at each point. It can depend on the sample in any way. The mean of the two, a choice of
one of them, and a choice that changes with the point are of this kind.
`mix_program`: the rule of the program with a slope between that of the taut string and that of the
cosine series with the level from the data. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open GeneralPilot TautString SharpCount SharpRisk SlopeRule FrequencyRule
variable {f : ℝ → ℝ}

theorem sq_between {a b x y : ℝ} (h : x ∈ uIcc a b) : (x - y)^2 ≤ (a - y)^2 + (b - y)^2 := by
  rcases mem_uIcc.mp h with h | h <;>
  rcases le_total x y with h' | h' <;> nlinarith [sq_nonneg (a - y), sq_nonneg (b - y)]

theorem sqDist_between {u v s g : ℝ → ℝ} (hu : MemLp u 2 unitVol) (hv : MemLp v 2 unitVol)
    (hg : MemLp g 2 unitVol) (h : ∀ x, s x ∈ uIcc (u x) (v x)) :
    sqDist s g ≤ sqDist u g + sqDist v g := by
  have i1 : Integrable (fun x => (u x - g x)^2) unitVol := (hu.sub hg).integrable_sq
  have i2 : Integrable (fun x => (v x - g x)^2) unitVol := (hv.sub hg).integrable_sq
  simp only [sqDist, unit_int]
  rw [← integral_add i1 i2]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (i1.add i2)
    (ae_of_all _ fun x => sq_between (h x))

/-- **A slope between two consistent slopes is consistent.** -/
theorem between_consistent (h : H1Density f) {u v s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hu : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, MemLp (u n X) 2 unitVol)
    (hv : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, MemLp (v n X) 2 unitVol)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ x, s n X x ∈ uIcc (u n X x) (v n X x))
    (pu : ∀ η : ℝ, 0 < η → Tendsto (fun n =>
      (sampleLaw f n).real {X | η < sqDist (u n X) (deriv f)}) atTop (𝓝 0))
    (pv : ∀ η : ℝ, 0 < η → Tendsto (fun n =>
      (sampleLaw f n).real {X | η < sqDist (v n X) (deriv f)}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (sampleLaw f n).real {X | η < sqDist (s n X) (deriv f)}) atTop (𝓝 0) := by
  have hprob := sampleLaw_prob h
  have hl := (pu (η/2) (by positivity)).add (pv (η/2) (by positivity))
  rw [add_zero] at hl
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hl
  filter_upwards [hu, hv, hs] with n h1 h2 h3
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (measureReal_union_le {X | η/2 < sqDist (u n X) (deriv f)} {X | η/2 < sqDist (v n X) (deriv f)})
  filter_upwards [h1, h2, h3] with X k1 k2 k3 k4
  change η < _ at k4
  change η/2 < _ ∨ η/2 < _
  have := sqDist_between k1 k2 (deriv_memLp h) k3
  by_contra! hc
  linarith [hc.1, hc.2]

/-- **The rule of the program with a slope between the two slopes.** -/
theorem mix_program (h : H1Density f) {a : ℝ} (ha : 1 ≤ a) {b : ℕ → ℕ}
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    {u s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ}
    (hu : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, IsStringSlope X (1/2/√n) (sixth n) 1 (u n X))
    (hm : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, m n X ≤ ⌊cbrt n⌋₊ ∧
      ∀ j, 1 ≤ j → j ≤ ⌊cbrt n⌋₊ → levelCrit (m n X) X ≤ levelCrit j X)
    (hs0 : ∀ n X, AEStronglyMeasurable (s n X) unitVol)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      ∀ x, s n X x ∈ uIcc (u n X x) (cosSlope (m n X) X x))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      FitOn (PartitionOn (OnGrid (2 ^ b n))) X (dataWidth a X (s n X)) (s n X) (τ n) (B n X))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < (n:ℝ)^(2/3:ℝ) * (histLoss f X (B n X) - oracleLoss f X)}) atTop (𝓝 0) := by
  classical
  have hu2 : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, MemLp (u n X) 2 unitVol := by
    filter_upwards [hu] with n hn
    filter_upwards [hn] with X hX
    obtain ⟨S, m, t, w, -, e⟩ := hX
    rw [e]; exact stringSlope_memLp X _ _ m t w
  let q (n : ℕ) (X : Fin n → ℝ) : ℝ → ℝ := if MemLp (s n X) 2 unitVol then s n X else 0
  have hq : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, q n X = s n X := by
    filter_upwards [hu2, hs] with n h1 h2
    filter_upwards [h1, h2] with X k1 k2
    refine ite_eq_left ?_
    refine (k1.norm.add (sinePoly_memLp (m n X) fun k => -(Real.pi * k) * empCoef X k).norm).mono
      (hs0 n X) (ae_of_all _ fun x => ?_)
    change |s n X x| ≤ |(|u n X x| + |cosSlope (m n X) X x|)|
    refine le_trans ?_ (le_abs_self _)
    rcases mem_uIcc.mp (k2 x) with h | h <;> rw [abs_le] <;>
      constructor <;> linarith [neg_abs_le (u n X x), le_abs_self (u n X x), abs_nonneg (u n X x),
        neg_abs_le (cosSlope (m n X) X x), le_abs_self (cosSlope (m n X) X x),
        abs_nonneg (cosSlope (m n X) X x)]
  refine fit_prob (Rich.grid h hG) ha h (s := q) (fun n X => ?_) (fun η hη => ?_) hτ ?_ hη
  · simp only [q]
    split_ifs with hX
    · exact hX
    · exact MemLp.zero
  · refine between_consistent h hu2 (.of_forall fun n => ae_of_all _ fun X => sinePoly_memLp _ _) ?_
      (fun η hη => string_slope_consistent h zero_le_one (by norm_num) window_ok.1 window_ok.2 hu hη)
      (fun η hη => level_consistent h hm hη) hη
    filter_upwards [hq, hs] with n h1 h2
    filter_upwards [h1, h2] with X k1 k2
    rwa [k1]
  · filter_upwards [hq, hB] with n h1 h2
    filter_upwards [h1, h2] with X k1 k2
    rwa [k1]

end OracleCount.StringSlope
