module
public import GridCounts.TieWindow
public import GridCounts.TieDiscrepancyFee
public import GridCounts.TiePilotFifth
import Mathlib.Tactic

/-! # Step 3a for fixed and reflected pilots

For oracle/notes/ratio-one-general.md, §§1 and 5, Theorem 1.
The expectation is of the maximum over all optimal pairs. The two
coupling constants are chosen before the tolerance and all windows.
-/

open MeasureTheory Real Set ProbabilityTheory Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

/-- Uniform convergence to zero for the largest scaled discrepancy.
A path law exists on every sufficiently small window, and the estimate
holds for any fixed positive coupling constants on every admissible law. -/
def UniformGap (f : ℝ → ℝ) (G : ℕ → ℝ) (ζ R : ℝ) (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ)
    (allowed : ∀ n : ℕ, ℝ → ((Fin n → ℝ) → ℝ) → Prop) : Prop :=
  (∃ C > (0:ℝ), ∃ L > (0:ℝ),
    ∀ᶠ n in atTop, ∀ {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ 1 → cubeTime n*(r-l) ≤ 2*R →
      ∃ (J : Measure (LocalPoints × WindowPath l r)) (_ : IsProbabilityMeasure J),
        StrongWindow f n l r C (L/cubeTime n) (L/cubeTime n) J) ∧
  ∀ C > (0:ℝ), ∀ L > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      let T := cubeTime n
      ∀ {k : ℕ} {x l r : ℝ} {t : Fin (k+1) → Icc l r}
        {J : Measure (LocalPoints × WindowPath l r)} [IsProbabilityMeasure J]
        {S : (Fin n → ℝ) → ℝ},
        x ∈ Icc ζ (1-ζ) → ζ ≤ l → r ≤ 1-ζ → WindowGrid T (G n/T) x R t → 0 < k →
        StrongWindow f n l r C (L/T) (L/T) J → allowed n x S →
        WindowGapBound f n (G n) l r x ε (g n) S J

def FixedGap (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) (G : ℕ → ℝ) (ζ R : ℝ) :=
  UniformGap f G ζ R (fun n _ => g n) (fun n x S => S = fun _ => deriv (g n) x)

def ReflectedGap (f : ℝ → ℝ) (b G : ℕ → ℝ) (ζ R : ℝ) :=
  UniformGap f G ζ R (fun n => kernelPilot (b n))
    (fun n x S => ∃ χ, LocalCutoff ζ x χ ∧ S = cutSlope χ (b n) x)

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G b : ℕ → ℝ} {ζ R D : ℝ}

private theorem fixed_bin {Ω : Type*} [MeasurableSpace Ω] {M : Ω → ℝ → ℝ} {a c : ℝ}
    {q : ℝ → ℝ} (hac : a < c) (h : ContinuousOn q (Icc a c))
    (ha : Measurable fun z => M z a) (hc : Measurable fun z => M z c) :
    Measurable fun z => histogramFee (M z) q 0 a c := by
  have eq := fun z => sub_eq_iff_eq_add.mp (cost_bin_change (fun _ => 0) (M z) hac h)
  simp_rw [eq]
  fun_prop

private theorem fixed_meas {n k : ℕ} {l r x G : ℝ} {t : Fin (k+1) → Icc l r}
    (ht : WindowGrid (cubeTime n) (G/cubeTime n) x R t) (hk : 0 < k)
    (f : ℝ → ℝ) {g : ℝ → ℝ} (hg : BoundedSlope 0 1 D g) (s : ℝ) :
    Measurable (windowGap f n G l r x (fun _ => g) (fun _ => s)) := by
  obtain ⟨hs,hl,hr⟩ := ht.endpoints
  unfold windowGap
  refine measurable_const.mul ?_
  refine measurable_countGap (U := fun z : (Fin n → ℝ) × WindowPath l r =>
    histogramFee (leftCDF z.1) g 0) (V := fun z =>
      histogramFee (stepGaussian f (cubeTime n) z.2) (stepLine f x s) 0)
    hs hl hr (ht.length_bound hk).1 ?_ ?_
  · intro a ha c hc hac
    have h := hg.cont.mono (Icc_subset_Icc (ht.left.trans ha.2.1) (hc.2.2.trans ht.right))
    exact fixed_bin (Ω := (Fin n → ℝ) × WindowPath l r) (q := g) (M := fun z => leftCDF z.1) hac h
      ((measurable_leftCDF_at (n := n) a).comp measurable_fst)
      ((measurable_leftCDF_at (n := n) c).comp measurable_fst)
  · intro a _ c _ hac
    have hm (u : ℝ) : Measurable (fun z : (Fin n → ℝ) × WindowPath l r =>
        stepGaussian f (cubeTime n) z.2 u) := by
      unfold stepGaussian
      split <;> exact Continuous.measurable (by fun_prop)
    exact fixed_bin (Ω := (Fin n → ℝ) × WindowPath l r) (q := stepLine f x s)
      (M := fun z => stepGaussian f (cubeTime n) z.2)
      hac (by unfold stepLine; fun_prop) (hm a) (hm c)

theorem fixed_gap {g : ℕ → ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hfine : Tendsto (fun n => G n/cubeTime n) atTop atTop)
    (hu : Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5)*(log (n:ℝ)/cubeTime n)) atTop (𝓝 0))
    (hz : 0 < ζ) (hR : 0 < R) (hd : ∀ᶠ n in atTop, BoundedSlope 0 1 D (g n))
    (hosc : TieFixedOscillation g G ζ R) :
    FixedGap f g G ζ R := by
  have hg := tie_regime hfine hu
  obtain ⟨_,hD⟩ := hd.exists
  have hcouple := tie_coupling (smooth_h1_density hf (fun _ h => (hp _ h).le)) hR
  obtain ⟨ω,hω,ho,hsl⟩ := tie_pilot_fixed f hd hg hz hR hosc
  refine ⟨hcouple,fun C hC L hL ε he => ?_⟩
  obtain ⟨δ,hδ,h⟩ := tie_window hf hp hC hL hR hD.nonneg hg hω hu ho he
  filter_upwards [h,hsl δ hδ,hd,fixed_single_window hf.continuousOn hR.le hδ]
    with n hn hs hd' ha
  intro T k x l r t J _ S hx hl hr ht hk hj hS
  subst S
  have hu' := hs hx hl (ht.length_bound hk).1.le hr ht.lower ht.upper
  refine hn ht hk hj hu' ?_ (fixed_meas ht hk f hd' _)
  have hw' : ∀ y ∈ Ico l r, |x-y| ≤ R/cubeTime n := fun y hy =>
    abs_le.mpr ⟨by linarith only [ht.upper,hy.2],by linarith only [ht.lower,hy.1]⟩
  exact (ha measurableSet_Ico hw' _).disintegrate measurableSet_Ico measurable_const hj.record

theorem reflected_gap (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hfine : Tendsto (fun n => G n/cubeTime n) atTop atTop)
    (hu : Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5)*(log (n:ℝ)/cubeTime n)) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝[>] 0)) (hlog : Tendsto (fun n => b n * log (n:ℝ)) atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop)
    (hz : 0 < ζ) (hR : 0 < R) (hosc : TieOscillation f b G ζ R) :
    ReflectedGap f b G ζ R := by
  have hg := tie_regime hfine hu
  have hp' := fun u h => (hp u h).le
  have hcouple := tie_coupling (smooth_h1_density hf hp') hR
  obtain ⟨D,hD,ω,hω,ho,hsl⟩ := tie_pilot_reflected hf hp' hb hlog hnb hg hu hz hR hosc
  refine ⟨hcouple,fun C hC L hL ε he => ?_⟩
  obtain ⟨δ,hδ,h⟩ := tie_window hf hp hC hL hR hD hg hω hu ho he
  filter_upwards [h,hsl δ hδ,tie_agreement hf.continuousOn hp hb (local_bandwidth hnb)
    hz hR.le hδ] with n hn hs ha
  intro T k x l r t J _ S hx hl hr ht hk hj hS
  obtain ⟨χ,hχ,rfl⟩ := hS
  have hlr := (ht.length_bound hk).1
  have hu' := hs hx hχ hl hlr.le hr ht.lower ht.upper
  obtain ⟨hfin,h₁,h₂⟩ := ht.endpoints
  exact hn ht hk hj hu' ((ha hx ht.lower ht.upper hj).2 χ hχ)
    (measurable_const.mul (measurable_window_countGap hfin h₁ h₂ hlr f T x
      (measurable_kernelPilot _) hu'.1))

theorem fifth_gap {L : ℝ≥0} {a : ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) (hg : SampleRegime cubeTime G) (ha : a < 22/51)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a) (hz : 0 < ζ) (hR : 0 < R) :
    ReflectedGap f b G ζ R := by
  obtain ⟨hu,ho⟩ := tie_fifth_rates hf (fun _ h => (hp _ h).le) hl hb hg ha hG hz hR
  exact reflected_gap hf hp hg.fine hu hb.bandwidth.1 hb.log_small hb.bandwidth.2 hz hR ho

end OracleCount.GridCone
