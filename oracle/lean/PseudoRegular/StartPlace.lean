module

public import PseudoRegular.StartCount
import Mathlib.Tactic

/-! # From a local price lower bound to placement of near optimizers -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot AlmostSure
open BudgetPilot (Rule)

variable {f : ℝ → ℝ} {l t u v : ℝ} {K : ℕ → ℕ} {B : Rule}

def startsIn (u v : ℝ) (b : Bins) : ℕ :=
  ((runStarts b).filter fun e => u ≤ e.1 ∧ e.1 < v).card

def localG (f : ℝ → ℝ) (u v s : ℝ) :=
  ∫ x in Ico u v, runD (ext f) (runSlope f) s x ∂unitVol

/-- A uniform lower bound with price s on [u,v) and price t elsewhere.
The random error can depend on the prices and interval. -/
def LocalLower (f : ℝ → ℝ) (u v t : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ D : (Fin n → ℝ) → ℝ, Integrable D (sampleLaw f n) ∧ (∀ X, 0 ≤ D X) ∧
      (∫ X, D X ∂sampleLaw f n) ≤ ε ∧ ∀ X b, FreePartition b →
      runG f t + (localG f u v s - localG f u v t) ≤
        (n:ℝ)^(2/3:ℝ) * histLoss f X b + t * ((runs b:ℝ)/scale n) +
          (s-t) * ((startsIn u v b:ℝ)/scale n) + D X

/-- Only two deterministic perturbations are needed for each tolerance.
Mean near-optimality is enough because the loss enters both bounds with the same sign. -/
theorem starts_place_l1 (h : H1Density f) (hk : CriticalRatio K l)
    (ht : 0 < t) (hm : ∀ s, 0 ≤ s → runG f s - l*s ≤ runG f t - l*t)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (low : LocalLower f u v t)
    (hf : ∀ᶠ n in atTop, ∀ X, FreePartition (B n (K n) X) ∧ runs (B n (K n) X) ≤ K n)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n (K n) X)) (sampleLaw f n))
    (ho : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (B n (K n) X) ∂sampleLaw f n) atTop (𝓝 (capG f l))) :
    Tendsto (fun n : ℕ => ∫ X, |(startsIn u v (B n (K n) X):ℝ) / scale n -
      ∫ x in u..v, startDens f t x| ∂sampleLaw f n) atTop (𝓝 0) := by
  have := h.prob
  have hd := (start_deriv h.dens ht (Ico u v)).2
  rw [startDens_part f t hu huv hv] at hd
  let m := ∫ x in u..v, startDens f t x
  change HasDerivAt (localG f u v) m t at hd
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨η,hη,hηt,_,hp,hq⟩ := Budget.slope_step hd ht (show 0 < ε/4 by positivity)
  have he' : 0 < ε*η/8 := by positivity
  have hh := ho.add (hk.const_mul t)
  rw [capG_eq ht.le hm, show runG f t - l*t + t*l = runG f t by ring] at hh
  filter_upwards [hf,hi,eventually_gt_atTop 0, low (t+η) (by positivity) _ he',
    low (t-η) (by linarith) _ he', hh.eventually_lt_const (lt_add_of_pos_right _ he')]
    with n hb hn hn' h₁ h₂ hnlim
  obtain ⟨D,iD,pD,eD,dD⟩ := h₁
  obtain ⟨E,iE,pE,eE,dE⟩ := h₂
  let r := (n:ℝ)^(2/3:ℝ)
  let c := t*((K n:ℝ)/scale n) - runG f t + ε/4*η
  have ia := hn.const_mul r
  have ib := ia.add (integrable_const c)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  refine lt_of_le_of_lt (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (((ib.add iD).add iE).div_const η) (ae_of_all _ fun X => ?_)) ?_
  · have h1 := dD X _ (hb X).1
    have h2 := dE X _ (hb X).1
    have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (show (runs (B n (K n) X):ℝ) ≤ K n by exact_mod_cast (hb X).2) (scale_pos hn').le) ht.le
    simp only [Pi.add_apply]
    rw [le_div_iff₀ hη, ← abs_of_pos hη, ← abs_mul, abs_le]
    unfold c r
    change -_ ≤ ((startsIn u v (B n (K n) X):ℝ) / scale n - m) * η ∧ _
    constructor <;> linarith [pD X,pE X]
  · rw [integral_div, integral_add' (ib.add iD) iE, integral_add' ib iD,
      integral_add' ia (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul, div_lt_iff₀ hη]
    unfold c r
    linarith


theorem starts_place_prob (h : H1Density f) (hk : CriticalRatio K l)
    (ht : 0 < t) (hm : ∀ s, 0 ≤ s → runG f s - l*s ≤ runG f t - l*t)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (low : LocalLower f u v t)
    (hc : ∀ n k, CountableRule (B n k))
    (hf : ∀ᶠ n in atTop, ∀ X, FreePartition (B n (K n) X) ∧ runs (B n (K n) X) ≤ K n)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n (K n) X)) (sampleLaw f n))
    (ho : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (B n (K n) X) ∂sampleLaw f n) atTop (𝓝 (capG f l))) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | ε ≤ |(startsIn u v (B n (K n) X):ℝ) / scale n -
        ∫ x in u..v, startDens f t x|}) atTop (𝓝 0) := by
  intro ε he
  have := h.prob
  let m := ∫ x in u..v, startDens f t x
  have hu' := (starts_place_l1 h hk ht hm hu huv hv low hf hi ho).div_const ε
  rw [zero_div] at hu'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hf,eventually_gt_atTop 0] with n hb hn
  have hs := scale_pos hn
  have hh : Integrable (fun X => |(startsIn u v (B n (K n) X):ℝ) / scale n - m|)
      (sampleLaw f n) := by
    apply Integrable.of_bound ((hc n (K n)).measurable_comp
      (φ := fun _ b => |(startsIn u v b:ℝ)/scale n-m|) (fun _ => measurable_const)).aestronglyMeasurable
      ((K n:ℝ)/scale n + |m|)
    refine ae_of_all _ fun X => ?_
    rw [Real.norm_eq_abs,abs_abs]
    have hb' : startsIn u v (B n (K n) X) ≤ K n :=
      (Finset.card_filter_le _ _).trans (hb X).2
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (startsIn u v (B n (K n) X):ℝ)/scale n)]
    gcongr
  rw [le_div_iff₀ he,mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hh ε

end OracleCount.PseudoRegular
