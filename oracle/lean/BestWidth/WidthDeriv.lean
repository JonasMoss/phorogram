module
public import BestWidth.PriceSlope
public import BestWidth.WidthStrict
import Mathlib.Tactic

/-! The best score has continuous derivatives in the width and in the price. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {δ p : ℝ}

/-- The limiting mean number of bins per unit of length, for slope one, least width δ and price p. -/
def binRate (δ p : ℝ) : ℝ := countRate (δ^(3/2:ℝ)) p/δ

/-- **The price derivative of the best score is minus the number of bins.** -/
theorem price_deriv (δ : ℝ) (hp : 0 < p) : HasDerivAt (bestScore δ) (-binRate δ p) p := by
  have := (H_price_deriv (δ^(3/2:ℝ)) hp.ne').neg.div_const δ
  rwa [neg_div] at this

theorem price_binRate_continuous : ContinuousOn (fun z : ℝ × ℝ => z.2*binRate z.1 z.2) region :=
  (scaled_continuous (L := fun z => z.2*countRate z.1 z.2) price_count_continuous).congr
    fun z _ => by simp only [binRate]; ring

/-- Positive widths and positive prices. -/
def quadrant : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2}

theorem binRate_continuous : ContinuousOn (fun z : ℝ × ℝ => binRate z.1 z.2) quadrant := by
  have h := (price_binRate_continuous.mono (fun z hz => ⟨hz.1,hz.2.le⟩ : quadrant ⊆ region)).div
    continuousOn_snd (fun z hz => ne_of_gt (And.right hz))
  refine h.congr fun z hz => ?_
  exact (mul_div_cancel_left₀ _ (ne_of_gt (And.right hz))).symm

/-- **The width derivative of the best score**: 2δ ∂S/∂δ = S - 3R + 3p·(number of bins). -/
theorem width_deriv (hδ : 0 < δ) (hp : 0 ≤ p) : HasDerivAt (fun d => bestScore d p)
    ((bestScore δ p-3*unitRisk δ p+3*(p*binRate δ p))/(2*δ)) δ := by
  have h1 := risk_curve hδ hp
  set b : ℝ → ℝ := fun d => p*(d/δ)^(3/2:ℝ)
  have hb : HasDerivAt b (3*p/(2*δ)) δ := by
    have := (((hasDerivAt_id' δ).div_const δ).rpow_const (p := (3/2:ℝ))
      (Or.inl (by rw [div_self hδ.ne']; exact one_ne_zero))).const_mul p
    rw [div_self hδ.ne',Real.one_rpow] at this
    exact this.congr_deriv (by field_simp)
  have hb0 : b δ = p := by simp only [b]; rw [div_self hδ.ne',Real.one_rpow,mul_one]
  suffices h : HasDerivAt (fun d => bestScore d p-bestScore d (b d)) (binRate δ p*(3*p/(2*δ))) δ by
    refine ((h1.add h).congr_of_eventuallyEq (Eventually.of_forall fun d => ?_)).congr_deriv (by ring)
    simp only [Pi.add_apply,b]; ring
  rcases hp.eq_or_lt with h0|h0
  · subst h0
    simpa [b] using hasDerivAt_const δ (0:ℝ)
  set c := binRate δ p
  have key (d : ℝ) (hd : 0 < d) : |bestScore d p-bestScore d (b d)-c*(b d-p)| ≤
      (|binRate d p-c|+|binRate d (b d)-c|) * |b d-p| := by
    have hbd : 0 < b d := mul_pos h0 (Real.rpow_pos_of_pos (div_pos hd hδ) _)
    have t1 := div_le_div_of_nonneg_right (price_tangent (d^(3/2:ℝ)) h0 hbd.le) hd.le
    have t2 := div_le_div_of_nonneg_right (price_tangent (d^(3/2:ℝ)) hbd h0.le) hd.le
    have e1 : bestScore d p-bestScore d (b d) ≤ binRate d p*(b d-p) := by
      unfold bestScore binRate
      calc _ = H (d^(3/2:ℝ)) (b d) 0/d-H (d^(3/2:ℝ)) p 0/d := by ring
        _ ≤ (H (d^(3/2:ℝ)) p 0+countRate (d^(3/2:ℝ)) p*(b d-p))/d-H (d^(3/2:ℝ)) p 0/d := by linarith
        _ = _ := by ring
    have e2 : binRate d (b d)*(b d-p) ≤ bestScore d p-bestScore d (b d) := by
      unfold bestScore binRate
      calc _ = H (d^(3/2:ℝ)) (b d) 0/d-(H (d^(3/2:ℝ)) (b d) 0+countRate (d^(3/2:ℝ)) (b d)*(p-b d))/d := by ring
        _ ≤ H (d^(3/2:ℝ)) (b d) 0/d-H (d^(3/2:ℝ)) p 0/d := by linarith
        _ = _ := by ring
    have a1 := le_abs_self ((binRate d p-c)*(b d-p))
    have a2 := neg_abs_le ((binRate d (b d)-c)*(b d-p))
    rw [abs_mul] at a1 a2
    have n1 : 0 ≤ |binRate d p-c| * |b d-p| := by positivity
    have n2 : 0 ≤ |binRate d (b d)-c| * |b d-p| := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have zero : HasDerivAt (fun d => bestScore d p-bestScore d (b d)-c*(b d-p)) 0 δ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hopen : quadrant ∈ 𝓝 ((δ,p):ℝ × ℝ) :=
      ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hδ,h0⟩
    have hc : Tendsto (fun z : ℝ × ℝ => binRate z.1 z.2) (𝓝 (δ,p)) (𝓝 c) :=
      (binRate_continuous.continuousAt hopen).tendsto
    have hid : Tendsto (fun d : ℝ => d) (𝓝[≠] δ) (𝓝 δ) := tendsto_id.mono_left nhdsWithin_le_nhds
    have l1 := (hc.comp (hid.prodMk_nhds (tendsto_const_nhds (x := p)))).sub_const c
    have l2 := (hc.comp (hid.prodMk_nhds (by
      have := hb.continuousAt.tendsto; rw [hb0] at this; exact this.mono_left nhdsWithin_le_nhds))).sub_const c
    have l3 := (hasDerivAt_iff_tendsto_slope.mp hb).abs
    have l := (l1.abs.add l2.abs).mul l3
    rw [sub_self,abs_zero,add_zero,zero_mul] at l
    refine squeeze_zero_norm' ?_ l
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hδ)] with d hne hd
    have k := key d hd
    rw [slope_def_field,slope_def_field,hb0,sub_self,sub_self,mul_zero,sub_zero,sub_zero,Real.norm_eq_abs,
      abs_div,abs_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right k (abs_nonneg _)
  refine ((zero.add ((hb.sub_const p).const_mul c)).congr_of_eventuallyEq
    (Eventually.of_forall fun d => ?_)).congr_deriv (by ring)
  simp only [Pi.add_apply]; ring

/-- **The width derivative is continuous in the width and the price**, down to price zero. -/
theorem width_deriv_continuous : ContinuousOn (fun z : ℝ × ℝ => deriv (fun d => bestScore d z.2) z.1) region := by
  have h1 : ContinuousOn (fun z : ℝ × ℝ => bestScore z.1 z.2) region :=
    (scaled_continuous (L := fun z => H z.1 z.2 0) (H_continuous (by norm_num))).neg.congr
      fun z _ => by simp only [bestScore,Pi.neg_apply]; ring
  have h3 := ((h1.sub (unitRisk_continuous.const_mul 3)).add (price_binRate_continuous.const_mul 3)).div
    (continuousOn_fst.const_mul 2) (fun z hz => mul_ne_zero two_ne_zero (ne_of_gt hz.1))
  exact h3.congr fun z hz => (width_deriv hz.1 hz.2).deriv

/-- **The best score plus three times the price of its bins is less than three times the loss.** -/
theorem score_lt_risk (hδ : 0 < δ) (hp : 0 ≤ p) :
    bestScore δ p+3*(p*binRate δ p) < 3*unitRisk δ p := by
  have h := width_deriv_neg hδ hp (width_deriv hδ hp)
  rw [div_lt_iff₀ (by positivity),zero_mul] at h
  linarith

/-- The derivative in the price is the number of bins of the exact fits: they have, on average, about
binRate δ p bins per unit of length. Here n units of the fit are nδ units of length at slope one. -/
theorem binRate_limit (δ : ℝ) (hp : 0 < p) (l : ℕ → Path → List Bin)
    (hl : ∀ n : ℕ, ∀ᵐ W ∂wiener, Tiles 0 n (l n W) ∧
      total (cost W (δ^(3/2:ℝ)) p 0) (l n W) = value (δ^(3/2:ℝ)) p 0 n W) :
    Tendsto (fun n : ℕ => (∫ W, ((l n W).length:ℝ) ∂wiener)/(n*δ)) atTop (𝓝 (binRate δ p)) := by
  refine ((count_limit _ hp.ne' l hl).div_const δ).congr fun n => ?_
  rw [div_div]

end OracleCount.BestWidth
