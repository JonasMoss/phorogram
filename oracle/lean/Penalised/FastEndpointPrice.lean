module
public import Penalised.FastEndpointShort
import Mathlib.Tactic

/-! Selected short counts at the proposed price. The result at this
scale concerns actual fitted endpoints, before converting counts into
divergence. It does not assert that this price minimizes risk. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EndpointPrice
open Real Set Filter Topology MeasureTheory ScanSampleRate GeneralPilot HaarRisk
open EventMeas ScanPooled ScanBlocks RawSmooth EndpointSqueeze EndpointShort

variable {N : ℕ → ℕ} {L h w t : ℕ → ℝ} {f F v : ℝ → ℝ}
  {p q α b U s T M β : ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}

def price (L t : ℝ) := L + 11/3 * log L + t
def offset (L t : ℝ) := 2*log L + t

theorem threshold_eq (L t : ℝ) : ScanBlocks.threshold L (offset L t) 0 = price L t := by
  unfold ScanBlocks.threshold offset price
  ring

theorem rare_eq {L : ℝ} (hL : 0 < L) (t : ℝ) : rare (offset L t) = rare t / L := by
  unfold rare offset
  rw [show -(2*log L+t)/2 = -t/2-log L by ring,exp_sub,exp_log hL]

theorem normalise {h L t X A : ℝ} (hL : 0 < L) :
    (h*X-rare (offset L t)*A)/(rare (offset L t)+1/L) =
      (h*L*X-rare t*A)/(1+rare t) := by
  rw [rare_eq hL]
  have hp : 0 < rare t := exp_pos _
  field_simp
  ring

theorem offset_small (hL : Tendsto L atTop atTop)
    (hz : Tendsto (fun i => t i/L i) atTop (𝓝 0)) :
    Tendsto (fun i => offset (L i) (t i)/L i) atTop (𝓝 0) := by
  have hl : Tendsto (fun i => log (L i)/L i) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  simpa only [offset,add_div,mul_div_assoc,mul_zero,add_zero] using (hl.const_mul 2).add hz

variable (reg : Regime atTop N L h w)
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β)
    (piece : Piece f F p q b U s T M β) (hpq : p ≤ q)
    (obs : ∀ᶠ i in atTop, Observable (fit i) (data f (N i)))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (w i) 1 (criterion α (price (L i) (t i)) X) (fit i X))

include reg ha hb hu hs hf hfu hT hM hβ piece hpq obs hfit

theorem weighted (hv : ContinuousOn v (Icc p q)) (hw : ∀ y ∈ Icc p q, 0 ≤ v y)
    (hx : Tendsto (fun i => offset (L i) (t i)) atTop atTop)
    (hz : Tendsto (fun i => t i/L i) atTop (𝓝 0)) :
    Tendsto (fun i => (h i*L i*starts f (fit i) (h i) (L i) p q v -
      rare (t i)*intensity v p q)/(1+rare (t i))) atTop (𝓝 0) := by
  have hfit' : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (w i) 1 (criterion α (ScanBlocks.threshold (L i) (offset (L i) (t i)) 0) X)
        (fit i X) := by simpa only [threshold_eq]
  have h' := EndpointShort.mean reg hx (offset_small reg.level hz) ha hb hu hs hf hfu
    hT hM hβ piece hpq hv hw obs hfit'
  refine h'.congr' ?_
  filter_upwards [reg.level.eventually (eventually_gt_atTop 0)] with i hi
  exact normalise hi

theorem power {γ : ℝ} (hx : Tendsto (fun i => offset (L i) (t i)) atTop atTop)
    (hz : Tendsto (fun i => t i/L i) atTop (𝓝 0)) :
    let v := fun y => (ext f y)^γ
    Tendsto (fun i => (h i*L i*starts f (fit i) (h i) (L i) p q v -
      exp (-t i/2)*intensity v p q)/(1+exp (-t i/2))) atTop (𝓝 0) := by
  intro v
  have hp (y) (hy : y ∈ Icc p q) := hb.trans_le (piece.lower y hy)
  have hv : ContinuousOn v (Icc p q) :=
    piece.cont.continuousOn.rpow_const (fun y hy => Or.inl (hp y hy).ne')
  exact weighted reg ha hb hu hs hf hfu hT hM hβ piece hpq obs hfit hv
    (fun y hy => (rpow_pos_of_pos (hp y hy) γ).le) hx hz

theorem fixed {γ t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀)) :
    let v := fun y => (ext f y)^γ
    Tendsto (fun i => h i*L i*starts f (fit i) (h i) (L i) p q v)
      atTop (𝓝 (exp (-t₀/2)*intensity v p q)) := by
  intro v
  have hx : Tendsto (fun i => offset (L i) (t i)) atTop atTop := by
    have hl := tendsto_log_atTop.comp reg.level
    refine tendsto_atTop_mono' _ ?_ hl
    filter_upwards [hl.eventually (eventually_ge_atTop (1-t₀)),
      ht.eventually (lt_mem_nhds (sub_lt_self t₀ one_pos))] with i hi hj
    change 1-t₀ ≤ log (L i) at hi
    change log (L i) ≤ 2 * log (L i) + t i
    linarith only [hi,hj]
  have h₀ := power (γ := γ) reg ha hb hu hs hf hfu hT hM hβ piece hpq obs hfit hx
    (ht.div_atTop reg.level)
  have he : Tendsto (fun i => exp (-t i/2)) atTop (𝓝 (exp (-t₀/2))) :=
    (Real.continuous_exp.tendsto _).comp (ht.neg.div_const 2)
  have ht' := (h₀.mul (he.const_add 1)).add (he.mul_const (intensity v p q))
  rw [zero_mul,zero_add] at ht'
  refine ht'.congr fun i => ?_
  rw [div_mul_cancel₀ _ (by positivity),sub_add_cancel]

end OracleCount.Penalised.Extreme.Fast.EndpointPrice
