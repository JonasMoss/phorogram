module
public import Penalised.FastMarkedSlope
import Mathlib.Tactic

/-! Short-bin risk on a single slope throughout the diverging-offset range. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedLimit
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate GeneralPilot HaarRisk RawSmooth ScanBlocks EndpointSqueeze
open scoped Classical

variable {V ρ X Y D : ℕ → ℝ} {K A B : ℝ}

private theorem squeeze (hV : Tendsto V atTop atTop) (hp : ∀ i, 0 < ρ i) (hK : 0 < K)
    (hx : Tendsto (fun i => (X i-ρ i*A)/(ρ i+1/V i)) atTop (𝓝 0))
    (hy : Tendsto (fun i => (Y i-ρ i*B)/(ρ i+1/V i)) atTop (𝓝 0))
    (hc : ∀ ε ∈ Ioc (0:ℝ) 1, ∃ r : ℕ → ℝ, Tendsto (fun i => V i*r i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, |D i-Y i| ≤ ε*K*X i + r i) :
    Tendsto (fun i => (D i-ρ i*B)/(ρ i+1/V i)) atTop (𝓝 0) := by
  have hz : Tendsto (fun i => (D i-Y i)/(ρ i+1/V i)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    let ε := min 1 (δ/2/(K*(1+|A|)))
    have he : ε ∈ Ioc (0:ℝ) 1 := ⟨by unfold ε; positivity,min_le_left ..⟩
    have ht := (le_div_iff₀ (by positivity : 0 < K*(1+|A|))).mp
      (show ε ≤ δ/2/(K*(1+|A|)) from min_le_right ..)
    obtain ⟨r,hr,he'⟩ := hc ε he
    filter_upwards [hV.eventually (eventually_gt_atTop 0),he',
      hx.eventually (gt_mem_nhds zero_lt_one),
      hr.eventually (gt_mem_nhds (half_pos hδ))] with i hL hd hi hr'
    have hρ := hp i
    have hM : 0 < ρ i+1/V i := by positivity
    have hbound : X i ≤ (1+|A|)*(ρ i+1/V i) := by
      have h₁ := (div_lt_iff₀ hM).mp hi
      have h₂ := mul_le_mul_of_nonneg_left (le_abs_self A) hρ.le
      linarith only [h₁,h₂,show 0 ≤ |A| * (1/V i) by positivity]
    have h₃ : r i < δ/2*(ρ i+1/V i) := by
      have h₁ := (lt_div_iff₀ hL).mpr (show r i*V i < δ/2 by rwa [mul_comm])
      rw [mul_add,← mul_div_assoc,mul_one]
      exact h₁.trans_le (le_add_of_nonneg_left (by positivity))
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hM,div_lt_iff₀ hM]
    have h₄ := mul_le_mul_of_nonneg_left hbound (mul_nonneg he.1.le hK.le)
    have h₅ := mul_le_mul_of_nonneg_right ht hM.le
    linarith only [h₃,h₄,h₅,hd]
  have ht := hz.add hy
  rw [add_zero] at ht
  exact ht.congr (fun i => by rw [← add_div]; ring)

variable {N : ℕ → ℕ} {H W x t : ℕ → ℝ} {f F g : ℝ → ℝ}
  {p q α γ b U s T M β R : ℝ} {J : Set ℝ}
  {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}

variable (reg : Regime atTop N V H W) (hf : H1Density f)
    (P : MarkedCell.Model (ext f) g b U R) (hg : 0 ≤ γ) (ha : 0 ≤ α)
    (hs : 0 < s) (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β)
    (piece : Piece f F p q b U s T M β) (hpq : p ≤ q)
    (hJ : MeasurableSet J) (hj : Ioo p q ⊆ J) (hj' : J ⊆ Icc p q)
    (obs : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (data f (N i)))
include reg hf P hg ha hs hT hM hβ piece hpq hJ hj hj' obs

theorem mean (hx : Tendsto x atTop atTop) (hz : Tendsto (fun i => x i/V i) atTop (𝓝 0))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (ScanBlocks.threshold (V i) (x i) 0) X) (fit i X)) :
    let v := fun y => (ext f y)^γ
    Tendsto (fun i => (expected γ (ext f) (data f (N i)) (fit i) (H i) (V i) J -
      rare (x i)*intensity v p q)/(rare (x i)+1/V i)) atTop (𝓝 0) := by
  intro v
  have hv : ContinuousOn v (Icc p q) :=
    piece.cont.continuousOn.rpow_const (fun y hy => Or.inl (P.pos.trans_le (piece.lower y hy)).ne')
  have hU := P.pos.trans_le P.ordered
  have hw := EndpointShort.mean reg hx hz ha P.pos P.ordered hs hf P.slopes hT hM hβ piece hpq
    hv (fun y hy => (rpow_pos_of_pos (P.pos.trans_le (piece.lower y hy)) γ).le) obs hfit
  have hu := EndpointShort.mean (v := fun _ => 1) reg hx hz ha P.pos P.ordered hs hf P.slopes
    hT hM hβ piece hpq continuousOn_const (fun _ _ => zero_le_one) obs hfit
  have hst : ShapeSeparation.Steep (ext f) p q s := by
    intro y hy
    refine ⟨_,piece.ext_deriv y hy,?_⟩
    rw [← sq_abs (F y)]
    exact pow_le_pow_left₀ hs.le (piece.steep y (Ioo_subset_Icc_self hy)) 2
  refine squeeze reg.level (fun i => exp_pos _) (by positivity : 0 < 3+U^γ) hu hw ?_
  intro ε he
  have obs' : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (data (ext f) (N i)) := by
    simpa only [data,hf.law_ext]
  have hfit' : ∀ᶠ i in atTop, ∀ᵐ X ∂data (ext f) (N i),
      NearMax (W i) 1 (criterion α (ScanBlocks.threshold (V i) (x i) 0) X) (fit i X) := by
    simpa only [data,hf.law_ext]
  obtain ⟨u,hu,hc⟩ := MarkedSlope.approximation reg P hg ha (ScanBlocks.threshold_ratio reg.level hz 0)
    hs piece.left piece.right hst hJ hj hj' obs' hfit' he
  replace hc := hc.mono fun _ h => h.1.trans h.2
  have hdata (n) : data (ext f) n = data f n := by rw [data,hf.law_ext]
  refine ⟨u,hu,?_⟩
  simpa only [hdata,MarkedMean.mean_eq] using hc

/-- The critical price window, with arbitrary deterministic sublinear
offsets for which 2 log L + t diverges to positive infinity. -/
theorem price (hx : Tendsto (fun i => EndpointPrice.offset (V i) (t i)) atTop atTop)
    (hz : Tendsto (fun i => t i/V i) atTop (𝓝 0))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (EndpointPrice.price (V i) (t i)) X) (fit i X)) :
    let v := fun y => (ext f y)^γ
    Tendsto (fun i => (V i*expected γ (ext f) (data f (N i)) (fit i) (H i) (V i) J -
      exp (-t i/2)*intensity v p q)/(1+exp (-t i/2))) atTop (𝓝 0) := by
  intro v
  have hfit' : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (ScanBlocks.threshold (V i)
        (EndpointPrice.offset (V i) (t i)) 0) X) (fit i X) := by
    simpa only [EndpointPrice.threshold_eq]
  have ht := mean reg hf P hg ha hs hT hM hβ piece hpq hJ hj hj' obs hx
    (EndpointPrice.offset_small reg.level hz) hfit'
  refine ht.congr' ?_
  filter_upwards [reg.level.eventually (eventually_gt_atTop 0)] with i hi
  rw [EndpointPrice.rare_eq hi]
  unfold rare v
  field_simp
  ring

end OracleCount.Penalised.Extreme.Fast.MarkedLimit
