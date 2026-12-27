module
public import Penalised.FastMarkedSplit
public import Penalised.FastRiskTransfer
import Mathlib.Tactic

/-! The short-bin law removes one stochastic input from the price comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedResponse
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate MarkedPieces MarkedRisk MarkedSplit CurveAudit
open scoped Classical

variable {A c : ℝ} {t L h W : ℕ → ℝ}

def scale (A c t : ℝ) := 1+|t-offsetStar A c|+A*exp (-t/2)

private theorem adjust {u v k : ℕ → ℝ} {C : ℝ}
    (hu : Tendsto (fun i => u i / k i) atTop (𝓝 0))
    (hk : ∀ i, 0 < k i) (hv : ∀ i, 0 < v i) (hc : ∀ i, k i ≤ C*v i) :
    Tendsto (fun i => u i/v i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero] at hu ⊢
  have hx := hu.mul_const C
  rw [zero_mul] at hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,abs_div,abs_of_pos (hk i),abs_of_pos (hv i)]
  have := hk i
  have := hv i
  field_simp
  exact (mul_le_mul_of_nonneg_left (hc i) (abs_nonneg (u i))).trans_eq (by ring)

private theorem transfer {R H S : ℕ → ℝ} (ha : 0 < A)
    (hs : Tendsto (fun i => (S i-exp (-t i/2)*A)/(1+exp (-t i/2))) atTop (𝓝 0))
    (hs' : Tendsto (fun i => S i - R i + H i) atTop (𝓝 (A*exp (-offsetStar A c/2)))) :
    Tendsto (fun i =>
      (offsetRisk A c (t i) - offsetRisk A c (offsetStar A c) - R i) / scale A c (t i) +
      (H i-c*(t i-offsetStar A c))/scale A c (t i)) atTop (𝓝 0) := by
  have hp (i) : 0 < scale A c (t i) := by unfold scale; positivity
  have h₁ := adjust (v := fun i => scale A c (t i)) (C := 1+1/A) hs
    (fun _ => by positivity) hp (fun i => by
      have ha' := abs_nonneg (t i-offsetStar A c)
      unfold scale
      field_simp
      nlinarith only [ha,ha',mul_nonneg ha.le ha',mul_pos (sq_pos_of_pos ha) (exp_pos (-(t i/2)))])
  have h₂ := adjust (v := fun i => scale A c (t i)) (k := fun _ => 1) (C := 1)
    (u := fun i => S i-R i+H i-A*exp (-offsetStar A c/2))
    (by simpa only [div_one,sub_self] using hs'.sub_const (A*exp (-offsetStar A c/2)))
    (fun _ => zero_lt_one) hp (fun i => by
      unfold scale
      rw [one_mul]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (by positivity))
  have he := h₂.sub h₁
  rw [sub_zero] at he
  refine he.congr fun i => ?_
  simp only [scale,offsetRisk,← sub_div,← add_div]
  ring

variable {D S : Bins} {f : ℝ → ℝ} {α γ b U : ℝ}
    {N : ℕ → ℕ} {fit ref : (i : ℕ) → (Fin (N i) → ℝ) → Bins}

def difference (R : {n : ℕ} → ((Fin n → ℝ) → Bins) → ℝ → ℝ → ℝ)
    (h L : ℕ → ℝ) (fit ref : (i : ℕ) → (Fin (N i) → ℝ) → Bins) (i : ℕ) :=
  L i * (R (fit i) (h i) (L i) - R (ref i) (h i) (L i))

/-- The sum of the full profile error and the signed long-bin error vanishes.
This also allows one-sided bounds on the latter. -/
theorem residual (reg : Regime atTop N L h W) (hf : H1Density f)
    (P : Conditions f D S b U) (hS : S.Nonempty) (hg : 0 ≤ γ) (ha : 0 ≤ α)
    (c : ℝ) (hx : Tendsto (fun i => EndpointPrice.offset (L i) (t i)) atTop atTop)
    (hz : Tendsto (fun i => t i/L i) atTop (𝓝 0))
    (obs : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (data f (N i)))
    (obs' : ∀ᶠ i in atTop, EventMeas.Observable (ref i) (data f (N i)))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (EndpointPrice.price (L i) (t i)) X) (fit i X))
    (href : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i), NearMax (W i) 1
      (criterion α (EndpointPrice.price (L i) (offsetStar (amplitude γ f S) c)) X) (ref i X)) :
    let A := amplitude γ f S
    let R := difference (fun F y _ => full γ f F y) h L fit ref
    let H := difference (MarkedSplit.long γ f) h L fit ref
    Tendsto (fun i =>
      (offsetRisk A c (t i) - offsetRisk A c (offsetStar A c) - R i) / scale A c (t i) +
      (H i-c*(t i-offsetStar A c))/scale A c (t i)) atTop (𝓝 0) := by
  intro A R H
  have hs := MarkedRisk.price reg hf P hg ha obs hx hz hfit
  have hs' := MarkedRisk.fixed reg hf P hg ha obs' (offsetStar A c) href
  have hd := MarkedSplit.split reg hf P hg obs
    (hfit.mono fun _ hi => hi.mono fun _ hX => hX.valid)
  have hd' := MarkedSplit.split reg hf P hg obs'
    (href.mono fun _ hi => hi.mono fun _ hX => hX.valid)
  refine transfer (S := fun i => L i*MarkedRisk.risk γ f (fit i) (h i) (L i))
    (MarkedRisk.positive hf P hS γ) hs (hs'.congr' ?_)
  filter_upwards [hd,hd'] with i hi hi'
  dsimp only [R,H,difference]
  rw [hi,hi']
  ring

/-- The full relative expansion holds exactly when the long-bin response
has the desired slope. The comparison price uses the predicted minimizer.
The coefficient c can be set to one third of the long allocation integral. -/
theorem expansion_iff (reg : Regime atTop N L h W) (hf : H1Density f)
    (P : Conditions f D S b U) (hS : S.Nonempty) (hg : 0 ≤ γ) (ha : 0 ≤ α)
    (c : ℝ) (hx : Tendsto (fun i => EndpointPrice.offset (L i) (t i)) atTop atTop)
    (hz : Tendsto (fun i => t i/L i) atTop (𝓝 0))
    (obs : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (data f (N i)))
    (obs' : ∀ᶠ i in atTop, EventMeas.Observable (ref i) (data f (N i)))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (EndpointPrice.price (L i) (t i)) X) (fit i X))
    (href : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i), NearMax (W i) 1
      (criterion α (EndpointPrice.price (L i) (offsetStar (amplitude γ f S) c)) X) (ref i X)) :
    let A := amplitude γ f S
    let R := difference (fun F y _ => full γ f F y) h L fit ref
    let H := difference (MarkedSplit.long γ f) h L fit ref
    PriceExpansion A c t R ↔
      Tendsto (fun i => (H i-c*(t i-offsetStar A c))/scale A c (t i)) atTop (𝓝 0) := by
  intro A R H
  have he := residual reg hf P hS hg ha c hx hz obs obs' hfit href
  constructor <;> intro ht
  · have hu := he.sub ht
    rw [sub_zero] at hu
    exact hu.congr (fun _ => add_sub_cancel_left _ _)
  have hu := he.sub ht
  rw [sub_zero] at hu
  exact hu.congr (fun _ => add_sub_cancel_right _ _)

end OracleCount.Penalised.Extreme.Fast.MarkedResponse
