module
public import Penalised.FastAttainedInfimum
import Mathlib.Tactic

/-! At competitive prices the short-bin law already supplies the upper side of the long-bin response. Only the opposite inequality is needed to force the optimal correction. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedLower
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedProbability MarkedSplit AttainedTrial AttainedRisk AttainedGlobal MarkedResponse CurveAudit AttainedPrice AttainedFamily AttainedInfimum
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

variable {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}

def err (γ : ℝ) (f : ℝ → ℝ) (S : Bins) (h L : ℕ → ℝ)
    (E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins) (z : ℕ → ℝ) (i : ℕ) :=
  let A := MarkedRisk.amplitude γ f S
  let c := LocateLong.target f γ S/3
  let t := LocatePrice.correction z L
  let H := difference (MarkedSplit.long γ f) h L (usePrice E z) (usePrice E (atStar γ f S L))
  (H i-c*(t i-star γ f S))/scale A c (t i)

def Lower (γ : ℝ) (f : ℝ → ℝ) (S : Bins) (h L : ℕ → ℝ)
    (E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins) : Prop :=
  ∀ z : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ z i) →
    Tendsto (fun i => z i/L i) atTop (𝓝 1) → Tendsto (LocateProbe.offset z L) atTop atTop →
    ∀ a < (0:ℝ), ∀ᶠ i in atTop, a < err γ f S h L E z i

def UpperAtStar (γ : ℝ) (f : ℝ → ℝ) (S : Bins) (h L : ℕ → ℝ)
    (E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins) : Prop :=
  ∀ z : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ z i) →
    Tendsto (LocatePrice.correction z L) atTop (𝓝 (star γ f S)) →
    ∀ a > (0:ℝ), ∀ᶠ i in atTop, err γ f S h L E z i < a

variable (r : Family N L h W f α E) (hf : H1Density f) (P : Conditions f D S b U)
    (hs : S.Nonempty) (hg : 0 ≤ γ)
include r hf P hs hg


theorem upper (hz : ∀ᶠ i in atTop, 0 ≤ z i)
    (near : ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      AttainedPrice.excess γ f h L (usePrice E z) (usePrice E (atStar γ f S L)) i < ε)
    (hp : Tendsto (fun i => z i/L i) atTop (𝓝 1))
    (hx : Tendsto (LocateProbe.offset z L) atTop atTop) :
    ∀ a > (0:ℝ), ∀ᶠ i in atTop, err γ f S h L E z i < a := by
  let A := MarkedRisk.amplitude γ f S
  let c := LocateLong.target f γ S/3
  let t := LocatePrice.correction z L
  let s := star γ f S
  let R := AttainedPrice.excess γ f h L (usePrice E z) (usePrice E (atStar γ f S L))
  have ha : 0 < A := MarkedRisk.positive hf P hs γ
  have hc : 0 < c := div_pos (LocatePrice.positive P hs γ) (by norm_num)
  have hfit := trial r hz
  have href := trial r (prices_nn r.reg.level s)
  have ho : Tendsto (fun i => EndpointPrice.offset (L i) (t i)) atTop atTop := by
    refine hx.congr fun i => ?_
    unfold t LocatePrice.correction EndpointPrice.price EndpointPrice.offset
      LocateProbe.offset LossProbe.center
    ring
  have eq (i) : EndpointPrice.price (L i) (t i) = z i := by
    unfold t LocatePrice.correction EndpointPrice.price
    ring
  have ht := MarkedResponse.residual r.reg hf P hs hg r.power c ho
    (LocatePrice.ratio (hfit.row hp)) hfit.obs href.obs
    (by simpa only [eq] using hfit.near) href.near
  intro a hpos
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hpos)),near _ (half_pos hpos)] with i hi hr
  change (offsetRisk A c (t i) - offsetRisk A c s - R i)/scale A c (t i) +
    err γ f S h L E z i < a/2 at hi
  change R i < a/2 at hr
  have hmin : offsetRisk A c s ≤ offsetRisk A c (t i) := by
    by_cases he : t i = s
    · rw [he]
    exact (offset_min ha hc he).le
  have hden : 1 ≤ scale A c (t i) := by
    unfold scale
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
  have hh : -(a/2) < (offsetRisk A c (t i) - offsetRisk A c s - R i)/scale A c (t i) := by
    rw [lt_div_iff₀ (zero_lt_one.trans_le hden)]
    linarith only [hmin,hr,le_mul_of_one_le_right (half_pos hpos).le hden]
  linarith only [hi,hh]


variable (lo : Lower γ f S h L E)
include lo

theorem response_of_near (hz : ∀ᶠ i in atTop, 0 ≤ z i)
    (near : ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      AttainedPrice.excess γ f h L (usePrice E z) (usePrice E (atStar γ f S L)) i < ε) :
    Response γ f S z h L (usePrice E z) (usePrice E (atStar γ f S L)) :=
  fun hp hx => tendsto_order.2 ⟨lo z hz hp hx,upper r hf P hs hg hz near hp hx⟩

/-- The candidate attains the infimum at order o(1/L) using only the lower bound. -/
theorem star_optimal :
    Tendsto (scaledGap γ f h L E (atStar γ f S L)) atTop (𝓝 0) :=
  star_of_near r hf P hs hg fun _ => response_of_near r hf P hs hg lo

theorem necessary (hz : ∀ᶠ i in atTop, 0 ≤ z i)
    (ht : Tendsto (scaledGap γ f h L E z) atTop (𝓝 0)) :
    Tendsto (LocatePrice.correction z L) atTop (𝓝 (star γ f S)) := by
  have hx := (gap_iff (star_optimal r hf P hs hg lo)).mp ht
  have href := trial r (prices_nn r.reg.level (star γ f S))
  have hr := response_of_near r hf P hs hg lo hz
    (fun _ he => hx.eventually (gt_mem_nhds he))
  exact (iff_star (trial r hz) hf P hs hg href.obs href.near hr).mp hx

/-- For sufficiency the upper inequality is needed only at offsets tending to the
predicted minimiser. No upper bound on the response at other offsets is assumed. -/
theorem optimal (up : UpperAtStar γ f S h L E) (hz : ∀ᶠ i in atTop, 0 ≤ z i) :
    Tendsto (scaledGap γ f h L E z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction z L) atTop (𝓝 (star γ f S)) := by
  refine ⟨necessary r hf P hs hg lo hz,fun ht => ?_⟩
  have href := trial r (prices_nn r.reg.level (star γ f S))
  have hr : Response γ f S z h L (usePrice E z) (usePrice E (atStar γ f S L)) :=
    fun hp hx => tendsto_order.2 ⟨lo z hz hp hx,up z hz ht⟩
  exact (gap_iff (star_optimal r hf P hs hg lo)).mpr
    ((iff_star (trial r hz) hf P hs hg href.obs href.near hr).mpr ht)

end OracleCount.Penalised.Extreme.Fast.AttainedLower
