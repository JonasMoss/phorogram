module
public import Penalised.FastPressureComparison
import Mathlib.Tactic

/-! Optimality against the actual price infimum from one-sided fixed-tilt comparisons and the unit increment bound for the homogeneous cost. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressurePrice
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope PressureClock PressureBase PressureTilt PressureUniform MarkedPieces PressureIntegral PressureSupport PressurePair ScanSampleRate AttainedPrice AttainedFamily AttainedInfimum PressureComparison
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

variable {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}
variable {F j : ℝ → ℝ} {v K σ : ℝ}

/-- Positive tilts are tested throughout the first-order optimal region. -/
def Positive (F f : ℝ → ℝ) (S : Bins) (α γ : ℝ) (N : ℕ → ℕ) (W h L : ℕ → ℝ) :=
  ∀ z : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ z i) → Tendsto (fun i => z i/L i) atTop (𝓝 1) →
    Tendsto (LocateProbe.offset z L) atTop atTop →
    ∀ a ∈ Ioc (0:ℝ) 1, Compare F f S α γ N W h L z a

def Negative (F f : ℝ → ℝ) (S : Bins) (α γ : ℝ) (N : ℕ → ℕ) (W h L : ℕ → ℝ) :=
  ∀ z : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ z i) →
    Tendsto (LocatePrice.correction z L) atTop (𝓝 (star γ f S)) →
    ∀ a ∈ Ioc (0:ℝ) 1, Compare F f S α γ N W h L z (-a)

def Reference (F f : ℝ → ℝ) (S : Bins) (α γ : ℝ) (N : ℕ → ℕ) (W h L : ℕ → ℝ) :=
  ∀ a ∈ Ioc (0:ℝ) 1, Compare F f S α γ N W h L (atStar γ f S L) (-a)

theorem at_star (γ : ℝ) (f : ℝ → ℝ) (S : Bins) (L : ℕ → ℝ) :
    Tendsto (LocatePrice.correction (atStar γ f S L) L) atTop (𝓝 (star γ f S)) :=
  tendsto_const_nhds.congr fun i => (same γ f S L i).symm

variable (r : Family N L h W f α E) (hf : H1Density f) (P : Conditions f D S b U)
    (hs : S.Nonempty) (hg : 0 ≤ γ) (H : Shape F j)
    (hpos : Positive F f S α γ N W h L)
include r hf P hs hg H hpos

theorem lower (href : Reference F f S α γ N W h L) :
    AttainedLower.Lower γ f S h L E := by
  apply PressurePair.lower r hf P hs hg
  intro z hn hp hx
  apply test H hf P hs r.power hg ⟨r.reg.level,hp⟩ (by norm_num)
  · simpa only [one_mul] using hpos z hn hp hx
  simpa only [one_mul,Reference] using href

theorem star_optimal (href : Reference F f S α γ N W h L) :
    Tendsto (scaledGap γ f h L E (atStar γ f S L)) atTop (𝓝 0) :=
  AttainedLower.star_optimal r hf P hs hg (lower r hf P hs hg H hpos href)

theorem necessary (href : Reference F f S α γ N W h L) (hz : ∀ᶠ i in atTop, 0 ≤ z i)
    (ht : Tendsto (scaledGap γ f h L E z) atTop (𝓝 0)) :
    Tendsto (LocatePrice.correction z L) atTop (𝓝 (star γ f S)) :=
  AttainedLower.necessary r hf P hs hg (lower r hf P hs hg H hpos href) hz ht

theorem upper (hneg : Negative F f S α γ N W h L) :
    AttainedLower.UpperAtStar γ f S h L E := by
  apply PressurePair.upper r hf P hs hg
  intro z hn hx
  have hp := (AttainedPrice.shift r.reg.level hx).1
  apply test H hf P hs r.power hg ⟨r.reg.level,hp⟩ (by norm_num)
  · simpa only [neg_one_mul] using hneg z hn hx
  have h₁ := AttainedPrice.shift r.reg.level (at_star γ f S L)
  simpa only [neg_one_mul,neg_neg,atStar] using
    hpos _ (prices_nn r.reg.level (star γ f S)) h₁.1 h₁.2

theorem optimal (hneg : Negative F f S α γ N W h L) (hz : ∀ᶠ i in atTop, 0 ≤ z i) :
    Tendsto (scaledGap γ f h L E z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction z L) atTop (𝓝 (star γ f S)) := by
  have href := hneg _ (prices_nn r.reg.level (star γ f S)) (at_star γ f S L)
  exact AttainedLower.optimal r hf P hs hg (lower r hf P hs hg H hpos href)
    (upper r hf P hs hg H hpos hneg) hz

end OracleCount.Penalised.Extreme.Fast.PressurePrice
