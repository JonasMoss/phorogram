module
public import Penalised.FastPressureSupport
import Mathlib.Tactic

/-! A bound on a mixed difference of empirical pressure suffices for the signed response. Each tilt is held fixed as the sample grows. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressurePair
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedFamily PressureValue MarkedSplit AttainedPrice AttainedInfimum MarkedResponse PressureSupport
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

variable {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}

def width (γ : ℝ) (f : ℝ → ℝ) (S : Bins) (z L : ℕ → ℝ) (i : ℕ) :=
  scale (MarkedRisk.amplitude γ f S) (LocateLong.target f γ S/3)
    (LocatePrice.correction z L i)

def crossAt (α γ : ℝ) (f : ℝ → ℝ) (S : Bins) (N : ℕ → ℕ) (W h L z : ℕ → ℝ)
    (v : ℝ) (i : ℕ) :=
  L i * (changeAt α γ f N W h L z v i +
    changeAt α γ f N W h L (atStar γ f S L) (-v) i) +
    v * (LocateLong.target f γ S/3) * (z i - atStar γ f S L i)

/-- Positive tilts at the candidate price test the lower bound. -/
def Test (α γ : ℝ) (f : ℝ → ℝ) (S : Bins) (N : ℕ → ℕ) (W h L z : ℕ → ℝ)
    (σ : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ i in atTop,
    crossAt α γ f S N W h L z (σ*a) i ≤ ε*a*width γ f S z L i

variable (r : Family N L h W f α E) (hf : H1Density f) (P : Conditions f D S b U)
    (hs : S.Nonempty) (hg : 0 ≤ γ)
    (hz : ∀ᶠ i in atTop, 0 ≤ z i) (hp : Tendsto (fun i => z i/L i) atTop (𝓝 1))
include r hf P hs hg hz hp

theorem sandwich :
    ∀ᶠ i in atTop, ∀ v : ℝ, 0 ≤ crossAt α γ f S N W h L z v i +
      v * width γ f S z L i * AttainedLower.err γ f S h L E z i + 2*(h i*L i) := by
  let s := star γ f S
  have hr := (trial r (prices_nn r.reg.level s)).row (AttainedRisk.price_ratio r.reg.level s)
  have ha := MarkedRisk.positive hf P hs γ
  filter_upwards [support ((trial r hz).row hp) hf P hg,support hr hf P hg,
    r.reg.level.eventually (eventually_gt_atTop 0)] with i hi hj hl v
  have hD : 0 < width γ f S z L i := by unfold width scale; positivity
  have he : LocatePrice.correction z L i - star γ f S = z i - atStar γ f S L i := by
    unfold LocatePrice.correction atStar prices EndpointPrice.price
    ring
  have hx := mul_nonneg hl.le (add_nonneg (hi v) (hj (-v)))
  rw [mul_assoc v,AttainedLower.err]
  change 0 ≤ _ + v * (width γ f S z L i * ((_ - _ * _) / width γ f S z L i)) + _
  rw [mul_div_cancel₀ _ hD.ne',he]
  unfold crossAt difference at *
  change 0 ≤ _ at hx
  dsimp only [atStar,s] at *
  linarith only [hx]

theorem directed {σ : ℝ} (ht : Test α γ f S N W h L z σ) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, -ε < σ * AttainedLower.err γ f S h L E z i := by
  intro ε he
  obtain ⟨a,ha,hb⟩ := ht _ (half_pos he)
  have hd := MarkedRisk.positive hf P hs γ
  have hl : Tendsto (fun i => 2*(h i * L i)) atTop (𝓝 0) := by
    simpa only [rpow_one,mul_zero] using (r.reg.h_pow zero_lt_one 1).const_mul 2
  filter_upwards [sandwich r hf P hs hg hz hp,hb,hl.eventually (gt_mem_nhds
    (show 0 < ε/2*a by positivity))] with i hi hu hk
  have hD : 1 ≤ width γ f S z L i := by
    unfold width scale
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
  have hD' := zero_lt_one.trans_le hD
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ a * width γ f S z L i by positivity)
  linarith only [hi (σ*a),hu,hk,le_mul_of_one_le_right (by positivity : 0 ≤ ε/2*a) hD]


omit hz hp in
theorem lower (ht : ∀ z : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ z i) →
    Tendsto (fun i => z i/L i) atTop (𝓝 1) → Tendsto (LocateProbe.offset z L) atTop atTop →
    Test α γ f S N W h L z 1) :
    AttainedLower.Lower γ f S h L E := by
  intro z hz hp hx x h
  simpa only [one_mul,neg_neg] using
    directed r hf P hs hg hz hp (ht z hz hp hx) _ (neg_pos.mpr h)

omit hz hp in
theorem upper (ht : ∀ z : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ z i) →
    Tendsto (LocatePrice.correction z L) atTop (𝓝 (star γ f S)) →
    Test α γ f S N W h L z (-1)) :
    AttainedLower.UpperAtStar γ f S h L E := by
  intro z hz hx x h
  simpa only [neg_one_mul,neg_lt_neg_iff] using
    directed r hf P hs hg hz (AttainedPrice.shift r.reg.level hx).1 (ht z hz hx) x h

end OracleCount.Penalised.Extreme.Fast.PressurePair
