module
public import Penalised.FastPressureIntegral
import Mathlib.Tactic

/-! Compare the empirical pressure increments to the dilated homogeneous model. The two reference terms cancel before any rate is required of their common limit. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureComparison
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope PressureClock PressureBase PressureTilt PressureUniform MarkedPieces PressureIntegral PressureSupport PressurePair ScanSampleRate AttainedPrice AttainedFamily AttainedInfimum
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

variable {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}
variable {F j : ℝ → ℝ} {v K σ : ℝ}

def discrepancy (F f : ℝ → ℝ) (S : Bins) (α γ : ℝ) (N : ℕ → ℕ) (W h L z : ℕ → ℝ)
    (v : ℝ) (i : ℕ) :=
  L i * (changeAt α γ f N W h L z v i + totalInc F f α γ (L i) (z i) v S)

/-- Upper approximation at a single fixed tilt. No convergence uniformly in the
tilt as it approaches zero is required. -/
def Compare (F f : ℝ → ℝ) (S : Bins) (α γ : ℝ) (N : ℕ → ℕ) (W h L z : ℕ → ℝ)
    (v : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
    discrepancy F f S α γ N W h L z v i ≤ ε * PressurePair.width γ f S z L i

theorem gap (γ : ℝ) (f : ℝ → ℝ) (S : Bins) (z L : ℕ → ℝ) (i : ℕ) :
    LocatePrice.correction z L i - star γ f S = z i - atStar γ f S L i := by
  unfold LocatePrice.correction atStar prices EndpointPrice.price
  ring

theorem same (γ : ℝ) (f : ℝ → ℝ) (S : Bins) (L : ℕ → ℝ) (i : ℕ) :
    LocatePrice.correction (atStar γ f S L) L i = star γ f S := by
  unfold LocatePrice.correction atStar prices EndpointPrice.price
  ring

theorem dominates (ha : 0 < MarkedRisk.amplitude γ f S) (z L : ℕ → ℝ) (i : ℕ) :
    span (z i) (atStar γ f S L i) ≤ PressurePair.width γ f S z L i := by
  unfold PressurePair.width MarkedResponse.scale span
  rw [← gap,AttainedPrice.star]
  exact le_add_of_nonneg_right (by positivity)

theorem at_reference (ha : 0 < MarkedRisk.amplitude γ f S)
    (hc : Compare F f S α γ N W h L (atStar γ f S L) v) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, discrepancy F f S α γ N W h L (atStar γ f S L) v i ≤ ε := by
  let d := MarkedResponse.scale (MarkedRisk.amplitude γ f S) (LocateLong.target f γ S/3)
    (star γ f S)
  have hd : 0 < d := by unfold d MarkedResponse.scale; positivity
  filter_upwards [hc _ (div_pos he hd)] with i hi
  rw [PressurePair.width,same] at hi
  exact hi.trans_eq (div_mul_cancel₀ _ hd.ne')

variable (H : Shape F j) (hf : H1Density f) (P : Conditions f D S b U) (hs : S.Nonempty)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) (hp : Near L z)
include H hf P hs ha hg hp

theorem paired (hk : 0 ≤ K) (hK : U^γ/b^α ≤ K) (hv : |v| ≤ 1)
    (h₁ : Compare F f S α γ N W h L z v)
    (h₂ : Compare F f S α γ N W h L (atStar γ f S L) (-v))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, crossAt α γ f S N W h L z v i ≤
      v^2 * (K^2 * LocateLong.target f α S/3) + ε * PressurePair.width γ f S z L i := by
  let r := atStar γ f S L
  have hr : Near L r := ⟨hp.top,AttainedRisk.price_ratio hp.top _⟩
  have hA := MarkedRisk.positive hf P hs γ
  have ht := LocatePrice.positive P hs α
  let e := ε/4/LocateLong.target f α S
  have he' : 0 < e := by unfold e; positivity
  have hv' : |-v| ≤ 1 := by rwa [abs_neg]
  have h₄ : 0 < ε/4 := by positivity
  filter_upwards [average H P ha hg hp hr hk hK hv he',average H P ha hg hr hr hk hK hv' he',
    h₁ _ h₄,at_reference hA h₂ h₄] with i hi hj hc hd
  have ee : e * LocateLong.target f α S = ε/4 := div_mul_cancel₀ _ ht.ne'
  have hw := dominates hA z L i
  have hw' : 1 ≤ PressurePair.width γ f S z L i :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hw
  have ec := congrArg (fun x => x * span (z i) (r i)) ee
  unfold discrepancy at hc hd
  unfold line at hi hj
  rw [show span (r i) (r i) = 1 by simp [span]] at hj
  unfold crossAt
  unfold r at *
  linarith only [hi,hj,hc,hd,ec,ee,mul_le_mul_of_nonneg_left hw h₄.le,
    mul_le_mul_of_nonneg_left hw' h₄.le]


theorem test (hσ : |σ| = 1)
    (h₁ : ∀ a ∈ Ioc (0:ℝ) 1, Compare F f S α γ N W h L z (σ*a))
    (h₂ : ∀ a ∈ Ioc (0:ℝ) 1, Compare F f S α γ N W h L (atStar γ f S L) (-(σ*a))) :
    Test α γ f S N W h L z σ := by
  have hA := MarkedRisk.positive hf P hs γ
  have ht := LocatePrice.positive P hs α
  have hb := P.pos
  have hu : 0 < U := (hb.trans_le (P.lower 0 ⟨le_rfl,zero_le_one⟩)).trans_le
    (P.upper 0 ⟨le_rfl,zero_le_one⟩)
  let K := U^γ/b^α
  let C := K^2 * LocateLong.target f α S/3
  have hk : 0 < K := by unfold K; positivity
  have hc : 0 < C := by unfold C; positivity
  intro ε he
  let a := min 1 (ε/2/C)
  have hpos : 0 < a := by unfold a; positivity
  have hv : a ∈ Ioc (0:ℝ) 1 := ⟨hpos,min_le_left _ _⟩
  have hsmall : a*C ≤ ε/2 := (le_div_iff₀ hc).mp (min_le_right _ _)
  have eq : |σ*a| = a := by rw [abs_mul,hσ,one_mul,abs_of_pos hpos]
  refine ⟨a,hpos,?_⟩
  filter_upwards [paired H hf P hs ha hg hp hk.le le_rfl (eq.trans_le hv.2)
    (h₁ a hv) (h₂ a hv) (show 0 < ε/2*a by positivity)] with i hi
  have hw : 1 ≤ PressurePair.width γ f S z L i :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (dominates hA z L i)
  rw [← sq_abs (σ*a),eq] at hi
  change _ ≤ a^2*C + _ at hi
  linarith only [hi,mul_le_mul_of_nonneg_left hsmall hpos.le,
    le_mul_of_one_le_right (by positivity : 0 ≤ ε/2*a) hw]

end OracleCount.Penalised.Extreme.Fast.PressureComparison
