module
public import Penalised.FastSlopeSumSupport
import Mathlib.Tactic

/-! Test the fitted loss directly against the signed homogeneous increment. See oracle/notes/response-profile.md, Why the signs suffice. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumTest
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce SlopeSumMany ShapeResidual ShapeSplit SlopeSumMarked SlopeSumBounds SlopeSumEnvelope SlopeSumInsert SlopeSumExpectation SlopeSumInsertion SlopeSumFrame SlopeSumGrid SlopeSumTiling SlopeSumGlue SlopeSumBoundary SlopeSumFit PressureValue OuterCode SlopeSumClip SlopeSumFree SlopeSumOptimum SlopeSumLocal SlopeSumMask AttainedFamily PressureIntegral SlopeSumPressure SlopeSumMissed LocateBudget AttainedPrice AttainedInfimum PressureSlope PressureUniform
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
variable {Q : Measure ℝ}
variable {k : ℕ} {ε : ℝ}
variable {γ v : ℝ} {ν : Measure (Fin n → ℝ)}

variable {fit : (Fin n → ℝ) → Bins} {Z : ℕ → ℝ}
variable {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}

variable {σ : ℝ}

def Test (f : ℝ → ℝ) (S : Bins) (α γ : ℝ) (W V : ℕ → ℝ)
    (E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins) (Z : ℕ → ℝ) (v : ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
    V i * (-v * MarkedSplit.long γ f (E i (Z i)) (W i) (V i) +
      totalInc poolCurve f α γ (V i) (Z i) v S) ≤ ε * PressurePair.width γ f S Z V i

theorem width (hf : H1Density f) (P : Conditions f D S l U) (hs : S.Nonempty)
    (γ : ℝ) (Z V : ℕ → ℝ) (i : ℕ) : 1 ≤ PressurePair.width γ f S Z V i :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans
    (PressureComparison.dominates (MarkedRisk.positive hf P hs γ) Z V i)

variable (hf : H1Density f) (P : Conditions f D S l U) (hs : S.Nonempty)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) (hp : Near V Z)
include hf P hs ha hg hp

theorem paired (hk : 0 ≤ K) (hK : U^γ/l^α ≤ K) (hv : |v| ≤ 1)
    (h₁ : Test f S α γ W V E Z v)
    (h₂ : Test f S α γ W V E (atStar γ f S V) (-v)) (he : 0 < ε) :
    ∀ᶠ i in atTop, -v * PressurePair.width γ f S Z V i *
      AttainedLower.err γ f S W V E Z i ≤
      v^2 * (K^2 * LocateLong.target f α S/3) + ε * PressurePair.width γ f S Z V i := by
  let q := atStar γ f S V
  have hr : Near V q := ⟨hp.top,AttainedRisk.price_ratio hp.top _⟩
  have hA := MarkedRisk.positive hf P hs γ
  have ht := LocatePrice.positive P hs α
  let e := ε/4/LocateLong.target f α S
  have he' : 0 < e := by unfold e; positivity
  have hv' : |-v| ≤ 1 := by rwa [abs_neg]
  have h₄ : 0 < ε/4 := by positivity
  let d := MarkedResponse.scale (MarkedRisk.amplitude γ f S) (LocateLong.target f γ S/3)
    (star γ f S)
  have hd : 0 < d := by unfold d MarkedResponse.scale; positivity
  filter_upwards [average WienerTheorem.shape P ha hg hp hr hk hK hv he',
    average WienerTheorem.shape P ha hg hr hr hk hK hv' he',
    h₁ _ h₄,h₂ _ (div_pos h₄ hd)] with i hi hj hc hq
  rw [PressurePair.width,PressureComparison.same] at hq
  have hq' := hq.trans_eq (div_mul_cancel₀ _ hd.ne')
  have ee : e * LocateLong.target f α S = ε/4 := div_mul_cancel₀ _ ht.ne'
  have hw := PressureComparison.dominates hA Z V i
  have hw' := width hf P hs γ Z V i
  have ec := congrArg (fun x => x * span (Z i) (q i)) ee
  unfold line at hi hj
  rw [show span (q i) (q i) = 1 by simp [span]] at hj
  rw [mul_assoc,AttainedLower.err]
  change -v * (PressurePair.width γ f S Z V i * ((_ - _ * _) / PressurePair.width γ f S Z V i)) ≤ _
  rw [mul_div_cancel₀ _ (zero_lt_one.trans_le hw').ne',PressureComparison.gap]
  unfold MarkedResponse.difference usePrice
  unfold q at *
  linarith only [hi,hj,hc,hq',ec,ee,mul_le_mul_of_nonneg_left hw h₄.le,
    mul_le_mul_of_nonneg_left hw' h₄.le]

theorem directed (hσ : |σ| = 1) (he : 0 < ε)
    (h₁ : ∀ a ∈ Ioc (0:ℝ) 1, Test f S α γ W V E Z (σ*a))
    (h₂ : ∀ a ∈ Ioc (0:ℝ) 1, Test f S α γ W V E (atStar γ f S V) (-(σ*a))) :
    ∀ᶠ i in atTop, -ε < σ * AttainedLower.err γ f S W V E Z i := by
  have ht := LocatePrice.positive P hs α
  have hl := P.pos
  have hu : 0 < U := (hl.trans_le (P.lower 0 ⟨le_rfl,zero_le_one⟩)).trans_le
    (P.upper 0 ⟨le_rfl,zero_le_one⟩)
  let K := U^γ/l^α
  let C := K^2 * LocateLong.target f α S/3
  have hk : 0 < K := by unfold K; positivity
  have hc : 0 < C := by unfold C; positivity
  let a := min 1 (ε/4/C)
  have hpos : 0 < a := by unfold a; positivity
  have hv : a ∈ Ioc (0:ℝ) 1 := ⟨hpos,min_le_left _ _⟩
  have hsmall : a*C ≤ ε/4 := (le_div_iff₀ hc).mp (min_le_right _ _)
  have eq : |σ*a| = a := by rw [abs_mul,hσ,one_mul,abs_of_pos hpos]
  filter_upwards [paired hf P hs ha hg hp hk.le le_rfl (eq.trans_le hv.2)
    (h₁ a hv) (h₂ a hv) (show 0 < ε/4*a by positivity)] with i hi
  have hw := width hf P hs γ Z V i
  rw [← sq_abs (σ*a),eq] at hi
  change _ ≤ a^2*C + _ at hi
  have hw' := zero_lt_one.trans_le hw
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ a * PressurePair.width γ f S Z V i by positivity)
  linarith only [hi,mul_le_mul_of_nonneg_left hsmall hpos.le,
    le_mul_of_one_le_right (by positivity : 0 ≤ ε/4*a) hw,
    show 0 < ε*a by positivity]


omit hp ha in
theorem optimal (r : Family N V W A f α E)
    (hpos : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (fun i => y i/V i) atTop (𝓝 1) → Tendsto (LocateProbe.offset y V) atTop atTop →
      ∀ a ∈ Ioc (0:ℝ) 1, Test f S α γ W V E y a)
    (hneg : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (LocatePrice.correction y V) atTop (𝓝 (star γ f S)) →
      ∀ a ∈ Ioc (0:ℝ) 1, Test f S α γ W V E y (-a))
    (hz : ∀ᶠ i in atTop, 0 ≤ Z i) :
    Tendsto (scaledGap γ f W V E Z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction Z V) atTop (𝓝 (star γ f S)) := by
  have hn := prices_nn r.reg.level (star γ f S)
  have hc := PressurePrice.at_star γ f S V
  obtain ⟨hr,ho⟩ := AttainedPrice.shift r.reg.level hc
  refine AttainedLower.optimal r hf P hs hg ?_ ?_ hz
  · intro y hy hp hx x hx'
    have hu := directed (σ := 1) (E := E) (W := W) hf P hs r.power hg
      ⟨r.reg.level,hp⟩ (by simp) (neg_pos.mpr hx')
      (by simpa only [one_mul] using hpos y hy hp hx)
      (by simpa only [one_mul,atStar] using hneg _ hn hc)
    simpa only [one_mul,neg_neg] using hu
  intro y hy hp x hx
  have hu := directed (σ := -1) (E := E) (W := W) hf P hs r.power hg
    ⟨r.reg.level,(AttainedPrice.shift r.reg.level hp).1⟩ (by simp) hx
    (by simpa only [neg_one_mul] using hneg y hy hp)
    (by simpa only [neg_one_mul,neg_neg,atStar] using hpos _ hn hr ho)
  simpa only [neg_one_mul,neg_lt_neg_iff] using hu

end OracleCount.Penalised.Extreme.Fast.SlopeSumTest
