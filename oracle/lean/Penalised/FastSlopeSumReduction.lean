module
public import Penalised.FastSlopeSumGain
import Mathlib.Tactic

/-! Local empirical hypotheses for sharp optimality, including the tail on the actual fitted histogram. See oracle/notes/response-profile.md, From regular tiles to the proposed price. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumReduction
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce SlopeSumMany ShapeResidual ShapeSplit SlopeSumMarked SlopeSumBounds SlopeSumEnvelope SlopeSumInsert SlopeSumExpectation SlopeSumInsertion SlopeSumFrame SlopeSumGrid SlopeSumTiling SlopeSumGlue SlopeSumBoundary SlopeSumFit PressureValue OuterCode SlopeSumClip SlopeSumFree SlopeSumOptimum SlopeSumLocal SlopeSumMask AttainedFamily PressureIntegral SlopeSumPressure SlopeSumMissed LocateBudget AttainedPrice AttainedInfimum PressureSlope PressureUniform SlopeSumTest SlopeSumValue SlopeSumGain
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

def Tail (f : ℝ → ℝ) (S : Bins) (γ : ℝ) (W V : ℕ → ℝ)
    (E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins) (Z : ℕ → ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ G, Tiling G S (tileWidth (W i) (V i)) →
    V i * residue G γ f (W i) (V i) (E i (Z i)) ≤ ε

theorem test (r : Family N V W A f α E) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (hg : 0 ≤ γ) (hz : ∀ᶠ i in atTop, 0 ≤ Z i)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1)) (hv : |v| ≤ 1)
    (h : Summed f S α γ N A W V Z v)
    (ht : v < 0 → Tail f S γ W V E Z) : SlopeSumTest.Test f S α γ W V E Z v := by
  intro ε he
  have he' : 0 < ε/4 := by positivity
  have hb : ∀ᶠ i in atTop, ∀ G, Tiling G S (tileWidth (W i) (V i)) →
      V i * (max (-v) 0 * residue G γ f (W i) (V i) (E i (Z i))) ≤ ε/4 := by
    rcases le_or_gt 0 v with ha|ha
    · exact Eventually.of_forall fun i G _ => by
        rw [max_eq_right (neg_nonpos.mpr ha),zero_mul,mul_zero];exact he'.le
    filter_upwards [ht ha _ he'] with i hi G hG
    rw [max_eq_left (neg_nonneg.mpr ha.le),mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hi G hG) (neg_nonneg.mpr ha.le)).trans
      (mul_le_of_le_one_left he'.le (by linarith only [(abs_le.mp hv).1]))
  filter_upwards [SlopeSumSupport.signed ((trial r hz).row hp) hf P hg he',
    SlopeSumPressure.pressure r.reg hf P r.power hg he',SlopeSumCriterion.near r.reg.level hp,
    h _ he',hb] with i hi hu hn hl htail
  obtain ⟨G,hG,hq⟩ := hu _ hn _ hv
  have hw := SlopeSumTest.width hf P hs γ Z V i
  have hi' := hi v hv G hG
  unfold usePrice at hi'
  linarith only [hi',hq,hl G hG,htail G hG,le_mul_of_one_le_right he.le hw]

theorem optimal (r : Family N V W A f α E) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (hg : 0 ≤ γ)
    (hpos : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (fun i => y i/V i) atTop (𝓝 1) → Tendsto (LocateProbe.offset y V) atTop atTop →
      ∀ a ∈ Ioc (0:ℝ) 1, Small f S α γ N A W V y a)
    (hneg : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (LocatePrice.correction y V) atTop (𝓝 (star γ f S)) →
      Tail f S γ W V E y ∧ ∀ a ∈ Ioc (0:ℝ) 1, Small f S α γ N A W V y (-a))
    (hz : ∀ᶠ i in atTop, 0 ≤ Z i) :
    Tendsto (scaledGap γ f W V E Z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction Z V) atTop (𝓝 (star γ f S)) := by
  refine SlopeSumTest.optimal hf P hs hg r ?_ ?_ hz
  · intro y hn hp ho a ha
    have hv : |a| ≤ 1 := by rw [abs_of_pos ha.1]; exact ha.2
    exact test r hf P hs hg hn hp hv
      (summed r.reg hf P hs r.power hg hp hv (hpos y hn hp ho a ha))
      (fun h => (ha.1.asymm h).elim)
  intro y hn hc a ha
  have hp := (AttainedPrice.shift r.reg.level hc).1
  have hv : |-a| ≤ 1 := by rw [abs_neg,abs_of_pos ha.1];exact ha.2
  obtain ⟨ht,hsmall⟩ := hneg y hn hc
  exact test r hf P hs hg hn hp hv
    (summed r.reg hf P hs r.power hg hp hv (hsmall a ha)) (fun _ => ht)

end OracleCount.Penalised.Extreme.Fast.SlopeSumReduction
