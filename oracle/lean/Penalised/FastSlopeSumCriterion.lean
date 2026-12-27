module
public import Penalised.FastSlopeSumPressure
import Mathlib.Tactic

/-! Reduction to the change of the unrestricted empirical pressure relative to the optimised tile scores. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumCriterion
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue SlopeSumPatch SlopeSumBundle SlopeSumTheorem SlopeSumFrame SlopeSumGlue SlopeSumCrude SlopeSumEnvelope SlopeSumSample SlopeSumFit OuterCode SlopeSumCode SlopeSumValue SlopeSumOptimum SlopeSumMean SlopeSumPressure AttainedPrice AttainedInfimum AttainedFamily
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
  {X : Ω → Fin n → ℝ} {Y : Fin n → ℝ}
variable {P Q : ℝ → Bins} {z : ℝ}
variable {k : ℕ} {u : ℝ}
variable {ν : Measure (Fin n → ℝ)}
variable {Z : ℕ → ℝ} {fit : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}

def excess (G : Finset ℝ) (f : ℝ → ℝ) (n : ℕ) (α γ w h L p v : ℝ) :=
  PressureValue.pressure α γ f n w h L p v - SlopeSumOptimum.mean G f n α γ h L p v

/-- Only the change in the excess is tested. Its value may include the full
exterior score, including on flat pieces. -/
def Stable (f : ℝ → ℝ) (S : Bins) (α γ : ℝ) (N : ℕ → ℕ) (U H V Z : ℕ → ℝ) (v : ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ G, Tiling G S (tileWidth (H i) (V i)) →
    V i * (excess G f (N i) α γ (U i) (H i) (V i) (Z i) v -
           excess G f (N i) α γ (U i) (H i) (V i) (Z i) 0) ≤
      ε * PressurePair.width γ f S Z V i

theorem near (hL : Tendsto V atTop atTop) (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, Z i ∈ Icc (V i/2) (2*V i) := by
  filter_upwards [hL.eventually (eventually_gt_atTop 0),
    hp.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2))]
    with i hl hi
  exact ⟨by linarith only [(lt_div_iff₀ hl).mp hi.1],((div_lt_iff₀ hl).mp hi.2).le⟩

theorem compare (reg : Regime atTop N V H U) (hf : H1Density f)
    (P : Conditions f D S l A) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1)) (hv : |v| ≤ 1)
    (h : Stable f S α γ N U H V Z v) :
    PressureComparison.Compare poolCurve f S α γ N U H V Z v := by
  intro ε he
  filter_upwards [SlopeSumPressure.pressure reg hf P ha hg (half_pos he),
    near reg.level hp,h _ (half_pos he)] with i hi hz hu
  obtain ⟨G,hG,hr⟩ := hi _ hz v hv
  have hb := hu G hG
  have h₁ : 1 ≤ PressurePair.width γ f S Z V i :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans
      (PressureComparison.dominates (MarkedRisk.positive hf P hs γ) Z V i)
  unfold PressureComparison.discrepancy PressureSupport.changeAt PressureSupport.V
  unfold excess at hb
  unfold increment at hr
  linarith only [hb,hr,le_mul_of_one_le_right (half_pos he).le h₁]

/-- The remaining estimates involve only the original iid experiment. -/
theorem optimal (r : Family N V H U f α fit) (hf : H1Density f) (P : Conditions f D S l A)
    (hs : S.Nonempty) (hg : 0 ≤ γ)
    (hpos : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (fun i => y i/V i) atTop (𝓝 1) → Tendsto (LocateProbe.offset y V) atTop atTop →
      ∀ a ∈ Ioc (0:ℝ) 1, Stable f S α γ N U H V y a)
    (hneg : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (LocatePrice.correction y V) atTop (𝓝 (star γ f S)) →
      ∀ a ∈ Ioc (0:ℝ) 1, Stable f S α γ N U H V y (-a))
    (hz : ∀ᶠ i in atTop, 0 ≤ Z i) :
    Tendsto (scaledGap γ f H V fit Z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction Z V) atTop (𝓝 (star γ f S)) := by
  refine PressurePrice.optimal r hf P hs hg WienerTheorem.shape ?_ ?_ hz
  · intro y hn hp ho a ha
    exact compare r.reg hf P hs r.power hg hp (by rw [abs_of_pos ha.1];exact ha.2)
      (hpos y hn hp ho a ha)
  intro y hn hp a ha
  exact compare r.reg hf P hs r.power hg (AttainedPrice.shift r.reg.level hp).1
    (by rw [abs_neg,abs_of_pos ha.1];exact ha.2) (hneg y hn hp a ha)

end OracleCount.Penalised.Extreme.Fast.SlopeSumCriterion
