module
public import Penalised.FastSlopeSumMean
import Mathlib.Tactic

/-! Expected increments under the original model on regular tiles, uniform in price and sign. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumPressure
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue SlopeSumPatch SlopeSumBundle SlopeSumTheorem SlopeSumFrame SlopeSumGlue SlopeSumCrude SlopeSumEnvelope SlopeSumSample SlopeSumFit OuterCode SlopeSumCode SlopeSumValue SlopeSumOptimum SlopeSumMean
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

def increment (G : Finset ℝ) (f : ℝ → ℝ) (n : ℕ) (α γ h L p v : ℝ) :=
  SlopeSumOptimum.mean G f n α γ h L p v - SlopeSumOptimum.mean G f n α γ h L p 0

theorem allowance (reg : Regime atTop N V H U) (S : Bins) :
    Tendsto (fun i => V i * SlopeSumBudget.budget S (H i) (V i) + 12/(N i:ℝ))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp reg.size
  simpa only [add_zero,div_eq_mul_inv,mul_zero,Pi.inv_apply] using
    (SlopeSumBudget.scaled reg S).add (hn.inv_tendsto_atTop.const_mul 12)

/-- No hypothesis on the geometry of the empirical maximisers. The deterministic
grid can depend on the price and tilt. The width constraint within each tile is
part of the two reference problems defining the increment. -/
theorem signed (reg : Regime atTop N V H U) (hf : H1Density f)
    (P : Conditions f D S l A) (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    ∀ᶠ i in atTop, ∀ p ∈ Icc (V i/2) (2*V i), ∀ v, |v| ≤ 1 →
      ∃ G : Finset ℝ, Tiling G S (tileWidth (H i) (V i)) ∧
        V i * (increment G f (N i) α γ (H i) (V i) p v +
          totalInc poolCurve f α γ (V i) p v S) ≤
          V i * SlopeSumBudget.budget S (H i) (V i) + 12/(N i:ℝ) := by
  obtain ⟨k,hk⟩ := safe reg hf P ha hg
  filter_upwards [all_slopes reg hf P ha hg (k+7),hk,bounded reg P ha hg]
    with i hi hR hB p hp v hv
  obtain ⟨μ,E,hμ,hm,_,he,hprob,hδ,h⟩ := hi
  obtain ⟨G,hG,hu⟩ := h p hp v hv
  obtain ⟨R,hw,hc⟩ := hR
  have hl : 0 < V i := by linarith [R.level]
  have hv' : SlopeSumOptimum.Ready (N i) k G f α γ (U i) (H i) (V i) p v :=
    fun _ hx => site R hw hc P hB hG hp hv hx
  have h₀ : SlopeSumOptimum.Ready (N i) k G f α γ (U i) (H i) (V i) p 0 :=
    fun _ hx => site R hw hc P hB hG hp (by norm_num) hx
  have ht := mean_bound hf hm he hv' h₀ (hu E (by rfl) he hδ)
  refine ⟨G,hG,(mul_le_mul_of_nonneg_left ht hl.le).trans ?_⟩
  rw [mul_add]
  refine add_le_add le_rfl (le_trans ?_ (SlopeSumSample.error R))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprob
    (by unfold SlopeSumEnvelope.ceiling; positivity)) hl.le

theorem pressure (reg : Regime atTop N V H U) (hf : H1Density f)
    (P : Conditions f D S l A) (ha : 0 ≤ α) (hg : 0 ≤ γ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ p ∈ Icc (V i/2) (2*V i), ∀ v, |v| ≤ 1 →
      ∃ G : Finset ℝ, Tiling G S (tileWidth (H i) (V i)) ∧
        V i * (increment G f (N i) α γ (H i) (V i) p v +
          totalInc poolCurve f α γ (V i) p v S) ≤ ε := by
  filter_upwards [signed reg hf P ha hg,(allowance reg S).eventually (gt_mem_nhds he)]
    with i hi hu p hp v hv
  obtain ⟨G,hG,ht⟩ := hi p hp v hv
  exact ⟨_,hG,ht.trans hu.le⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumPressure
