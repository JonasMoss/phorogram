module
public import Penalised.FastSlopeSumTest
import Mathlib.Tactic

/-! A bound per unit tile length suffices. Only the change in the expected value of allowing all bin widths is charged. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumGain
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce SlopeSumMany ShapeResidual ShapeSplit SlopeSumMarked SlopeSumBounds SlopeSumEnvelope SlopeSumInsert SlopeSumExpectation SlopeSumInsertion SlopeSumFrame SlopeSumGrid SlopeSumTiling SlopeSumGlue SlopeSumBoundary SlopeSumFit PressureValue OuterCode SlopeSumClip SlopeSumFree SlopeSumOptimum SlopeSumLocal SlopeSumMask AttainedFamily PressureIntegral SlopeSumPressure SlopeSumMissed LocateBudget AttainedPrice AttainedInfimum PressureSlope PressureUniform SlopeSumTest SlopeSumValue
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

def gain (f : ℝ → ℝ) (n : ℕ) (α γ w h L p v x : ℝ) :=
  (∫ Y, free f α γ w h L p v x Y ∂ScanPooled.data f n) -
  (∫ Y, optimum f α γ h L p v x Y ∂ScanPooled.data f n)

theorem sum (hf : H1Density f) (R : SlopeSumOptimum.Ready n k G f α γ w h L p v) :
    ∑ x ∈ G, gain f n α γ w h L p v x =
      avgLoose G f n α γ w h L p v - SlopeSumOptimum.mean G f n α γ h L p v := by
  have := hf.prob
  unfold gain avgLoose loose SlopeSumOptimum.mean aggregate
  rw [Finset.sum_sub_distrib,integral_finsetSum _ (fun _ hx => SlopeSumFree.integrable (R _ hx)),
    integral_finsetSum _ (fun _ hx => SlopeSumValue.integrable (R _ hx))]

def Small (f : ℝ → ℝ) (S : Bins) (α γ : ℝ) (N : ℕ → ℕ) (A W V Z : ℕ → ℝ) (v : ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ e ∈ S, ∀ x, e.1 < x →
    x + tileWidth (W i) (V i) < e.2 →
    V i * (gain f (N i) α γ (A i) (W i) (V i) (Z i) v x -
           gain f (N i) α γ (A i) (W i) (V i) (Z i) 0 x) ≤
      tileWidth (W i) (V i) * (ε * PressurePair.width γ f S Z V i)

def Summed (f : ℝ → ℝ) (S : Bins) (α γ : ℝ) (N : ℕ → ℕ) (A W V Z : ℕ → ℝ) (v : ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ G, Tiling G S (tileWidth (W i) (V i)) →
    V i * (change G f (N i) α γ (A i) (W i) (V i) (Z i) v -
           increment G f (N i) α γ (W i) (V i) (Z i) v) ≤
      ε * PressurePair.width γ f S Z V i

theorem summed (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1)) (hv : |v| ≤ 1)
    (h : Small f S α γ N A W V Z v) : Summed f S α γ N A W V Z v := by
  intro ε he
  obtain ⟨k,hk⟩ := SlopeSumSample.safe reg hf P ha hg
  filter_upwards [hk,SlopeSumBounds.bounded reg P ha hg,SlopeSumCriterion.near reg.level hp,
    h ε he] with i hi hB hz hx G hG
  obtain ⟨R,hw,hc⟩ := hi
  have h₀ : SlopeSumOptimum.Ready (N i) k G f α γ (A i) (W i) (V i) (Z i) 0 :=
    fun _ hy => site R hw hc P hB hG hz (by norm_num) hy
  have hᵥ : SlopeSumOptimum.Ready (N i) k G f α γ (A i) (W i) (V i) (Z i) v :=
    fun _ hy => site R hw hc P hB hG hz hv hy
  have hloc (x) (hy : x ∈ G) :
      V i * (gain f (N i) α γ (A i) (W i) (V i) (Z i) v x -
             gain f (N i) α γ (A i) (W i) (V i) (Z i) 0 x) ≤
       tileWidth (W i) (V i) * (ε * PressurePair.width γ f S Z V i) := by
    obtain ⟨e,he,hl,hr⟩ := hG.inside x hy
    exact hx e he x hl hr
  have hu := Finset.sum_le_sum hloc
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,sum hf hᵥ,sum hf h₀,Finset.sum_const,
    nsmul_eq_mul,← mul_assoc] at hu
  have hd := zero_lt_one.trans_le (SlopeSumTest.width hf P hs γ Z V i)
  have hh := hu.trans (mul_le_of_le_one_left (mul_pos he hd).le hG.size)
  unfold change increment
  linarith only [hh]

end OracleCount.Penalised.Extreme.Fast.SlopeSumGain
