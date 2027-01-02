module
public import Penalised.FastSlopeSumValue
import Mathlib.Tactic

/-! Optimising the tiling simultaneously, without selecting maximisers. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOptimum
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue SlopeSumPatch SlopeSumBundle SlopeSumTheorem SlopeSumFrame SlopeSumGlue SlopeSumCrude SlopeSumEnvelope SlopeSumSample SlopeSumFit OuterCode SlopeSumCode SlopeSumValue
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

def Ready (n k : ℕ) (G : Finset ℝ) (f : ℝ → ℝ) (α γ w h L p v : ℝ) :=
  ∀ x ∈ G, Site n k f α γ w h L p v x

def aggregate (G : Finset ℝ) (f : ℝ → ℝ) (α γ h L p v : ℝ) (Y : Fin n → ℝ) :=
  ∑ x ∈ G, optimum f α γ h L p v x Y

def mean (G : Finset ℝ) (f : ℝ → ℝ) (n : ℕ) (α γ h L p v : ℝ) :=
  ∫ Y, aggregate G f α γ h L p v Y ∂ScanPooled.data f n

theorem Ready.integrable [IsFiniteMeasure ν] (R : Ready n k G f α γ w h L p v) :
    Integrable (aggregate G f α γ h L p v) ν :=
  integrable_finsetSum G fun x hx => SlopeSumValue.integrable (R x hx)

theorem Ready.bound (R : Ready n k G f α γ w h L p v)
    (ht : Tiling G S (tileWidth h L)) (Y : Fin n → ℝ) :
    |aggregate G f α γ h L p v Y| ≤ SlopeSumEnvelope.ceiling n k := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    fun x hx => SlopeSumValue.bound (R x hx) Y).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_of_le_one_left (by unfold SlopeSumEnvelope.ceiling; positivity) ht.size

theorem Ready.above (R : Ready n k G f α γ w h L p v)
    (hP : admissible G f α γ h L p v P) (Y : Fin n → ℝ) :
    SlopeSumBundle.total G f α γ h L p v Y P ≤ aggregate G f α γ h L p v Y :=
  Finset.sum_le_sum fun x hx => SlopeSumValue.above (R _ hx) Y (hP x hx)

theorem Ready.below (R : Ready n k G f α γ w h L p v)
    (hu : ∀ P, admissible G f α γ h L p v P → SlopeSumBundle.total G f α γ h L p v Y P ≤ z) :
    aggregate G f α γ h L p v Y ≤ z := by
  apply le_of_forall_pos_le_add
  intro ε he
  let d := ε / (G.card+1:ℝ)
  have hd : 0 < d := by unfold d; positivity
  choose! P hP hp using fun x hx => SlopeSumValue.approx (R x hx) Y hd
  have hm := Finset.sum_le_sum hp
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hm
  have hb : (G.card:ℝ)*d ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  exact hm.trans (add_le_add (hu P hP) hb)

theorem exchange (Rv : Ready n k G f α γ w h L p v) (R₀ : Ready n k G f α γ w h L p 0)
    (hex : Exchange G f α γ w h L p v Y z) :
    aggregate G f α γ h L p v Y ≤ aggregate G f α γ h L p 0 Y + z := by
  obtain ⟨C,_,hc,hu⟩ := hex
  exact Rv.below fun D hD => (hu _ hD).trans (add_le_add_left (R₀.above hc Y) _)

end OracleCount.Penalised.Extreme.Fast.SlopeSumOptimum
