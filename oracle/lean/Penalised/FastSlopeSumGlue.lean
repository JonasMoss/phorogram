module
public import Penalised.FastSlopeSumFrame
import Mathlib.Tactic

/-! Exact additivity of the realised charge across a family of disjoint slots, including the loss of every untouched long bin. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumGlue
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue SlopeSumPatch SlopeSumBundle SlopeSumTheorem SlopeSumFrame
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
  {X : Ω → Fin n → ℝ} {Y : Fin n → ℝ}
variable {P Q : ℝ → Bins} {z : ℝ}

theorem score_sum (Y : Fin n → ℝ) (B : Bins) (f : ℝ → ℝ) (α γ h L p v : ℝ) :
    scoreAt α γ f h L p v Y B = ∑ e ∈ B, scoreAt α γ f h L p v Y {e} := by
  simp only [scoreAt,PressureValue.charge,powerLoss,longs,Finset.sum_filter,Finset.sum_singleton,
    Finset.mul_sum,Finset.sum_sub_distrib]
  rw [criterion_sum α p Y B,Finset.mul_sum]

theorem score_glue (hB : Frame w G (tileWidth h L) B) (hs : Separate G (tileWidth h L))
    (hP : ∀ x ∈ G, Piece x (x+tileWidth h L) (P x)) (Y : Fin n → ℝ) (f : ℝ → ℝ)
    (α γ p v : ℝ) :
    scoreAt α γ f h L p v Y (SlopeSumFrame.glue B G P) =
      scoreAt α γ f h L p v Y B + SlopeSumBundle.total G f α γ h L p v Y P := by
  rw [score_sum,SlopeSumFrame.glue,Finset.sum_union (SlopeSumFrame.disjoint hB hP),
    Finset.sum_biUnion (SlopeSumFrame.pairwise hs hP),← score_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => (score_sum Y (P x) f α γ h L p v).symm)

theorem swap (hB : Frame w G (tileWidth h L) B) (hs : Separate G (tileWidth h L))
    (hP : admissible G f α γ h L p v P) (hQ : legal G w h L Q)
    (hu : SlopeSumBundle.total G f α γ h L p v Y P ≤ SlopeSumBundle.total G f α γ h L p 0 Y Q + z) :
    Valid w (SlopeSumFrame.glue B G Q) ∧
    scoreAt α γ f h L p v Y (SlopeSumFrame.glue B G P) ≤
      scoreAt α γ f h L p 0 Y (SlopeSumFrame.glue B G Q) + z - v * PressureValue.charge γ f h L Y B := by
  refine ⟨SlopeSumFrame.valid hB hs hQ,?_⟩
  rw [score_glue hB hs (fun x hx => (hP _ hx).1),score_glue hB hs (fun x hx => (hQ _ hx).1)]
  simp only [scoreAt,zero_mul,sub_zero]
  linarith only [hu]

theorem replace (hB : Valid w B) (ht : 0 < tileWidth h L) (hs : Separate G (tileWidth h L))
    (hP : admissible G f α γ h L p v P) (hsub : ∀ x ∈ G, P x ⊆ B)
    (hex : Exchange G f α γ w h L p v Y z) :
    ∃ Q, legal G w h L Q ∧ admissible G f α γ h L p 0 Q ∧
      Valid w (SlopeSumFrame.glue (B \ G.biUnion P) G Q) ∧
      scoreAt α γ f h L p v Y B ≤ scoreAt α γ f h L p 0 Y (SlopeSumFrame.glue (B \ G.biUnion P) G Q) +
        z - v * PressureValue.charge γ f h L Y (B \ G.biUnion P) := by
  obtain ⟨Q,hQ,hq,hu⟩ := hex
  have hc := swap (extract hB ht (fun x hx => (hP x hx).1) hsub) hs hP hQ (hu _ hP)
  rw [restore hsub] at hc
  exact ⟨Q,hQ,hq,hc⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumGlue
