module
public import Penalised.FastSlopeSumSandwich
import Mathlib.Tactic

/-! Uniform margins for small bins in local trials. See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunScale
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumEnvelope ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumBounds SlopeSumFit SlopeSumMarked SlopeSumClip SlopeSumFree SlopeSumTrial SlopeSumTileSplit SlopeSumTileBound SlopeSumInsertion PressureValue OuterCode SlopeSumOffer SlopeSumCap AttainedPrice AttainedInfimum AttainedFamily SlopeSumCapMean SlopeSumSelector SlopeSumKeep SlopeSumSelectorTilt SlopeSumActive SlopeSumResponse SlopeSumTerminalValue SlopeSumPatch SlopeSumLongScan SlopeSumTerminal ShapeResidual
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A Z : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {H : (ℝ × ℝ) → ℝ} {δ : ℝ}

variable {E : Set (Fin n → ℝ)} {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)}
  {Λ : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins} {ε : ℝ}
/-- A single event will work for every allowed tilt and surcharge. -/
def Separated (f : ℝ → ℝ) (Y : Fin n → ℝ) (B : Bins) (h L p δ R T : ℝ) :=
  (∀ e ∈ B, e.2-e.1 < R*h) ∧
  (∀ a b c, (a,b) ∈ B → (b,c) ∈ B → b-a < δ*h → c-b < δ*h → False) ∧
  (∀ a b, (a,b) ∈ B → b-a < δ*h →
    b-a ≤ h/L^6 ∧ p-T*log L ≤ score (densLaw (ext f)) (Ico a b) Y ^ 2)

/-- Margin in score units allowing for four removed bins and one insertion. -/
def margin (l α K c : ℝ) := 7 + (9*(K+c)+1)*ShapeIsolate.slack α l

theorem margin_pos (hl : 0 < l) (hk : 0 ≤ K) (hc : 0 ≤ c) :
    0 < margin l α K c := by unfold margin ShapeIsolate.slack;positivity

theorem unit (hl : 0 < l) (ha : 0 ≤ α) (hv : l/2 ≤ v) :
    1/v^α ≤ ShapeIsolate.slack α l :=
  div_le_div_of_nonneg_left zero_le_one (rpow_pos_of_pos (half_pos hl) _)
    (rpow_le_rpow (half_pos hl).le hv ha)

theorem budget (hl : 0 < l) (hk : 0 ≤ K) (hlog : 1 ≤ log L) (hq : q ≤ c*log L) :
    (9*(K+q)+1)*ShapeIsolate.slack α l + 7 ≤ margin l α K c*log L := by
  have hs : 0 < ShapeIsolate.slack α l := by unfold ShapeIsolate.slack;positivity
  unfold margin
  linarith only [hlog,mul_le_mul_of_nonneg_right hq hs.le,
    mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (9*K+1)*ShapeIsolate.slack α l)]

theorem mark (hk : 0 ≤ K) (hv : |v| ≤ 1) (hq : 0 ≤ q) (γ : ℝ) (f : ℝ → ℝ)
    (h L : ℝ) (hL' : 0 ≤ L) (Y : Fin n → ℝ) (e : ℝ × ℝ) :
    |reward γ f h L K v q Y e| ≤ K+q := by
  by_cases he : e.2-e.1 ≤ h/L^6
  · rw [(SlopeSumOffer.short hk hL' γ f v q Y he).1,abs_neg,abs_of_nonneg hq]
    exact le_add_of_nonneg_left hk
  exact (SlopeSumOffer.long hk hv γ f q Y (lt_of_not_ge he)).trans (le_add_of_nonneg_right hq)

theorem small_log (hL : Tendsto V atTop atTop) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, C*log (V i) ≤ ε*V i := by
  have ht : Tendsto (fun i => C*log (V i)/V i) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_zero,← mul_div_assoc] using
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL).const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds he),hL.eventually (eventually_gt_atTop 0)]
    with i hi hp
  exact (div_le_iff₀ hp).mp hi.le

end OracleCount.Penalised.Extreme.Fast.SlopeSumRunScale
