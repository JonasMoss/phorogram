module
public import Penalised.FastLocateMenu
import Mathlib.Tactic

/-! Localisation for the empirical penalty of a one-unit near-maximizer. No common choice of maximizers across prices is required. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateOffset
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong LocateWeight ScanBlocks LocateMenu LocateProbe
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

variable (r : Row N L h W z f α fit) (hf : H1Density f) (P : Conditions f D S b U)
include r hf P

theorem of_paid (hS : S.Nonempty)
    (hw : Tendsto (fun i => paid f α (fit i) (h i)) atTop (𝓝 (LocateLong.target f α S))) :
    Tendsto (offset z L) atTop atTop := by
  let F := menu α W z fit
  let A := fun i p => paid f α (F i p) (h i)
  let R := fun i p => MarkedRisk.risk α f (F i p) (h i) (L i)
  refine LossProbe.localise (price := z) (W := A) (short := R)
    (long := fun i p => A i p - R i p) (e := fun i => 2*h i)
    (T := LocateLong.target f α S) r.reg.level (MarkedRisk.positive hf P hS α) ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [A,F,same] using hw
  · simpa only [mul_zero] using r.reg.h_zero.const_mul 2
  · exact fun _ hy => LocateWeight.limit (row r hy) hf P
  · exact fun _ hy hx hu => LocateProbe.relative (row r hy) hf P r.power hx hu
  · exact Eventually.of_forall fun _ _ _ => (sub_add_cancel _ _).le
  simpa only [A,F,same] using comparison r hf

theorem paid_iff (hS : S.Nonempty) :
    Tendsto (fun i => paid f α (fit i) (h i)) atTop (𝓝 (LocateLong.target f α S)) ↔
      Tendsto (offset z L) atTop atTop := by
  refine ⟨of_paid r hf P hS,fun hx => ?_⟩
  simpa only [sub_add_cancel,add_zero] using
    (LocateWeight.limit r hf P).add (LocateProbe.vanish r hf P r.power hx)

end OracleCount.Penalised.Extreme.Fast.LocateOffset
