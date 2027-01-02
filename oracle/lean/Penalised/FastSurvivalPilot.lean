module
public import Penalised.FastSurvivalDyadic
public import Penalised.FastRefreshRetention
import Mathlib.Tactic

/-! Transfer the dyadic bound through any Gaussian frame to the expected number of assigned coordinates, even for a data-dependent selection of cells. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalPilot
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalDyadic RefreshNormal RefreshPlan RefreshPilot PressureGrid RefreshBatch
open scoped Classical

variable {m : ℕ} {κ δ : Type} [Fintype δ] {q J : ℕ} {M T : ℝ}
  (G : Grid m) (Y : Frame (Axis m) m) (hm : 0 ≤ M)

def tally (s q J : ℕ) (x : Draw m) :=
  SurvivalCell.total (SurvivalDyadic.cell G s q J hm) (Y.input x)

theorem transferred (s : ℕ) (hb : Budget q J M T) :
    Integrable (fun x => tally G Y hm s q J x ^ 2) (joint (Axis m)) ∧
    (∫ x, tally G Y hm s q J x ^ 2 ∂joint (Axis m)) ≤ envelope q T := by
  have h : MeasurePreserving Y.input (joint (Axis m)) (joint (Fin m)) :=
    ⟨Y.meas,Y.law.map_eq⟩
  have hi := (SurvivalCell.lp (SurvivalDyadic.cell G s q J hm)).integrable_sq
  refine ⟨(h.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  have he : Integrable (fun z => SurvivalCell.total (SurvivalDyadic.cell G s q J hm) z ^ 2)
      ((joint (Axis m)).map Y.input) := by rw [h.map_eq]; exact hi
  unfold tally
  rw [← integral_map Y.meas.aemeasurable he.aestronglyMeasurable,h.map_eq]
  exact SurvivalDyadic.second G s q J hm hb

variable (P : Plan m κ) (k : κ) (s : δ → ℕ) (S : Draw m → Finset δ)

def Covers (q J : ℕ) :=
  ∀ x, RefreshRetention.number P k x ≤ ∑ i ∈ S x, tally G Y hm (s i) q J x

theorem selected (hb : Budget q J M T) (hc : Covers G Y hm P k s S q J)
    {B : ℝ} (hb' : 0 ≤ B) (hs : ∀ x, ((S x).card:ℝ) ≤ B) :
    RefreshRetention.expected P k ^ 2 ≤ B * (Fintype.card δ * envelope q T) :=
  RefreshRetention.cells P k S (fun i => tally G Y hm (s i) q J) hb' hs hc
    (fun i => (transferred G Y hm (s i) hb).1)
    (fun i => (transferred G Y hm (s i) hb).2)

def cost (T : ℝ) := √(10 * constant^4 * T^7)

theorem cost_sq (ht : 0 ≤ T) : cost T ^ 2 = 10 * constant^4 * T^7 :=
  sq_sqrt (by positivity)

theorem fraction (hb : Budget q J M T) (hc : Covers G Y hm P k s S q J)
    {d : ℝ} (hd : 0 ≤ d) (hs : ∀ x, ((S x).card:ℝ) ≤ d^2 * Fintype.card δ) :
    RefreshRetention.expected P k ≤ d * (Fintype.card δ * (q:ℝ)) * cost T := by
  have ht := zero_le_one.trans (budget_one q J hb)
  have hw := selected G Y hm P k s S hb hc (by positivity) hs
  apply le_of_sq_le_sq _ (by unfold cost; positivity)
  rw [mul_pow,cost_sq ht]
  exact hw.trans_eq (by unfold envelope; ring)

theorem all (hb : Budget q J M T) (hc : Covers G Y hm P k s S q J) :
    RefreshRetention.expected P k ≤ Fintype.card δ * (q:ℝ) * cost T := by
  simpa only [one_mul] using fraction G Y hm P k s S hb hc zero_le_one
    (fun x => by simpa using Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_univ (S x)))

end OracleCount.Penalised.Extreme.Fast.SurvivalPilot
