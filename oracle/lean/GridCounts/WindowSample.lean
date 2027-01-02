module
public import GridCounts.WindowBoundary
public import GridCounts.WindowMomentSample
import Mathlib.Tactic

/-! # Simultaneous window bounds for sample histogram fits

For oracle/notes/ratio-one-general.md, §3, Corollary 3. One cell
envelope and one error suffice for all eligible targets, prices and
minimizers. In particular the target may depend on the observations.
-/

open Set MeasureTheory Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {n r : ℕ} {T G β₀ a A B L U σ : ℝ} {z : Fin n → ℝ}
  {K : Fin r → (Fin n → ℝ) → ℝ}

def windowFee (z : Fin n → ℝ) (T G : ℝ) (q : ℝ → ℝ) (β : ℝ) :=
  histogramFee (observedMass n (draw n z)) q (samplePrice n T G β)

/-- The two alternatives from the sample part of Lemma 1. -/
structure WindowFit (z : Fin n → ℝ) (T G β₀ a A B L U σ : ℝ) (q : ℝ → ℝ) (β : ℝ)
    (x : ℕ → ℝ) (j : ℕ) : Prop where
  slope : PhysicalSlope A B σ q
  price : |β| ≤ β₀
  best : BestPath (latticeSites a (1/G)) (windowFee z T G q β) x j
  left : x 0 ≤ L
  right : U ≤ x j
  region : (A ≤ x 0 ∧ x j ≤ B) ∨
    (A+(B-A)/4 ≤ L ∧ U ≤ B-(B-A)/4 ∧
      ∀ k < j, x k ≤ B-(B-A)/4 → A+(B-A)/4 ≤ x (k+1) → x (k+1)-x k ≤ (B-A)/4)

theorem WindowFit.mem {q : ℝ → ℝ} {β t : ℝ} {j : ℕ} {p : ℕ → ℝ}
    (h : WindowFit z T G β₀ a A B L U σ q β p j)
    (ht : NaturalSite n (observedMass n (draw n z)) T G β₀ a A B L U σ t) :
    t ∈ p '' Iic j := by
  obtain ⟨k,_,hk,he⟩ := ht.2.2 h.slope h.price h.best h.left h.right h.region
  exact ⟨k,hk.le,he⟩

/-- Deterministic part of the cell count input to Corollary 3. -/
def WindowEnvelope (T G β₀ a A B L U σ : ℝ) (K : Fin r → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ z q β x j, WindowFit z T G β₀ a A B L U σ q β x j →
    ∀ i, ((x '' Iic j ∩ windowCell T L U i).ncard : ℝ) ≤ K i z

/-- The same error bounds every count, with either choice of extremum. -/
def WindowBounds (T G β₀ a A B L U σ : ℝ) (err : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ z q β x j, WindowFit z T G β₀ a A B L U σ q β x j →
    let D := optimalCounts (latticeSites a (1/G)) (windowFee z T G q β) L U
    let X := x '' Iic j ∩ Icc L U
    (↑(sInf D) : ℝ) ≤ X.ncard + err z ∧ (X.ncard : ℝ) ≤ ↑(sSup D) + err z

theorem WindowEnvelope.bounds (h : WindowEnvelope T G β₀ a A B L U σ K)
    (ht : 0 < T) (hg : 0 < G) (hL : A ≤ L) (hU : U ≤ B)
    (hl : L ∈ latticeSites a (1/G)) (hu : U ∈ latticeSites a (1/G)) (hlu : L < U)
    (hlen : (r:ℝ)-1 < T*(U-L)) (hlen' : T*(U-L) ≤ r) :
    WindowBounds T G β₀ a A B L U σ
      (windowCharge (cellMiss n T G β₀ a A B L U σ) K) := by
  intro z q β x j hx
  have hmesh : 0 < 1/G := by positivity
  have hr : 0 < r := Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos ht (sub_pos.mpr hlu)) hlen')
  obtain ⟨y,m,hy₀,hym,hy⟩ := lattice_best_path (windowFee z T G q β) hmesh hl hu hlu
  have hy' : WindowFit z T G β₀ a A B L U σ q β y m :=
    ⟨hx.slope,hx.price,hy,hy₀.le,hym.ge,Or.inl ⟨hL.trans hy₀.ge,hym.le.trans hU⟩⟩
  refine hx.best.window_charge hy hy₀ hym (sampleSites_finite a L U hmesh)
    (windowCell_cover ht hr hlen') ?_ ?_ (h _ _ _ _ _ hy')
  · intro i he
    obtain ⟨c,d,hc,hd,hcd,hcell⟩ := cellMiss_bracket ht hlen he
    exact ⟨c,⟨hx.mem hc,hy'.mem hc⟩,d,⟨hx.mem hd,hy'.mem hd⟩,hcd,hcell⟩
  · intro i
    exact le_trans (Nat.cast_le.mpr (ncard_le_ncard (inter_subset_inter inter_subset_left
      Subset.rfl) (((finite_Iic j).image x).inter_of_left _))) (h _ _ _ _ _ hx i)

end OracleCount.GridCone
