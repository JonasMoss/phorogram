module
public import GridCounts.PriceTotal
public import GridCounts.WindowMomentSample
public import GridCounts.WindowBoundary
import Mathlib.Tactic

/-! # Trimming a Gaussian window at common sites

For oracle/notes/ratio-one-general.md §3, (3.2). Charge a unit cell
only when the two ends fail to supply common knots around that cell.
The measurable hull preserves the failure probability.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {n r : ℕ} {u U price : ℝ} {p : Path × Path} {x : ℕ → ℝ}

def lineFlank (u L : ℝ) (i : Fin r) : Set (Path × Path) :=
  if windowDepth i ≤ 1 then univ else
    toMeasurable lineLaw {p | ¬ lineSite (linePath p) 0 u L ((windowDepth i - 1:ℕ):ℝ)}

theorem lineFlank_meas (u L : ℝ) (i : Fin r) : MeasurableSet (lineFlank u L i) := by
  unfold lineFlank
  split
  · exact MeasurableSet.univ
  · exact measurableSet_toMeasurable _ _

theorem lineFlank_rate {C c : ℝ}
    (h : ∀ L d : ℝ, 1 ≤ d → lineLaw.real {p | ¬ lineSite (linePath p) 0 u L d} ≤
      C * exp (-c*√d)) (L : ℝ) (i : Fin r) (hi : 1 < windowDepth i) :
    lineLaw.real (lineFlank u L i) ≤ C * exp (-c*√((windowDepth i - 1:ℕ):ℝ)) := by
  have hd : 1 ≤ windowDepth i - 1 := by omega
  rw [lineFlank,ite_eq_right hi.not_ge,Measure.real,measure_toMeasurable]
  exact h L _ (by exact_mod_cast hd)

def lineMiss (u U : ℝ) (i : Fin r) :=
  lineFlank u 0 i ∪ lineFlank u (U-((windowDepth i - 1:ℕ):ℝ)) i

theorem lineMiss_bracket {y : ℕ → ℝ} {m : ℕ} {i : Fin r}
    (hp : price ∈ Icc (-(u/10^13)) (1/10^26))
    (hx : BestPath (latticeSites 0 u) (fee (linePath p) id price) x n)
    (hy : BestPath (latticeSites 0 u) (fee (linePath p) id price) y m)
    (hl : x 0 ≤ 0) (hr : U ≤ x n) (h0 : y 0 = 0) (hm : y m = U)
    (hlen : (r:ℝ)-1 < U) (h : p ∉ lineMiss u U i) :
    ∃ c ∈ (x '' Iic n) ∩ (y '' Iic m), ∃ d ∈ (x '' Iic n) ∩ (y '' Iic m),
      c < d ∧ windowCell 1 0 U i ⊆ Icc c d := by
  have hi : 1 < windowDepth i := by
    by_contra! hs
    exact h (Or.inl (by simp [lineFlank,hs]))
  let k : ℝ := ((windowDepth i - 1:ℕ):ℝ)
  have good (L : ℝ) (hg : p ∉ lineFlank u L i) : lineSite (linePath p) 0 u L k := by
    rw [lineFlank,ite_eq_right hi.not_ge] at hg
    exact by_contra fun hn => hg (subset_toMeasurable _ _ hn)
  obtain ⟨a,_,ha,hA⟩ := good 0 (fun h' => h (Or.inl h'))
  obtain ⟨b,_,hb,hB⟩ := good (U-k) (fun h' => h (Or.inr h'))
  have kl : k < i.val := by
    dsimp [k]
    exact_mod_cast (by unfold windowDepth at *; omega : windowDepth i - 1 < i.val)
  have kr : (i.val:ℝ)+1+k ≤ (r:ℝ)-1 := by
    rw [le_sub_iff_add_le]
    dsimp [k]
    exact_mod_cast (by unfold windowDepth at *; omega : i.val+1+(windowDepth i - 1)+1 ≤ r)
  have mem {L t : ℝ} (ht : forcesSite (linePath p) 0 u L k t) (hl' : 0 ≤ L) (hr' : L+k ≤ U) :
      t ∈ (x '' Iic n) ∩ (y '' Iic m) := by
    obtain ⟨j,_,hj,he⟩ := ht hp.1 hp.2 (Or.inl hx) (hl.trans hl') (hr'.trans hr)
    obtain ⟨v,_,hv,he'⟩ := ht hp.1 hp.2 (Or.inl hy) (by linarith) (by linarith)
    exact ⟨⟨j,hj.le,he⟩,⟨v,hv.le,he'⟩⟩
  have hu : k ≤ U := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
  refine ⟨a,mem hA le_rfl (by linarith),b,mem hB (by linarith) (by linarith),
    by linarith [ha.2,hb.1],?_⟩
  simp only [windowCell,div_one,zero_add]
  exact Icc_subset_Icc (by linarith [ha.2]) ((min_le_right _ _).trans (by linarith [hb.1]))

end OracleCount.GridCone
