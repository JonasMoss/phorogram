module
public import Penalised.FastWienerRepair
import Mathlib.Tactic

/-! Compare random upper and lower bounds on real horizons without selecting a continuum optimum. See oracle/notes/response-dilation.md, Model and finite horizons. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerTile
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine
open scoped Classical

variable {a T H t y z : ℝ} {D : Bins}

theorem forward (h : Fits 0 T D) (ht : 0 ≤ T) (a : ℝ) :
    Fits a (a+T) (stretch a 1 D) := by
  have hw (e) (he : e ∈ D) : atTime a 1 e.2-atTime a 1 e.1 ∈ Icc (1/2:ℝ) 2 := by
    simpa [atTime] using h.2 _ he
  simpa [atTime,stretch] using mapFits h (WienerAffine.mono a 1) hw ht

theorem back (h : Fits a (a+T) D) (ht : 0 ≤ T) : Fits 0 T (stretch (-a) 1 D) := by
  have hw (e) (he : e ∈ D) : atTime (-a) 1 e.2-atTime (-a) 1 e.1 ∈ Icc (1/2:ℝ) 2 := by
    simpa [atTime] using h.2 _ he
  simpa [atTime,stretch] using mapFits h (WienerAffine.mono (-a) 1) hw (by linarith)

theorem shift_cost (h : Fits 0 T D) (W : Path) (a t : ℝ) :
    sumCost W t (stretch a 1 D) = sumCost (look a 1 W) t D := by
  simpa [weighted,bill,sumCost,viewed] using WienerAffine.total a zero_lt_one t W h

theorem unshift_cost (h : Fits a (a+T) D) (ht : 0 ≤ T) (W : Path) (t : ℝ) :
    sumCost (look a 1 W) t (stretch (-a) 1 D) = sumCost W t D := by
  rw [← shift_cost (back h ht)]
  have he : stretch a 1 (stretch (-a) 1 D) = D := by
    unfold stretch WienerMap.image
    rw [Finset.image_image]
    have hf : (fun e => WienerMap.pair (atTime a 1) (WienerMap.pair (atTime (-a) 1) e)) = id := by
      ext <;> simp [WienerMap.pair,atTime]
    rw [Function.comp_def,hf,Finset.image_id]
  rw [he]

def Lower (t T y : ℝ) : Prop :=
  ∃ Y : Path → ℝ, Integrable Y wiener ∧ y ≤ (∫ W, Y W ∂wiener) ∧
    ∀ W D, Fits 0 T D → Y W ≤ sumCost W t D

def Upper (t T y : ℝ) : Prop :=
  ∃ Y : Path → ℝ, Integrable Y wiener ∧ (∫ W, Y W ∂wiener) ≤ y ∧
    ∀ W, ∃ D, Fits 0 T D ∧ sumCost W t D ≤ Y W

theorem sandwich (h : Lower t T y) (k : Upper t T z) : y ≤ z := by
  obtain ⟨Y,hi,hm,hl⟩ := h
  obtain ⟨Z,hj,hn,hu⟩ := k
  refine hm.trans ((integral_mono hi hj ?_).trans hn)
  intro W
  obtain ⟨D,hd,hv⟩ := hu W
  exact (hl W D hd).trans hv

theorem join (h : Upper t T y) (k : Upper t H z) (ht : 0 ≤ T) (hh : 0 ≤ H) :
    Upper t (T+H) (y+z) := by
  obtain ⟨Y,hi,hm,hl⟩ := h
  obtain ⟨Z,hj,hn,hu⟩ := k
  have hs := WienerClock.law ht zero_lt_one
  have hi' := hs.integrable_comp_of_integrable hj
  refine ⟨fun W => Y W + Z (look T 1 W),hi.add hi',?_,fun W => ?_⟩
  · erw [integral_add hi hi',avg hs hj]
    exact add_le_add hm hn
  obtain ⟨D,hd,hv⟩ := hl W
  obtain ⟨E,he,hw⟩ := hu (look T 1 W)
  refine ⟨_,WienerMap.append hd (forward he hh T) ht (by linarith),?_⟩
  rw [WienerMap.add hd (forward he hh T),shift_cost he]
  exact add_le_add hv hw

theorem divide (h : Lower t T y) (k : Lower t H z)
    (ht : 4 ≤ T) (hh : 4 ≤ H) (hp : |t| ≤ 1) : Lower t (T+H) (y+z-WienerRepair.price) := by
  obtain ⟨Y,hi,hm,hl⟩ := h
  obtain ⟨Z,hj,hn,hu⟩ := k
  have hs := WienerClock.law (by linarith : 0 ≤ T) zero_lt_one
  have hi' := hs.integrable_comp_of_integrable hj
  obtain ⟨hf,hf'⟩ := mean_fee ht
  refine ⟨fun W => Y W + Z (look T 1 W) - fee T W,(hi.add hi').sub hf,?_,fun W D hd => ?_⟩
  · erw [integral_sub (hi.add hi') hf,integral_add hi hi',avg hs hj,hf']
    linarith
  obtain ⟨A,B,ha,hb,hc⟩ := WienerRepair.cut W hd ht hh hp
  have hh' : 0 ≤ H := by linarith
  have hq := hu (look T 1 W) _ (back hb hh')
  rw [unshift_cost hb hh'] at hq
  linarith only [hl W _ ha,hq,hc]

end OracleCount.Penalised.Extreme.Fast.WienerTile
