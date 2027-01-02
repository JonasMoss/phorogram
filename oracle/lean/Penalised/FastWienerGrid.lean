module
public import Penalised.FastWienerMove
import Mathlib.Tactic

/-! Simultaneous rounding of every continuous candidate on a good Wiener path. See oracle/notes/response-tubes.md, From the derivative to the pressure. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerGrid
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine WienerTile WienerLimit SurvivalGrid WienerFloor WienerPerturb WienerMove
open scoped Classical

variable {m : ℕ} {G : Grid m} {δ x t : ℝ} {D : Bins} {W : Path}

def fine (G : Grid m) (W : Path) := ∑ i ∈ Finset.range (m+1), amp (i*G.step) G.step W ^ 8

theorem fine_nonneg (G : Grid m) (W : Path) : 0 ≤ fine G W :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem fine_int (G : Grid m) : Integrable (fine G) wiener :=
  integrable_finsetSum _ fun _ _ => amp_int (mul_nonneg (Nat.cast_nonneg _) G.pos.le) G.pos _

theorem fine_avg (G : Grid m) :
    (∫ W, fine G W ∂wiener) = ((m:ℝ)+1)*(G.step^4 * WienerClock.moment 8) := by
  have ha (i : ℕ) : 0 ≤ i*G.step := mul_nonneg (Nat.cast_nonneg _) G.pos.le
  have he : (√G.step)^8 = G.step^4 := by
    rw [show 8 = 2*4 by decide,pow_mul,sq_sqrt G.pos.le]
  unfold fine
  rw [integral_finsetSum _ (fun i _ => amp_int (ha i) G.pos 8)]
  simp only [fun i => amp_avg (ha i) G.pos 8,he,Finset.sum_const,nsmul_eq_mul,Finset.card_range,
    Nat.cast_add,Nat.cast_one]

theorem increment (hf : fine G W ≤ δ^8) (hd : 0 < δ) (hx : 0 ≤ x) (hx' : x ≤ m*G.step) :
    |W (down G x)-W x| ≤ δ := by
  have hi : ⌊x/G.step⌋₊ ∈ Finset.range (m+1) := by
    rw [Finset.mem_range,Nat.lt_succ_iff]
    exact Nat.cast_le.mp (((le_div_iff₀ G.pos).mpr (WienerFloor.gap G hx).1).trans ((div_le_iff₀ G.pos).mpr hx'))
  have hu : amp (down G x) G.step W ^ 8 ≤ fine G W :=
    Finset.single_le_sum (f := fun i : ℕ => amp (i*G.step) G.step W ^ 8) (by intros; positivity) hi
  rw [abs_sub_comm]
  exact (point W G.pos (WienerFloor.gap G hx)).trans (le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) hd.le (hu.trans hf))

theorem cost (hu : aligned G (1/2)) (hs : G.step ≤ 1/2) (hd : 0 < δ) (hl : G.step ≤ δ)
    (hf : fine G W ≤ δ^8) (ht : |t| ≤ 1) (h : Fits 0 (m*G.step) D) :
    sumCost W t (WienerMap.image (down G) D) ≤ sumCost W t D + δ*reserve (m*G.step) W := by
  obtain ⟨hv,hi⟩ := WienerFloor.rounded G hu h
  have hv' := WienerCost.fits hv
  let φ := WienerMap.pair (down G)
  have sh (e : Bin) (he : e ∈ D) : φ e ∈ WienerMap.image (down G) D := Finset.mem_image_of_mem _ he
  have term (e : Bin) (he : e ∈ D) :
      bill W t (φ e) ≤ bill W t e + δ*unitCost (slot (φ e)) W := by
    obtain ⟨ha,hb,hc⟩ := h.1.proper _ he
    obtain ⟨hl₁,hl₂⟩ := WienerFloor.gap G ha
    obtain ⟨hr₁,hr₂⟩ := WienerFloor.gap G (ha.trans hb.le)
    obtain ⟨hs₁,hs₂,_⟩ := bounds hv' (sh e he)
    change down G e.1 < _ at hs₂
    have hH := (h.2 _ he).2
    refine WienerMove.bound W (W ((slot (φ e):ℝ)/2)) hl₁ hr₁ (by linarith) (by linarith)
      (hv'.2 _ (sh e he)) (h.2 _ he) ?_ (increment hf hd ha (hb.le.trans hc))
      (increment hf hd (ha.trans hb.le) hc) ht
    intro y hy
    exact point W (by norm_num : (0:ℝ) < 3) ⟨hs₁.trans hy.1,by linarith only [hs₂,hH,hl₂,hs,hy.2]⟩
  have hsum : ∑ e ∈ D, unitCost (slot (φ e)) W ≤ reserve (m*G.step) W := by
    have hj : InjOn (fun e => slot (φ e)) ↑D :=
      fun _ he _ hf heq => hi he hf (WienerReserve.inject hv' (sh _ he) (sh _ hf) heq)
    refine Finset.sum_le_sum_of_injOn _ hj ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => by unfold unitCost; positivity)
    intro i hi'
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi'
    exact (bounds hv' (sh _ he)).2.2
  unfold sumCost WienerMap.image
  rw [Finset.sum_image hi]
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hd.le)

end OracleCount.Penalised.Extreme.Fast.WienerGrid
