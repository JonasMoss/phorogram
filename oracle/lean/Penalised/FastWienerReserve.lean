module
public import Penalised.FastWienerEdge
import Mathlib.Tactic

/-! Uniform first and second moment bounds for path-dependent partitions. See oracle/notes/response-dilation.md, Model and finite horizons. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerReserve
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge
open scoped Classical

variable {T : ℝ} {D : Bins}

def slot (e : Bin) := ⌊2*e.1⌋₊
def slots (T : ℝ) := Finset.range ⌈2*T⌉₊
def unitCost (i : ℕ) (W : Path) := 10000*(1+amp (i/2) 3 W ^ 4)
def reserve (T : ℝ) (W : Path) := ∑ i ∈ slots T, unitCost i W
def K := 3 * (10000*(1+(√3)^4 * WienerClock.moment 4))

theorem one : 1 ≤ K := by
  have h : 0 ≤ WienerClock.moment 4 := integral_nonneg fun _ => by dsimp; positivity
  unfold K
  linarith [show 0 ≤ (√3)^4 * WienerClock.moment 4 by positivity]

theorem bounds (h : Fits 0 T D) {e : Bin} (he : e ∈ D) :
    (slot e:ℝ)/2 ≤ e.1 ∧ e.1 < (slot e:ℝ)/2 + 1/2 ∧ slot e ∈ slots T := by
  obtain ⟨hu,hv,hw⟩ := h.1.proper _ he
  have hl : (slot e:ℝ) ≤ 2*e.1 := Nat.floor_le (by positivity)
  have hr : 2*e.1 < (slot e:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨by linarith,by linarith,Finset.mem_range.mpr ?_⟩
  exact Nat.cast_lt.mp (show (slot e:ℝ) < ⌈2*T⌉₊ by linarith [Nat.le_ceil (2*T)])

theorem inject (h : Fits 0 T D) : InjOn slot ↑D := by
  intro e he f hf hh
  obtain ⟨he₁,he₂,_⟩ := bounds h he
  obtain ⟨hf₁,hf₂,_⟩ := bounds h hf
  rw [hh] at he₁ he₂
  exact (h.1.sep _ he _ hf).resolve_right fun hh' =>
    hh'.elim (fun he' => by linarith [(h.2 e he).1]) (fun hf' => by linarith [(h.2 f hf).1])

theorem charge (W : Path) (h : Fits 0 T D) {e : Bin} (he : e ∈ D) :
    mag W e ^ 2 ≤ unitCost (slot e) W := by
  obtain ⟨ha,hb,_⟩ := bounds h he
  have hm := WienerEdge.window (h.2 _ he) (by norm_num : (0:ℝ) < 3) ha
    (by linarith [(h.2 _ he).2]) W
  unfold unitCost
  linarith only [pow_le_pow_left₀ (basic W e).1 hm 2,
    sq_nonneg (amp ((slot e:ℝ)/2) 3 W ^ 2 - 1),sq_nonneg (amp ((slot e:ℝ)/2) 3 W ^ 2)]

theorem sum_sq (W : Path) (h : Fits 0 T D) :
    ∑ e ∈ D, mag W e ^ 2 ≤ reserve T W := by
  refine Finset.sum_le_sum_of_injOn slot (inject h) ?_ (fun _ he => charge W h he)
    (fun _ _ _ => by unfold unitCost; positivity)
  intro i hi
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
  exact (bounds h he).2.2

theorem sum_mag (W : Path) (h : Fits 0 T D) :
    ∑ e ∈ D, mag W e ≤ reserve T W := by
  apply le_trans _ (sum_sq W h)
  exact Finset.sum_le_sum fun e _ => by nlinarith [(basic W e).2.2.1]

theorem card (h : Fits 0 T D) (ht : 0 < T) : (D.card:ℝ) ≤ 2*T := by
  have hl := ShapePatch.sum_length h.1 ht
  have hh := Finset.sum_le_sum (s := D) fun e he => (h.2 e he).1
  rw [hl,Finset.sum_const,nsmul_eq_mul] at hh
  linarith

theorem unit_int (i : ℕ) : Integrable (unitCost i) wiener :=
  ((integrable_const _).add (amp_int (by positivity : (0:ℝ) ≤ (i:ℝ)/2)
    (by norm_num : (0:ℝ) < 3) 4)).const_mul _

theorem reserve_int (T : ℝ) : Integrable (reserve T) wiener :=
  integrable_finsetSum _ fun i _ => unit_int i

theorem mean_le (ht : 1 ≤ T) : (∫ W, reserve T W ∂wiener) ≤ T*K := by
  have hu (i : ℕ) : (∫ W, unitCost i W ∂wiener) = 10000*(1+(√3)^4 * WienerClock.moment 4) := by
    have ha : 0 ≤ (i:ℝ)/2 := by positivity
    have hb : (0:ℝ) < 3 := by norm_num
    unfold unitCost
    rw [integral_const_mul,integral_add (integrable_const _) (amp_int ha hb 4),
      amp_avg ha hb,integral_const,probReal_univ,one_smul]
  unfold reserve slots
  rw [integral_finsetSum _ (fun i _ => unit_int i)]
  simp only [hu,Finset.sum_const,nsmul_eq_mul,Finset.card_range]
  have hc : (⌈2*T⌉₊:ℝ) ≤ T*3 := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*T)]
  have h : 0 ≤ WienerClock.moment 4 := integral_nonneg fun _ => by dsimp; positivity
  unfold K
  rw [← mul_assoc T]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end OracleCount.Penalised.Extreme.Fast.WienerReserve
