module

public import PseudoRegular.LogWindow
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

/-- The negative centered noise of one grid with q bins of w cells each. -/
def countGain (g : ℕ → ℝ) (w q : ℕ) : ℝ :=
  q - ∑ j ∈ Finset.range q, (∑ l ∈ Finset.Ico (j*w) ((j+1)*w), g l)^2 / (w:ℝ)

theorem count_cost (g : ℕ → ℝ) (H : ℝ) {w q : ℕ} (hw : 0 < w) (hq : 0 < q) :
    stretch (modelCost 1 1 (H/↑(q*w)) g) 0 w q =
      H^3/(12*(q:ℝ)^2) + q - countGain g w q := by
  have hh (j : ℕ) : modelCost 1 1 (H/↑(q*w)) g (0+j*w) (0+(j+1)*w) =
      (H/q)^3/12 + (∑ l ∈ Finset.Ico (j*w) ((j+1)*w), g l)^2 / (w:ℝ) := by
    simp only [modelCost,zero_add,one_pow,one_mul,
      show (↑((j+1)*w):ℝ) - ↑(j*w) = w by push_cast; ring]
    rw [Nat.cast_mul q w]
    field_simp
  unfold stretch countGain
  simp_rw [hh]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp
  ring

theorem count_penalty {H q : ℝ} (hq : 0 < q) :
    H^3/(12*q^2)+q - regularK*H =
      (q-binRate*H)^2*(2*q+binRate*H)/(2*q^2) := by
  have hv : 6*binRate^3 = 1 := by
    unfold binRate
    rw [inv_pow,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 6)]
    norm_num
  have hk : regularK = 3*binRate/2 := by unfold regularK binRate; ring
  rw [hk]
  field_simp
  linear_combination (-2*H^3) * hv

theorem menu_penalty {H q : ℝ} (hh : 0 < H) (hlo : binRate*H ≤ q)
    (hhi : (q-binRate*H)^2 ≤ H*√H) :
    H^3/(12*q^2)+q - regularK*H ≤ 3/(2*binRate)*√H := by
  have hv := binRate_pos
  have hq := (mul_pos hv hh).trans_le hlo
  rw [count_penalty hq]
  calc
    _ ≤ (H*√H)*(3*q)/(2*q^2) := by gcongr; linarith
    _ = 3*H/(2*q)*√H := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by field_simp; linarith) (sqrt_nonneg _)

/-- Gaussian maximum on the upper half of a count window of width H^(3/4).
The grid may refine all the counts in that window simultaneously. -/
def MenuMaximum : Prop :=
  ∀ b : ℝ, b < 1 → ∀ᶠ H : ℝ in atTop, ∃ m : ℕ, 0 < m ∧
    ∃ Y : (ℕ → ℝ) → ℝ, Integrable Y gaussLaw ∧
      b*√(binRate*H*log H) ≤ (∫ g, Y g ∂gaussLaw) ∧
      ∀ᵐ g ∂gaussLaw, ∃ w q : ℕ, 0 < w ∧ 0 < q ∧ q*w = m ∧
        binRate*H ≤ q ∧ ((q:ℝ)-binRate*H)^2 ≤ H*√H ∧ Y g ≤ countGain g w q


theorem MenuMaximum.search (h : MenuMaximum) : CountSearch := by
  intro a ha
  obtain ⟨b,hab,hb⟩ := exists_between ha
  have hv := binRate_pos
  have hlim := (Real.tendsto_sqrt_atTop.comp (tendsto_log_atTop.const_mul_atTop hv)).const_mul_atTop
    (sub_pos.mpr hab)
  filter_upwards [h b hb,eventually_gt_atTop 1,hlim.eventually (eventually_ge_atTop (3/(2*binRate)))]
    with H hH h1 hh
  have hh0 := zero_lt_one.trans h1
  have hg : 3/(2*binRate)*√H ≤ (b-a)*√(binRate*H*log H) := by
    rw [mul_right_comm binRate H,Real.sqrt_mul' _ hh0.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (sqrt_nonneg _)
  obtain ⟨m,hm,Y,hi,hy,hw⟩ := hH
  let C := regularK*H+3/(2*binRate)*√H
  refine ⟨m,hm,fun g => C-Y g,(integrable_const _).sub hi,?_,?_⟩
  · filter_upwards [hw] with g h'
    obtain ⟨w,q,hw0,hq,rfl,hlo,hhi,hg'⟩ := h'
    refine (runEdge_le _ hw0 hq (Nat.zero_add _)).trans ?_
    rw [count_cost g H hw0 hq]
    unfold C
    linarith [menu_penalty hh0 hlo hhi]
  · rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]
    unfold C
    linarith

theorem largePrice_of_windows (h : MenuMaximum) (hw : WindowExcess) : LargePrice :=
  largePrice_of_search h.search hw.moving

end OracleCount.PseudoRegular
