module

public import PseudoRegular.PhaseBoxes
import Mathlib.Tactic

open Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

/-- Pay the cost of moving from a phase-box representative to a nearby
length and comparing the two centered quadratic forms. -/
theorem phase_slack {B a : ℝ} (hb : 0 < B) (ha : 0 < a) :
    ∃ h : ℝ, 0 < h ∧ ∀ᶠ L : ℝ in atTop, ∀ l l' : ℝ,
      L ≤ l → l ≤ 2*L → L ≤ l' → l' ≤ 2*L → |l-l'| ≤ h*L →
      √(binRate*l'*log (1+l')) + 2*√((110*h*B*L)*(30*log L)) + 2020*(30*log L) ≤
      √(binRate*l*log (1+l)) + a*√(L*log L) := by
  have hv := binRate_pos
  let h := min ((a/3)^2/(3*binRate)) ((a/3)^2/(13200*B))
  have hh : 0 < h := by unfold h; positivity
  have hh1 : h*(3*binRate) ≤ (a/3)^2 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hh2 : h*(13200*B) ≤ (a/3)^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨h,hh,?_⟩
  have ht := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.sqrt).const_mul (2020*30)
  rw [sqrt_zero,mul_zero] at ht
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_log_atTop.const_mul_atTop hh).eventually (eventually_ge_atTop (log 3)),
    ht.eventually_lt_const (show 0 < a/3 by positivity)] with L hL h3 hl
  intro l l' h1 _ h1' h2' hdiff
  have hL0 : 0 < L := by linarith
  have hl0 := hL0.trans_le h1
  have hl0' := hL0.trans_le h1'
  have hlog := log_pos hL
  have hsmall : 2020*(30*log L) ≤ a/3*√(L*log L) := by
    have heq : √(log L/L) * √(L*log L) = log L := by
      rw [← sqrt_mul (by positivity),show log L/L*(L*log L) = (log L)^2 by field_simp,
        sqrt_sq hlog.le]
    have hx := mul_le_mul_of_nonneg_right hl.le (sqrt_nonneg (L*log L))
    change 2020*30*√(log L/L)*√(L*log L) ≤ _ at hx
    rw [mul_assoc,heq] at hx
    linarith
  have hnoise : 2*√((110*h*B*L)*(30*log L)) ≤ a/3*√(L*log L) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow (a/3),sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hh2 (show 0 ≤ L*log L by positivity)]
  have hlog1 : log L ≤ log (1+l) := log_le_log hL0 (by linarith)
  have hlog2 : log (1+l') ≤ log L + h*log L := by
    change log 3 ≤ h*log L at h3
    refine (log_le_log (by positivity : 0 < 1+l') (show 1+l' ≤ L*3 by linarith)).trans ?_
    rw [log_mul hL0.ne' (by norm_num)]
    linarith
  have hlen : binRate*l'*log (1+l') ≤ binRate*l*log (1+l) + (a/3)^2*(L*log L) := by
    have h' : l' ≤ l + h*L := by linarith [neg_le_abs (l-l')]
    have h'' : l'*log (1+l') ≤ l*log (1+l) + 3*h*(L*log L) := by
      linarith only [mul_le_mul_of_nonneg_left hlog2 hl0'.le,
        mul_le_mul_of_nonneg_left hlog1 hl0.le,mul_le_mul_of_nonneg_right h' hlog.le,
        mul_le_mul_of_nonneg_right h2' (mul_nonneg hh.le hlog.le)]
    linarith only [mul_le_mul_of_nonneg_left h'' hv.le,
      mul_le_mul_of_nonneg_right hh1 (show 0 ≤ L*log L by positivity)]
  have hmove : √(binRate*l'*log (1+l')) ≤ √(binRate*l*log (1+l)) + a/3*√(L*log L) := by
    have hh0 := hlog.trans_le hlog1
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [add_sq,sq_sqrt (by positivity),mul_pow (a/3),sq_sqrt (by positivity)]
    linarith [show 0 ≤ 2 * √(binRate*l*log (1+l)) * (a/3 * √(L*log L)) by positivity]
  linarith

end OracleCount.PseudoRegular
