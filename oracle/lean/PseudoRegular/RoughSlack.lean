module

public import PseudoRegular.PhaseNet
import Mathlib.Tactic

open Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

/-- Tail level covering polynomially many representatives at each count. -/
def roughLevel (L q t : ℝ) := 100 * (log (L+q) + t)

private theorem rough_gap {m j : ℕ} (r : ScanRun m j) {L δ : ℝ}
    (hd : 0 < δ) (hu : r.len δ ≤ 2*L) :
    0 ≤ r.gap δ ∧ (r.q:ℝ) - 3*L ≤ r.gap δ ∧ 6*binRate*L ≤ 6*L := by
  have hv := binRate_pos
  have hv1 : binRate ≤ 1 := by
    unfold binRate
    exact inv_le_one_of_one_le₀ (one_le_rpow (by norm_num) (by norm_num))
  have h1 := hd.trans_le (r.bounds hd).1
  have hx : 0 ≤ r.ratio δ := by unfold ScanRun.ratio; positivity
  have h2 := (r.ratio_mul δ).trans_le ((mul_le_of_le_one_left h1.le hv1).trans hu)
  unfold ScanRun.gap
  refine ⟨by positivity,?_,by nlinarith⟩
  linarith [show 0 ≤ (r.q:ℝ)*(r.ratio δ)^3 by positivity]

private theorem rough_log_bound {L q : ℝ} (hl : 0 < L) (hq : 0 ≤ q) :
    log (L+q) ≤ log L + q/L := by
  have hh := log_le_sub_one_of_pos (show 0 < (L+q)/L by positivity)
  rw [log_div (by positivity) hl.ne',add_div,div_self hl.ne'] at hh
  linarith

theorem rough_slack :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → ∀ m j : ℕ,
      ∀ r : ScanRun m j, L ≤ r.len δ → r.len δ ≤ 2*L → ∀ t : ℝ, 1 ≤ t →
      let u := roughLevel L r.q t
      2*√((6*binRate*L+r.q)*u)+2010*u - r.gap δ/2 ≤ C*t*√(L*log L) := by
  refine ⟨2000000,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (4000000:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with L hL hlog
  intro δ hd m j r _ hu t ht
  have hv := binRate_pos
  have hl : 0 < L := by linarith
  have hlog0 : 0 < log L := by linarith
  have ht0 : 0 < t := by linarith
  have hq := Nat.cast_nonneg (α := ℝ) r.q
  have hlog1 := log_le_sub_one_of_pos hl
  have hlog2 : log L ≤ √(L*log L) :=
    le_sqrt_of_sq_le (by nlinarith)
  have hlog3 : log L + t ≤ 2*t*log L := by nlinarith
  have ht1 := mul_le_mul_of_nonneg_left hlog2 ht0.le
  obtain ⟨hg,hg',hv'⟩ := rough_gap r hd hu
  let u := roughLevel L r.q t
  have hu0 : 0 ≤ u := by
    have := log_nonneg (show 1 ≤ L+r.q by linarith)
    unfold u roughLevel
    positivity
  have hub : u ≤ 100*(log L + t + r.q/L) := by
    unfold u roughLevel
    linarith [rough_log_bound hl hq]
  change 2*√((6*binRate*L+r.q)*u)+2010*u - r.gap δ/2 ≤ _
  by_cases h : (r.q:ℝ) ≤ 6*L
  · have h1 : (r.q:ℝ)/L ≤ 6 := (div_le_iff₀ hl).mpr h
    have h2 : u ≤ 800*t*log L := by nlinarith
    have h3 : 0 ≤ 6*binRate*L+r.q := by positivity
    have h4 : √((6*binRate*L+r.q)*u) ≤ 100*t*√(L*log L) := by
      apply sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,sq_sqrt (by positivity)]
      have h5 : 6*binRate*L+r.q ≤ 12*L := by linarith
      refine (mul_le_mul h5 h2 hu0 (by positivity)).trans ?_
      have h6 := mul_le_mul_of_nonneg_right (show 9600*t ≤ (100*t)^2 by nlinarith)
        (show 0 ≤ L*log L by positivity)
      linarith
    linarith only [h4,hg,h2,ht1,show 0 ≤ t*√(L*log L) by positivity]
  · have h1 : (r.q:ℝ)/L ≤ r.q/4000000 := by gcongr
    have h2 : u ≤ 200*t*log L + r.q/40000 := by linarith
    have h3 : 6*binRate*L+r.q ≤ 2*r.q := by linarith
    have h4 : 2*√((6*binRate*L+r.q)*u) ≤ r.q/8+16*u := by
      have hs := sq_sqrt (show 0 ≤ (6*binRate*L+r.q)*u by positivity)
      have hh := mul_le_mul_of_nonneg_right h3 hu0
      nlinarith [sq_nonneg ((r.q:ℝ)/8-16*u),
        show 0 ≤ √((6*binRate*L+r.q)*u) by positivity]
    linarith only [h,h4,h2,hg',ht1,hq,show 0 ≤ t*√(L*log L) by positivity]

end OracleCount.PseudoRegular
