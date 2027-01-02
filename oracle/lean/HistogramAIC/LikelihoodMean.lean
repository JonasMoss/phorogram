module
public import HistogramAIC.LikelihoodOptimism
import Mathlib.Tactic

/-! Uniform transfer from a moving-cut gain to mean CIC equivalence.
See oracle/notes/likelihood-count.md, "Pilot error and selection". -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean

def root (n : ℕ) := (n:ℝ)^(1/3:ℝ)
def factor (n : ℕ) := ((2/3:ℝ)*Real.log n)^(1/3:ℝ)
def scale (n : ℕ) := root n / factor n

/-- A common bias benchmark for the expected loss and expected
training gain. The benchmark can depend on both n and k. -/
def MovingGain (c M : ℝ) : Prop :=
  ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
    ∀ᶠ m : ℕ in atTop, let n := m+1
    ∀ j : ℕ, c*scale n ≤ (j+1:ℕ) → ((j+1:ℕ):ℝ) ≤ M*scale n →
      ∃ b : ℝ, b ≤ K*H n*(j+1:ℕ) ∧ b ≤ riskAt n j ∧
        δ*root n - b ≤ ∫ X, train j X ∂iid n

theorem transfer {n j : ℕ} [NeZero n] {C K δ b : ℝ}
    (hd : 0 < δ) (hl : 1 ≤ Real.log n) (hj : j+1 ≤ n) (hC : 0 ≤ C)
    (hm : (iid n).real (missing n j) ≤ C/n)
    (hu : b ≤ K*H n*(j+1:ℕ)) (hb : b ≤ riskAt n j)
    (ht : δ*root n - b ≤ ∫ X, train j X ∂iid n) :
    δ*root n ≤ perfect n j ∧
    |meanEstimate n j - perfect n j| ≤
      (29+K)*(j+1:ℕ) + perfect n j/H n + (111+2*C)*H n^2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hh : 1 ≤ H n := by unfold H; linarith
  have hp : 0 < H n := by linarith
  have he := perfect_eq (n:=n) j
  constructor
  · linarith
  have hδ : 0 ≤ δ*root n := by
    unfold root
    positivity
  have hr : riskAt n j ≤ perfect n j + K*H n*(j+1:ℕ) := by linarith
  have hr' := div_le_div_of_nonneg_right hr hp.le
  rw [add_div,show K*H n*(j+1:ℕ)/H n = K*(j+1:ℕ) by field_simp] at hr'
  have hf := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*n*H n by positivity)
  rw [show 2*n*H n*(C/n) = 2*C*H n by field_simp] at hf
  refine (mean_error hj hl (one_div_pos.mpr hp)).trans ?_
  rw [one_div,inv_mul_eq_div,div_inv_eq_mul]
  have hsq : H n ≤ H n^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hsq hC]

theorem small_logs : Tendsto (fun n => H n^2/root n) atTop (𝓝 0) := by
  have hp : (0:ℝ) < 1/6 := by norm_num
  have ht : Tendsto (fun n : ℕ => 2/(n:ℝ)^(1/6:ℝ) + Real.log n/(n:ℝ)^(1/6:ℝ)) atTop (𝓝 (0+0)) := ((tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop (tendsto_rpow_atTop hp)).add
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h := ht.pow 2
  norm_num at h
  apply h.congr'
  filter_upwards with n
  unfold H root
  rw [← add_div,div_pow,← Real.rpow_natCast ((n:ℝ)^(1/6:ℝ)),
    ← Real.rpow_mul (by positivity)]
  norm_num

theorem scales :
    Tendsto H atTop atTop ∧ Tendsto factor atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨tendsto_atTop_mono (f:=fun n : ℕ => Real.log n) (fun n => by unfold H; linarith) ht,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (ht.const_mul_atTop (by norm_num : (0:ℝ) < 2/3)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop⟩


theorem sublinear {M ρ : ℝ} (hM : 0 < M) (hr : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, M*scale n ≤ ρ*n := by
  filter_upwards [scales.2.1.eventually_ge_atTop 1,
    scales.2.2.eventually_ge_atTop (M/ρ)] with n hf hn
  have hp : 0 ≤ root n := by unfold root; positivity
  have he : (n:ℝ)^(2/3:ℝ)*root n = n := by
    unfold root
    rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]
    norm_num
  unfold scale
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_self hp hf) hM.le) ?_
  rw [div_le_iff₀ hr] at hn
  have h := mul_le_mul_of_nonneg_right hn hp
  rw [mul_right_comm _ ρ,he] at h
  linarith

/-- Uniform relative error on the compact count window. Only the
moving-cut comparison is required, with no scan or sharp risk input. -/
theorem equivalence {c M : ℝ} (hM : 0 < M) (hg : MovingGain c M) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, let n := m+1
    ∀ j : ℕ, c*scale n ≤ (j+1:ℕ) → ((j+1:ℕ):ℝ) ≤ M*scale n →
      0 < perfect n j ∧ |meanEstimate n j / perfect n j - 1| < ε := by
  obtain ⟨δ,K,hd,hK,hg⟩ := hg
  obtain ⟨ρ,C,hr,hC,hmiss⟩ := missing_rate
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hall : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧ M*scale n ≤ ρ*n ∧
      M*scale n ≤ n ∧ 4/ε ≤ H n ∧ 1 ≤ factor n ∧
      (29+K)*M/(ε/4*δ) ≤ factor n ∧ H n^2/root n < ε/4*δ/(111+2*C) := by
    filter_upwards [hlog.eventually_ge_atTop 1,sublinear hM hr,sublinear hM zero_lt_one,
      scales.1.eventually_ge_atTop (4/ε),scales.2.1.eventually_ge_atTop 1,
      scales.2.1.eventually_ge_atTop ((29+K)*M/(ε/4*δ)),
      small_logs.eventually (gt_mem_nhds (show 0 < ε/4*δ/(111+2*C) by positivity))]
      with n h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1,h2,by simpa using h3,h4,h5,h6,h7⟩
  filter_upwards [hg,hmiss,(tendsto_add_atTop_nat 1).eventually hall] with m h hm hn
  intro n j hj hu
  obtain ⟨hl,hr',hj',hh,hf,hk,hs⟩ := hn
  obtain ⟨b,hb,hb',ht⟩ := h j hj hu
  have hm' := hm j (le_trans (by exact_mod_cast Nat.le_succ j : (j:ℝ) ≤ (j+1:ℕ)) (hu.trans hr'))
  obtain ⟨hlo,hup⟩ := transfer hd hl (by exact_mod_cast hu.trans hj') hC hm' hb hb' ht
  have hp : 0 < root n := by unfold root n; positivity
  have hpos : 0 < perfect n j := (mul_pos hd hp).trans_le hlo
  have ha : (29+K)*(j+1:ℕ) ≤ ε/4*(δ*root n) := by
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 29+K)).trans ?_
    unfold scale
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by linarith : 0 < factor n)]
    rw [div_le_iff₀ (by positivity)] at hk
    linarith [mul_le_mul_of_nonneg_right hk hp.le]
  have ha' : perfect n j/H n ≤ ε/4*perfect n j := by
    rw [div_le_iff₀ (by unfold H; positivity)]
    rw [div_le_iff₀ he] at hh
    linarith [mul_le_mul_of_nonneg_right hh hpos.le]
  have ha'' : (111+2*C)*H n^2 < ε/4*(δ*root n) := by
    rw [div_lt_div_iff₀ hp (by positivity)] at hs
    linarith
  refine ⟨hpos,?_⟩
  rw [div_sub_one hpos.ne',abs_div,abs_of_pos hpos,div_lt_iff₀ hpos]
  linarith [mul_le_mul_of_nonneg_left hlo he.le,mul_pos he hpos]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean
