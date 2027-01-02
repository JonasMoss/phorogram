module
public import Penalised.FastScanWeights
import Mathlib.Tactic

/-! Shrinking the two endpoint ranges by a logarithmic exclusion gap
preserves the sum of their leading probabilities. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCompact
open MeasureTheory Real Set Filter Topology
open OracleCount.Penalised.Local ScanCover ScanGrid

def pitch (u : ℝ) := (log u)^2/u^2

variable {u p : ℕ → ℝ} {H M : ℝ}

theorem pitch_pos (hu : Tendsto u atTop atTop) :
    ∀ᶠ n in atTop, 0 < pitch (u n) := by
  filter_upwards [hu.eventually (eventually_gt_atTop 1)] with n hn
  have h := log_pos hn
  have h' := zero_lt_one.trans hn
  unfold pitch
  positivity

theorem pitch_large (hu : Tendsto u atTop atTop) :
    Tendsto (fun n => u n ^ 2 * pitch (u n)) atTop atTop := by
  have h := tendsto_log_atTop.comp hu
  refine (h.atTop_mul_atTop₀ h).congr' ?_
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
  simp only [pitch,Function.comp_apply,← sq,mul_div_cancel₀ _ (by positivity : (u n)^2 ≠ 0)]

theorem pitch_short (hu : Tendsto u atTop atTop) :
    Tendsto (fun n => u n * pitch (u n)) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp hu).pow 2
  rw [zero_pow (by norm_num : 2 ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply,← sqrt_eq_rpow,div_pow,sq_sqrt hn.le,pitch]
  field_simp

theorem pitch_small (hu : Tendsto u atTop atTop) :
    Tendsto (fun n => pitch (u n)) atTop (𝓝 0) := by
  refine ((pitch_short hu).div_atTop hu).congr' ?_
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
  exact mul_div_cancel_left₀ _ hn.ne'

theorem gap_small (hu : Tendsto u atTop atTop) (H : ℝ) :
    Tendsto (fun n => gap H (u n)/pitch (u n)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => log (u n)) atTop atTop := tendsto_log_atTop.comp hu
  have hv := hu.atTop_mul_atTop₀ hl
  have h := ((tendsto_const_nhds (x := 320*H)).div_atTop hl).add
    ((tendsto_const_nhds (x := (1:ℝ)/4)).div_atTop (hv.atTop_mul_atTop₀ hv))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hu.eventually (eventually_gt_atTop 0),hl.eventually (eventually_gt_atTop 0)]
    with n hn hh
  unfold gap gapRate pitch mesh
  field_simp
  ring

theorem width_full (hu : Tendsto u atTop atTop) :
    Width u (fun n => pitch (u n)) (fun n => pitch (u n)) := by
  refine ⟨(pitch_pos hu).mono fun n hn => ⟨hn,le_rfl⟩,pitch_large hu,pitch_short hu,?_⟩
  exact tendsto_const_nhds.congr' ((pitch_pos hu).mono fun n hn => (div_self hn.ne').symm)

theorem width_trim (hu : Tendsto u atTop atTop) (hH : 0 ≤ H) :
    Width u (fun n => pitch (u n)) (fun n => pitch (u n)-gap H (u n)) := by
  have h := (gap_small hu H).const_sub 1
  rw [sub_zero] at h
  have hr : Tendsto (fun n => (pitch (u n)-gap H (u n))/pitch (u n)) atTop (𝓝 1) := by
    refine h.congr' ?_
    filter_upwards [pitch_pos hu] with n hn
    rw [sub_div,div_self hn.ne']
  refine ⟨?_,?_,?_,hr⟩
  · filter_upwards [pitch_pos hu,hu.eventually (eventually_gt_atTop 1),
      hr.eventually (lt_mem_nhds zero_lt_one)] with n hn hu' he
    have hl := log_pos hu'
    have hg : 0 ≤ gap H (u n) := by unfold gap gapRate mesh; positivity
    exact ⟨(div_pos_iff_of_pos_right hn).mp he,sub_le_self _ hg⟩
  · refine ((pitch_large hu).atTop_mul_pos zero_lt_one hr).congr' ?_
    filter_upwards [pitch_pos hu] with n hn
    rw [mul_assoc,mul_div_cancel₀ _ hn.ne']
  have ht := (pitch_short hu).mul hr
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [pitch_pos hu] with n hn
  rw [mul_assoc,mul_div_cancel₀ _ hn.ne']

private theorem floor_mul (hp : ∀ᶠ n in atTop, 0 < p n) (ht : Tendsto p atTop (𝓝 0))
    (hH : 0 ≤ H) : Tendsto (fun n => (⌊H/p n⌋₊:ℝ)*p n) atTop (𝓝 H) := by
  have h := ht.const_sub H
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [hp] with n hn
    linarith [(div_lt_iff₀ hn).mp (Nat.lt_floor_add_one (H/p n))]
  filter_upwards [hp] with n hn
  exact (le_div_iff₀ hn).mp (Nat.floor_le (div_nonneg hH hn.le))

private theorem floor_plus (hp : ∀ᶠ n in atTop, 0 < p n) (ht : Tendsto p atTop (𝓝 0))
    (hH : 0 ≤ H) : Tendsto (fun n => ((⌊H/p n⌋₊+1:ℕ):ℝ)*p n) atTop (𝓝 H) := by
  simpa [add_mul] using (floor_mul hp ht hH).add ht

private theorem floor_minus (hp : ∀ᶠ n in atTop, 0 < p n) (ht : Tendsto p atTop (𝓝 0))
    (hH : 0 ≤ H) (k : ℕ) :
    Tendsto (fun n => ((⌊H/p n⌋₊-k:ℕ):ℝ)*p n) atTop (𝓝 H) := by
  have hv := floor_mul hp ht hH
  have hl := hv.sub (ht.const_mul (k:ℝ))
  rw [mul_zero,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hv ?_ ?_
  · filter_upwards [hp] with n hn
    rw [← sub_mul]
    apply mul_le_mul_of_nonneg_right _ hn.le
    rw [sub_le_iff_le_add]
    exact_mod_cast (show ⌊H/p n⌋₊ ≤ ⌊H/p n⌋₊-k+k by omega)
  filter_upwards [hp] with n hn
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hn.le


theorem upper_layout (hu : Tendsto u atTop atTop) (hm : 1 < M) :
    Layout M (fun n => pitch (u n)) (fun n => ⌊M^2/pitch (u n)⌋₊+1)
      (fun n => ⌊1/pitch (u n)⌋₊-2) (fun n => ⌊M/pitch (u n)⌋₊+1) :=
  ⟨pitch_pos hu,pitch_small hu,floor_plus (pitch_pos hu) (pitch_small hu) (sq_nonneg M),
    floor_minus (pitch_pos hu) (pitch_small hu) zero_le_one 2,
    floor_plus (pitch_pos hu) (pitch_small hu) (zero_lt_one.trans hm).le⟩

theorem lower_layout (hu : Tendsto u atTop atTop) (hm : 1 < M) :
    Layout M (fun n => pitch (u n)) (fun n => ⌊M^2/pitch (u n)⌋₊)
      (fun n => ⌊1/pitch (u n)⌋₊+1) (fun n => ⌊M/pitch (u n)⌋₊-1) :=
  ⟨pitch_pos hu,pitch_small hu,floor_mul (pitch_pos hu) (pitch_small hu) (sq_nonneg M),
    floor_plus (pitch_pos hu) (pitch_small hu) zero_le_one,
    floor_minus (pitch_pos hu) (pitch_small hu) (zero_lt_one.trans hm).le 1⟩

theorem card_limit {N A B : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (l : Layout M (fun n => pitch (u n)) N A B) :
    Tendsto (fun n => ((cells (N n) (A n) (B n)).card:ℝ) / (u n)^4) atTop (𝓝 0) := by
  have hl := pitch_large hu
  have h := (l.starts.mul l.high).div_atTop (hl.atTop_mul_atTop₀ hl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Filter.Eventually.of_forall fun n => by positivity
  filter_upwards [pitch_pos hu,hu.eventually (eventually_gt_atTop 0)] with n hp hn
  have hcard : (cells (N n) (A n) (B n)).card ≤ N n * B n := by
    simp only [cells,Finset.card_product,Finset.card_range,Nat.card_Ico]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity :
    0 ≤ (u n)^4)).trans_eq ?_
  rw [Nat.cast_mul]
  field_simp

end OracleCount.Penalised.Extreme.Fast.ScanCompact
