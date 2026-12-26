module
public import Penalised.FastScanPitch
import Mathlib.Tactic

/-! The sharp compact scan on the start-duration rectangle, followed by
the fixed-offset growing-window limit. All probabilities use Wiener law. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCompact
open MeasureTheory Real Set Filter Topology
open OracleCount.Penalised.Local ScanCover ScanGrid ScanBlocks

variable {M : ℝ}

/-- Kabluchko's one-sided compact asymptotic in the precise form needed
here. Starts range from zero to M², durations from one to M. -/
theorem positive_scan (hm : 1 < M) :
    Tendsto (fun u => wiener.real (signed 1 M u)/scale u)
      atTop (𝓝 (M^2*(1-1/M)/4)) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  let H := M^2+M
  have hH : 0 ≤ H := by unfold H; nlinarith
  let p := fun n => pitch (u n)
  let q := fun n => p n - gap H (u n)
  let N := fun n => ⌊M^2/p n⌋₊
  let A := fun n => ⌊1/p n⌋₊+1
  let B := fun n => ⌊M/p n⌋₊-1
  let D := fun n => collision H (u n) 1 1 (gap H (u n))
  have hi := mass_limit hu hm (upper_layout hu hm) (width_full hu)
  have hw : Width u p q := width_trim hu hH
  have lay : Layout M p N A B := lower_layout hu hm
  have hlo := mass_limit hu hm lay hw
  have hd : Tendsto (fun n => wiener.real (D n)/prefactor (u n)) atTop (𝓝 0) :=
    (collision_limit hH (by norm_num) (by norm_num)).comp hu
  have hl := hlo.sub ((card_limit hu lay).mul hd)
  rw [mul_zero,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hi ?_ ?_
  · filter_upwards [hw.admissible,lay.pos,hu.eventually (eventually_gt_atTop 0),
      lay.small.eventually (gt_mem_nhds zero_lt_one)] with n hq hp hn hp'
    have hN : (N n:ℝ)*p n ≤ M^2 :=
      (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
    have hA : 1 ≤ (A n:ℝ)*p n := by
      unfold A
      push_cast
      exact ((div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)).le
    have hB : ((B n:ℝ)+1)*p n ≤ M := by
      have hb : 1 ≤ ⌊M/p n⌋₊ := Nat.le_floor (by simpa using (one_le_div hp).mpr (hp'.trans hm).le)
      unfold B
      rw [Nat.cast_sub hb,Nat.cast_one,sub_add_cancel]
      exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (zero_lt_one.trans hm).le hp.le))
    have hg : gap (M^2+M) (u n) ≤ p n-q n := by unfold q H; linarith
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (pack hq.1 hq.2 hN hA hB hg) (scale_pos hn).le)
    rw [sub_div]
    unfold D H scale
    ring
  filter_upwards [lay.pos,hu.eventually (eventually_gt_atTop 0),
    lay.small.eventually (gt_mem_nhds zero_lt_one)] with n hp hn hp'
  exact div_le_div_of_nonneg_right (cover hp hp'.le (u n) M) (scale_pos hn).le

/-- Two-sided compact scan with the density normalisation included. -/
theorem compact_scan (hm : 1 < M) {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) :
    Tendsto (fun n => wiener.real (tile (hit (√(v n))) M 0) / kernel (v n))
      atTop (𝓝 (cStar * (1-1/M) * M^2)) :=
  kernel_transfer hm (positive_scan hm) hv

/-- No compact-limit premise remains. Constant deterministic offset y. -/
theorem growing_window {L x : ℕ → ℝ} {J y : ℝ}
    (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hj : 0 < J) :
    Tendsto (fun n => wiener.real (scan (hit (√(threshold (L n) (x n) y)))
      0 (horizon J (L n)) 1) / rare (x n)) atTop (𝓝 (cStar * J * rare y)) := by
  refine wiener_growing hL hx hs hj fun M hm => compact_scan hm ?_
  refine tendsto_atTop_mono' _ ?_ (hL.atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards [hL.eventually (eventually_gt_atTop 0),
    (threshold_ratio hL hs y).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with n hn ht
  linarith [(lt_div_iff₀ hn).mp ht]

end OracleCount.Penalised.Extreme.Fast.ScanCompact
