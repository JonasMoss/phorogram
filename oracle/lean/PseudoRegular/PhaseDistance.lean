module

public import PseudoRegular.PhaseLocal
public import PseudoRegular.PhaseEnds
public import PseudoRegular.PhaseCount
import Mathlib.Tactic

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {m j : ℕ}

private theorem freq_mesh (r : ScanRun m j) {δ : ℝ} (hd : 0 < δ) :
    r.freq δ * δ = (r.w:ℝ)⁻¹ := by
  have hw := r.hw
  unfold ScanRun.freq
  field_simp

/-- The mesh-independent bound for runs in a shared phase box.
Only a fraction proportional to the box width can wrap a bin boundary. -/
theorem phase_distance (r s : ScanRun m j) {δ L B h : ℝ} (hd : 0 < δ) (hl : 1 ≤ L)
    (hb : 1 ≤ B) (hv : binRate ≤ B) (hh : 0 < h) (hr : r.len δ ≤ 2*L) (hs : s.len δ ≤ 2*L)
    (hfr : r.freq δ ≤ B) (hfs : s.freq δ ≤ B) (h1 : |r.leftLen δ-s.leftLen δ| ≤ h*L)
    (h2 : |r.len δ-s.len δ| ≤ h*L) (h3 : |r.phase-s.phase| ≤ h)
    (h4 : |r.freq δ-s.freq δ| ≤ h/L) : r.distance s δ ≤ 110*h*B*L := by
  have hB := zero_lt_one.trans_le hb
  have hL := zero_lt_one.trans_le hl
  have hx : scanWidth δ ≤ B*δ :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hv hd.le)
  have hri := mul_le_mul_of_nonneg_right hfr hd.le
  have hsi := mul_le_mul_of_nonneg_right hfs hd.le
  rw [freq_mesh r hd] at hri
  rw [freq_mesh s hd] at hsi
  have hf : |(r.w:ℝ)⁻¹ - (s.w:ℝ)⁻¹| ≤ h*(B*δ) := by
    rw [← freq_mesh r hd,← freq_mesh s hd,← sub_mul,abs_mul,abs_of_pos hd,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hd.le
    exact h4.trans ((div_le_self hh.le hl).trans (le_mul_of_one_le_right hh.le hb))
  rw [ScanRun.distance_eq]
  refine (sum_le_sum (s := range m) fun k _ =>
    phase_local r s hd (mul_pos hB hd) hh hx hri hsi hf k
      (fun er es => phase_align r s hd hL hh k ((r.inside hd er).trans hr) er.1 es.1 h3 h4)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,r.sum_onRow]
  have hrc : (∑ k ∈ range m, r.badRow h k) ≤ 3*h*(↑(r.q*r.w):ℝ) :=
    phase_count r (by positivity)
  have hsc : (∑ k ∈ range m, s.badRow h k) ≤ 3*h*(↑(s.q*s.w):ℝ) :=
    phase_count s (by positivity)
  have he : (∑ k ∈ range m, |r.onRow k-s.onRow k|) * δ ≤ 3*h*L :=
    (r.ends s hd).trans (by linarith)
  unfold ScanRun.len at hr hs
  linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ h*B by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ h*B by positivity),
    mul_le_mul_of_nonneg_left he hB.le,mul_le_mul_of_nonneg_left hrc (mul_pos hB hd).le,
    mul_le_mul_of_nonneg_left hsc (mul_pos hB hd).le]

end OracleCount.PseudoRegular
