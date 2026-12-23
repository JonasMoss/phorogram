module

public import GridH1.Charges
public import GridH1.GridForce

/-! # Bins of slope close to a are safe

If the drift inside such a bin of a minimizer had the sign of a and were smaller than h, then the
split at that grid point would lower the loss. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {B : Bins} {a : ℝ}

theorem safe_of_slope {d : Walker} (hD : Dens f g) {X : Fin d.n → ℝ} (hB : GridFit f X d.G B)
    (hn : 0 < d.n) (hG : 0 < d.G) (hQ : 0 < d.Q) (ha : a ≠ 0)
    (hσ : d.σ = if 0 < a then 1 else -1) (hh : d.h ≤ |a|/4*(d.n/d.G^2*(d.Q:ℝ)^2)) {l r : ℕ}
    (he : ((l:ℝ)/d.G, (r:ℝ)/d.G) ∈ B) (hs : NearSlope g a ((l:ℝ)/d.G) ((r:ℝ)/d.G)) :
    SafeBin d X l r := by
  intro e hl hr ⟨h1, h2⟩
  have hn' : (0:ℝ) < d.n := by exact_mod_cast hn
  have hG' : (0:ℝ) < d.G := by exact_mod_cast hG
  have hQ' : (0:ℝ) < d.Q := by exact_mod_cast hQ
  have hsign : (SignType.sign a : ℝ) = d.σ := by
    rw [hσ]
    rcases lt_or_gt_of_ne ha with h | h
    · rw [sign_neg h, ite_eq_right h.not_gt]; simp
    · rw [sign_pos h, ite_eq_left h]; simp
  have hσ2 : d.σ*d.σ = 1 := by rw [hσ]; split <;> norm_num
  have b1 : (d.Q:ℝ)/d.G ≤ (e:ℝ)/d.G - (l:ℝ)/d.G := by
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hG'.le
    have : (l:ℝ)+d.Q ≤ e := by exact_mod_cast hl
    linarith
  have b2 : (d.Q:ℝ)/d.G ≤ (r:ℝ)/d.G - (e:ℝ)/d.G := by
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hG'.le
    have : (e:ℝ)+d.Q ≤ r := by exact_mod_cast hr
    linarith
  have b0 : 0 < (d.Q:ℝ)/d.G := by positivity
  set z := fittedCDF X ((l:ℝ)/d.G) ((r:ℝ)/d.G) ((e:ℝ)/d.G) - leftCDF X ((e:ℝ)/d.G)
  have hv : 0 < d.σ*z := by
    have : 0 < d.n*(d.σ*z) := by linarith
    exact pos_of_mul_pos_right this hn'.le
  have hprod : ((d.Q:ℝ)/d.G)^2 ≤ ((e:ℝ)/d.G-(l:ℝ)/d.G)*((r:ℝ)/d.G-(e:ℝ)/d.G) := by
    rw [sq]; exact mul_le_mul b1 b2 b0.le (b0.le.trans b1)
  have hsmall : d.σ*z ≤ |a| * (((e:ℝ)/d.G-(l:ℝ)/d.G)*((r:ℝ)/d.G-(e:ℝ)/d.G))/4 := by
    refine le_of_mul_le_mul_left ?_ hn'
    calc d.n*(d.σ*z) = d.σ*(d.n*z) := by ring
      _ ≤ |a|/4*(d.n/d.G^2*(d.Q:ℝ)^2) := h2.le.trans hh
      _ = d.n*(|a| * ((d.Q:ℝ)/d.G)^2/4) := by ring
      _ ≤ _ := by gcongr
  have h3 := hD.gain_small hs (sub_pos.mp (b0.trans_le b1)) (sub_pos.mp (b0.trans_le b2)) hv.le
    hsmall (by change z = _; rw [hsign, ← mul_assoc, hσ2, one_mul])
  have hrG : e ≤ d.G := by
    have h4 : (r:ℝ)/d.G ≤ 1 := (hB.1.proper _ he).2.2
    have h5 : r ≤ d.G := by exact_mod_cast (div_le_one hG').mp h4
    omega
  have h4 := fit_split hB hD.cont he ⟨e, hrG, rfl⟩ (sub_pos.mp (b0.trans_le b1))
    (sub_pos.mp (b0.trans_le b2))
  have h5 : 0 < ((r:ℝ)/d.G-(l:ℝ)/d.G)*(d.σ*z)*|a|/4 := by
    have := abs_pos.mpr ha
    have : 0 < (r:ℝ)/d.G-(l:ℝ)/d.G := by linarith
    positivity
  linarith

end OracleCount.GridH1
