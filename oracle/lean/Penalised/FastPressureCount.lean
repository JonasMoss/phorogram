module
public import Penalised.FastPressureDilation
public import Penalised.FastPressureWindow
import Mathlib.Tactic

/-! A quantitative estimate of the pressure slope jump by two approximate count densities on a common finite grid. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureCount
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope PressureTuple PressureDilation PressureWindow LongResponse
open scoped Classical

variable {R : Pool} {s r : Stats} {a b c d y z p : ℝ}

theorem gap_error (hc : 0 < c) (hu : c ≤ 1) (hy : 0 < y) (hl : c^3 ≤ 16*y) :
    (c^4)^2 / y ≤ 16*c^2 := by
  rw [div_le_iff₀ hy]
  have h : (c^4)^2 ≤ c^3*c^2 := by
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_of_le_one hc.le hu (by norm_num)
  linarith only [h,mul_le_mul_of_nonneg_right hl (sq_nonneg c)]

theorem outer (ha : 0 < a) (hac : a < c) (hcd : c < d) (hd : d ≤ 1)
    (hspan : d-a ≤ 6*c^3) (hs : Trial R s a (c^4)) (hr : Trial R r d (c^4)) :
    a * (PressureTuple.slope s a - PressureTuple.slope r d) ≤
      2*|N r-N s| + 60*R.K*c^3 := by
  have hc := ha.trans hac
  have hd' := hc.trans hcd
  have hu := hcd.le.trans hd
  have he := pow_le_one₀ hc.le hu (n := 4)
  have ht := hs.count ha.le (hac.le.trans hu) (by positivity) he
  have ht' := hr.count hd'.le hd (by positivity) he
  have hx := approx R hr.mem hr.near a
  have hb := abs_le.mp (slope_bound R hr.mem hd'.le hd)
  have hK := R.one
  have hk : 0 < R.K := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hspan hk.le
  have h₂ := mul_le_mul_of_nonneg_left hb.1 (sub_nonneg.mpr (hac.trans hcd).le)
  have h₃ := mul_le_mul_of_nonneg_left
    (show c^4 ≤ c^3 from pow_le_pow_of_le_one hc.le hu (by norm_num)) hk.le
  have h₄ : (c^4)^2 ≤ R.K*c^3 := by
    rw [← pow_mul]
    exact (pow_le_pow_of_le_one hc.le hu (by norm_num : 3 ≤ 4*2)).trans
      (le_mul_of_one_le_left (by positivity) hK)
  linarith only [h₁,h₂,h₃,h₄,hx,(abs_le.mp ht).2,(abs_le.mp ht').1,
    le_abs_self (N r-N s),show 0 ≤ R.K*c^3 by positivity]

theorem jump (hp : 4 ≤ p)
    (hs : Trial R s (pos (p+2)) (pos p^4)) (hr : Trial R r (pos (p-1)) (pos p^4)) :
    0 ≤ √p * (j R (p+1) - j R p) ∧
    √p * (j R (p+1) - j R p) ≤ 4*p*|N r-N s| + 184*R.K*pos p := by
  obtain ⟨ha,hab,hbc,hcd,hd,hac,hspan,h₁,h₂⟩ := PressureWindow.window hp
  have sa : NearSupport (F R) (pos (p+2)) (PressureTuple.slope s (pos (p+2))) ((pos p^4)^2) :=
    fun u _ => approx R hs.mem hs.near u
  have sd : NearSupport (F R) (pos (p-1)) (PressureTuple.slope r (pos (p-1))) ((pos p^4)^2) :=
    fun u _ => approx R hr.mem hr.near u
  obtain ⟨hl,ht⟩ := bridge_sandwich ha hab hbc hcd sa
    (support R (by linarith)) (support R (by linarith)) sd
  refine ⟨mul_nonneg (sqrt_nonneg _) hl,?_⟩
  have hc := ha.trans (hab.trans hbc)
  have hu := hcd.le.trans hd
  have h₃ := gap_error hc hu (sub_pos.mpr hab) h₁
  have h₄ := gap_error hc hu (sub_pos.mpr hcd) h₂
  have h₅ := outer ha (hab.trans hbc) hcd hd hspan hs hr
  have he := mul_le_mul_of_nonneg_left
    (show pos (p+2) ≤ R.K * pos p from (hab.trans hbc).le.trans
      (le_mul_of_one_le_left hc.le R.one)) (sq_nonneg (pos p))
  have hi : pos p * (j R (p+1) - j R p) ≤ 4*|N r-N s| + 184*R.K*(pos p)^3 := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl (PressureTuple.slope s (pos (p+2)) - PressureTuple.slope r (pos (p-1)))) h₃) h₄) ha.le
    linarith only [hh,mul_le_mul_of_nonneg_left ht ha.le,he,h₅,mul_le_mul_of_nonneg_right hac hl]
  have hp' : 0 < p := by linarith
  have hq : p*pos p = √p := by
    unfold pos
    field_simp
    exact (sq_sqrt hp'.le).symm
  have hm := mul_le_mul_of_nonneg_left hi hp'.le
  rw [← mul_assoc,hq] at hm
  linarith only [hm,congrArg (fun x => R.K*pos p*x) (PressureWindow.sq hp')]

end OracleCount.Penalised.Extreme.Fast.PressureCount
