module
public import OneCut.Rate
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic

/-! # Cutting always at 40 percent

The pattern (2/5, 3/5) is dense, so the theorems of `Rate` apply to it. -/
open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Patterns

/-- Cut at 40 percent. -/
def forty : Pattern where
  k := 2
  p := ![2/5,3/5]
  two := le_rfl
  pos j := by fin_cases j <;> norm_num
  sum := by norm_num [Fin.sum_univ_two]

theorem forty_irrational : Irrational (log (5/2)/log (5/3)) := by
  rintro ⟨q,hq⟩
  have h2 : 0 < log (5/2:ℝ) := log_pos (by norm_num)
  have h3 : 0 < log (5/3:ℝ) := log_pos (by norm_num)
  have hq0 : 0 < q := by exact_mod_cast hq ▸ div_pos h2 h3
  obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr hq0).le
  have hm0 : m ≠ 0 := by rintro rfl; have := Rat.num_pos.mpr hq0; omega
  have hd : (q:ℝ) = m/q.den := by
    have : (q.num:ℝ) = m := by exact_mod_cast hm
    rw [← this]; exact_mod_cast (Rat.num_div_den q).symm
  have hn : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [hd,div_eq_div_iff hn h3.ne'] at hq
  have e : (5/2:ℝ)^q.den = (5/3)^m := by
    refine log_injOn_pos (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) ?_
    rw [log_pow,log_pow]; linarith
  rw [div_pow,div_pow,div_eq_div_iff (by positivity) (by positivity)] at e
  have e' : 5^q.den*3^m = 5^m*2^q.den := by exact_mod_cast e
  have ev : Even (5^q.den*3^m) := by
    rw [e']; exact ((Nat.even_pow.mpr ⟨even_two,q.den_nz⟩)).mul_left _
  have od : Odd (5^q.den*3^m) := (Odd.pow (by decide)).mul (Odd.pow (by decide))
  exact (Nat.not_even_iff_odd.mpr od) ev

theorem forty_dense : DenseCut forty := by
  have h := dense_addSubgroupClosure_pair_iff.mpr forty_irrational
  refine h.mono (AddSubgroup.closure_mono ?_)
  rintro a (rfl|rfl)
  · exact ⟨(),(0 : Fin 2),by
      change log (5/2) = -log (2/5); rw [← log_inv]; norm_num⟩
  · exact ⟨(),(1 : Fin 2),by
      change log (5/3) = -log (3/5); rw [← log_inv]; norm_num⟩

end OracleCount.OneCut
