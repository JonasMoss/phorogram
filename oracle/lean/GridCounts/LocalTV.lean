module
public import GridCounts.LocalStratum
public import GridCounts.LocalAtom
import Mathlib.Tactic

/-! # Exact total variation bound for the points inside a region

For oracle/notes/ratio-one-general.md, §4, Lemma 4. The fixed
sample law on a region of mass p, multiplied by 1-p, is dominated
by the Poisson law there. Testing this on an event and its complement
gives error at most p regardless of the expected number of points.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {P : Measure ℝ} [IsProbabilityMeasure P] {A : Set ℝ} {n : ℕ}

theorem local_domination (hn : 0 < n) (ha : MeasurableSet A)
    {E : Set LocalPoints} (he : MeasurableSet E) :
    (1 - P.real A) * (iidLaw P n).real (draw n ⁻¹' (localRecord A ⁻¹' E)) ≤
      (poissonSample P n).real (localRecord A ⁻¹' E) := by
  rcases (measureReal_le_one (μ := P) (s := A)).eq_or_lt with h | h
  · rw [h,sub_self,zero_mul]
    exact measureReal_nonneg
  let r := (n:ℝ≥0)*(P Aᶜ).toNNReal
  have hr : (r:ℝ) = n * (1-P.real A) := by
    rw [show r = (n:ℝ≥0)*(P Aᶜ).toNNReal from rfl,NNReal.coe_mul,NNReal.coe_natCast,
      ENNReal.coe_toNNReal_eq_toReal,← measureReal_def,measureReal_compl ha,probReal_univ]
  have hle : (r:ℝ) ≤ n := hr.le.trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ measureReal_nonneg))
  have hpos := sub_pos.mpr h
  let c := (poissonMeasure (n:ℝ≥0)).real {n}
  have hc : 0 < c := by
    unfold c
    rw [poissonMeasure_real_singleton,NNReal.coe_natCast]
    positivity
  have hu (j : ℕ) : (poissonMeasure r).real {j} ≤ c / (1-P.real A) := by
    have hj := local_atom_all hn r hle j
    rw [hr,mul_assoc] at hj
    exact (le_div_iff₀' hpos).mpr ((mul_le_mul_iff_right₀ (show (0:ℝ) < n by positivity)).mp hj)
  have hh := local_stratum_le (P := P) (n := n) ha he hu
  rw [div_mul_eq_mul_div,le_div_iff₀ hpos,mul_assoc,mul_comm _ (1-P.real A)] at hh
  exact (mul_le_mul_iff_right₀ hc).mp hh

theorem local_tv (hn : 0 < n) (ha : MeasurableSet A)
    {E : Set LocalPoints} (he : MeasurableSet E) :
    |(iidLaw P n).real (draw n ⁻¹' (localRecord A ⁻¹' E)) -
      (poissonSample P n).real (localRecord A ⁻¹' E)| ≤ P.real A := by
  have hm := he.preimage (measurable_localRecord ha)
  have h := local_domination (P := P) hn ha he
  have h' := local_domination (P := P) hn ha he.compl
  rw [preimage_compl,preimage_compl,measureReal_compl (hm.preimage (measurable_draw n)),
    measureReal_compl hm,probReal_univ,probReal_univ] at h'
  have hp : 0 ≤ P.real A := measureReal_nonneg
  have hlo : 0 ≤ (iidLaw P n).real (draw n ⁻¹' (localRecord A ⁻¹' E)) := measureReal_nonneg
  have hhi : (iidLaw P n).real (draw n ⁻¹' (localRecord A ⁻¹' E)) ≤ 1 := measureReal_le_one
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

end OracleCount.GridCone
