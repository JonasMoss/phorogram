module

public import Count.GridSup
public import Count.Splitting
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Fixed sample exponential tails for all translates of a short grid window.
The last windows may extend beyond 1. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

private theorem interval_mass {l r : ℝ} (hlr : l ≤ r) :
    linearLaw.real (Ico l r) ≤ 2*(r-l) := by
  have h : linearLaw (Ico l r) ≤ ENNReal.ofReal 2 * volume (Ico l r) := by
    rw [linearLaw,withDensity_apply _ measurableSet_Ico,Measure.restrict_restrict measurableSet_Ico]
    refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal 2) ?_) ?_
    · filter_upwards [ae_restrict_mem (measurableSet_Ico.inter measurableSet_Ioc)] with x hx
      exact ENNReal.ofReal_le_ofReal ((density_bounds ⟨hx.2.1.le,hx.2.2⟩).2.trans (by norm_num))
    · rw [lintegral_const,Measure.restrict_apply_univ]
      exact mul_le_mul_right (measure_mono inter_subset_left) _
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),← measureReal_def,← measureReal_def,
    volume_real_Ico,max_eq_left (sub_nonneg.mpr hlr)] at h'
  exact h'

def hits {n : ℕ} (X : Fin n → ℝ) (l r : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => X i ∈ Ico l r

private theorem hit_tail (n : ℕ) {l r : ℝ} (hlr : l ≤ r) (u : ℝ) :
    (iidLaw linearLaw n).real {X | u ≤ ((hits X l r).card:ℝ)} ≤ exp (4*n*(r-l)-u) := by
  let f := fun x : ℝ => 1 + (Ico l r).indicator (fun _ => exp 1 - 1) x
  have hi : Integrable f linearLaw := (integrable_const _).add
    ((integrable_const _).indicator measurableSet_Ico)
  have hf (x) : f x = exp (if x ∈ Ico l r then 1 else 0) := by
    by_cases h : x ∈ Ico l r <;> simp [f,h]
  have hfi : (∫ x, f x ∂linearLaw) ≤ exp (4*(r-l)) := by
    unfold f
    rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Ico),
      integral_const,probReal_univ,one_smul,integral_indicator_const _ measurableSet_Ico,smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (show exp 1 - 1 ≤ 2 by linarith [exp_one_lt_d9])
      (measureReal_nonneg (μ := linearLaw) (s := Ico l r))
    linarith [interval_mass hlr,add_one_le_exp (4*(r-l))]
  let F (X : Fin n → ℝ) := ∏ i, f (X i)
  have hiF : Integrable F (iidLaw linearLaw n) :=
    Integrable.fintype_prod (f := fun _ : Fin n => f) (fun _ => hi)
  have he (X) : F X = exp ((hits X l r).card:ℝ) := by
    simp only [F,hf,← Real.exp_sum,Finset.sum_boole,hits]
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun X => show 0 ≤ F X by rw [he]; positivity)) hiF (exp u)
  simp only [he,exp_le_exp] at hm
  rw [exp_sub,le_div_iff₀ (exp_pos _),mul_comm]
  refine hm.trans ?_
  have eq : (∫ X, F X ∂iidLaw linearLaw n) = (∫ x, f x ∂linearLaw)^n := by
    simpa [F,iidLaw] using integral_fintype_prod_eq_pow (ι := Fin n) (μ := linearLaw) f
  simp only [he] at eq
  rw [eq,show 4*(n:ℝ)*(r-l) = n*(4*(r-l)) by ring,exp_natCast_mul]
  exact pow_le_pow_left₀ (integral_nonneg fun x => by rw [hf]; positivity) hfi n

def WindowBound {n : ℕ} (X : Fin n → ℝ) (G b : ℕ) (u : ℝ) : Prop :=
  ∀ e < G, ((hits X ((e:ℝ)/G) (((e:ℝ)+b)/G)).card:ℝ) ≤ u

theorem window_bound (n G b : ℕ) (u : ℝ) :
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw linearLaw n).real Eᶜ ≤ G*exp (4*n*(b/(G:ℝ))-u) ∧
      ∀ X ∈ E, WindowBound X G b u := by
  let F (e : ℕ) := {X : Fin n → ℝ | u ≤ ((hits X ((e:ℝ)/G) (((e:ℝ)+b)/G)).card:ℝ)}
  refine ⟨(⋃ e ∈ Finset.range G, F e)ᶜ,?_,?_,?_⟩
  · refine (MeasurableSet.biUnion (Finset.range G).countable_toSet (fun e _ => ?_)).compl
    apply measurableSet_le measurable_const
    simp only [hits,← Finset.sum_boole]
    exact Finset.measurable_sum _ fun i _ => Measurable.ite
      ((measurable_pi_apply i) measurableSet_Ico) measurable_const measurable_const
  · rw [compl_compl]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ _e ∈ Finset.range G, exp (4*n*(b/(G:ℝ))-u) := by
            refine Finset.sum_le_sum fun e _ => ?_
            unfold F
            simpa only [add_div,add_sub_cancel_left] using hit_tail n
              (show (e:ℝ)/G ≤ ((e:ℝ)+b)/G by gcongr; simp) u
         _ = _ := by simp
  · intro X hX e he
    exact le_of_not_ge fun h => hX (mem_iUnion₂.mpr ⟨e,Finset.mem_range.mpr he,h⟩)

end OracleCount.GridMiddle
