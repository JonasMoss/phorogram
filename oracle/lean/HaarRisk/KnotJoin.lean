module

public import HaarRisk.KnotThreshold
import Mathlib.Tactic

/-! # A random common refinement

See oracle/notes/knot-stein.md, "A random common refinement". One
uniform draw on (0,1] determines the entire refinement. In particular,
every realization is a union of a nonempty subfamily of the menu. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Menu
open MeasureTheory Set

variable {ι : Type} [DecidableEq ι] (M : Menu ι)

/-- The union of every option whose relative score weight reaches u. -/
def refine (z : ι → ℝ) (u : ℝ) : Finset ι :=
  (M.sets.filter fun S => u ≤ Real.exp ((M.score z S - M.high z)/2)).biUnion id

omit [DecidableEq ι] in
theorem filter_nonempty (z : ι → ℝ) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    (M.sets.filter fun S => u ≤ Real.exp ((M.score z S - M.high z)/2)).Nonempty := by
  obtain ⟨S, hS, he⟩ := M.top z
  refine ⟨S, Finset.mem_filter.mpr ⟨hS, ?_⟩⟩
  simpa [he] using hu.2

theorem mem_refine (z : ι → ℝ) (u : ℝ) (i : ι) :
    i ∈ M.refine z u ↔ u ≤ Real.exp (-(M.deficit z i)) := by
  simp only [refine, Finset.mem_biUnion, Finset.mem_filter, id_eq, deficit]
  constructor
  · rintro ⟨S, ⟨hS, hu⟩, hi⟩
    exact hu.trans (Real.exp_le_exp.mpr (by linarith [M.score_le_in hS hi z]))
  · intro hu
    obtain ⟨S, hS, hi, he⟩ := M.topIn z i
    exact ⟨S, ⟨hS, hu.trans (Real.exp_le_exp.mpr (by linarith))⟩, hi⟩

private def term (z : ι → ℝ) (i : ι) : ℝ → ℝ :=
  (Iic (Real.exp (-(M.deficit z i)))).indicator (fun _ => 1 - M.μ i ^ 2)

private theorem term_integrable (z : ι → ℝ) (i : ι) :
    IntegrableOn (M.term z i) (Ioc (0:ℝ) 1) := by
  exact (integrableOn_const (by simp)).indicator measurableSet_Iic

private theorem term_integral (z : ι → ℝ) (i : ι) :
    ∫ u in Ioc (0:ℝ) 1, M.term z i u =
      (1 - M.μ i ^ 2) * Real.exp (-(M.deficit z i)) := by
  have h : Real.exp (-(M.deficit z i)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (M.deficit_nonneg z i))
  rw [term, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr h,
    setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left (Real.exp_pos _).le,
    smul_eq_mul, mul_comm]

variable [Fintype ι]

/-- Conditional mean risk of independently refitting the refinement. -/
def avg (base : ℝ) (z : ι → ℝ) : ℝ :=
  base + ∑ i, (1 - M.μ i ^ 2) * Real.exp (-(M.deficit z i))

private theorem fixed_eq (base : ℝ) (z : ι → ℝ) (u : ℝ) :
    M.fixed base (M.refine z u) = base + ∑ i, M.term z i u := by
  unfold fixed
  conv_lhs =>
    rw [← Finset.univ_inter (M.refine z u), ← Finset.sum_ite_mem]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ M.refine z u
  · rw [ite_eq_left hi, term, indicator_of_mem ((M.mem_refine z u i).mp hi)]
  · rw [ite_eq_right hi, term, indicator_of_notMem (mt (M.mem_refine z u i).mpr hi)]

theorem avg_eq (base : ℝ) (z : ι → ℝ) :
    M.avg base z = ∫ u in Ioc (0:ℝ) 1, M.fixed base (M.refine z u) := by
  simp_rw [fixed_eq]
  rw [integral_add (integrableOn_const (by simp))
    (integrable_finsetSum _ (fun i _ => M.term_integrable z i)),
    integral_finsetSum _ (fun i _ => M.term_integrable z i), setIntegral_const]
  simp [avg, term_integral, Real.volume_real_Ioc]

theorem avg_lower {base target : ℝ}
    (h : ∀ A : Finset (Finset ι), A.Nonempty → A ⊆ M.sets → target ≤ M.fixed base (A.biUnion id))
    (z : ι → ℝ) : target ≤ M.avg base z := by
  have hg : IntegrableOn (fun u => M.fixed base (M.refine z u)) (Ioc (0:ℝ) 1) := by
    simp_rw [fixed_eq]
    exact (integrableOn_const (by simp)).add
      (integrable_finsetSum _ (fun i _ => M.term_integrable z i))
  rw [avg_eq]
  have hc : target = ∫ _ in Ioc (0:ℝ) 1, target := by
    simp [Real.volume_real_Ioc]
  rw [hc]
  exact setIntegral_mono_on (integrableOn_const (by simp)) hg measurableSet_Ioc
    (fun u hu => h _ (M.filter_nonempty z hu) (Finset.filter_subset _ _))

end OracleCount.Knot.Menu
