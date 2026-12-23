module

public import SharpCount.WindowTube

/-! # One cell of the sample

An event for the Poisson path of a cell depends on the observations in that cell only. So it is
almost as likely for the sample of fixed size. The second part writes the up-crossings and the
tube mass of a cell in window coordinates. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T a h p x : ℝ}

/-- The property holds for all Poisson paths with jumps below ε₀, except on an event of
probability at most ν. -/
def Likely (Good : ℝ → Finset ℝ → Prop) (ε₀ ν : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
    {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ ν ∧ ∀ ω ∈ G, Good ε (τ ω)

/-- A property of the Poisson path that fails with probability at most ν fails in a cell of the
sample with probability at most Cν. The constant is universal. -/
theorem cell_failure : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Good : ℝ → Finset ℝ → Prop) (ε₀ ν : ℝ),
    Likely Good ε₀ ν →
    ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (p h : ℝ), 0 < n → 0 ≤ p → 0 < h → p+h ≤ 1 → h ≤ 1/2 →
      1 ≤ (n:ℝ)*h → 1/√((n:ℝ)*h) < ε₀ →
    ∃ F : Set (Fin n → ℝ), MeasurableSet F ∧ (iidLaw (densLaw f) n).real F ≤ C*ν ∧
      ∀ X ∉ F, Good (1/√((n:ℝ)*h)) (windowJumps p h (times f X)) := by
  obtain ⟨C, hC, htr⟩ := iid_transfer uniformTime
  refine ⟨C, hC, fun Good ε₀ ν H f g hD n p h hn hp hh hph hh2 hnh hε => ?_⟩
  have hnh0 : 0 < (n:ℝ)*h := by linarith
  have hs : 1 ≤ √((n:ℝ)*h) := Real.one_le_sqrt.mpr hnh
  have hmesh := window_mesh_laws (n:ℝ≥0) hp hh hph (ε := 1/√((n:ℝ)*h)) (by positivity)
    ((div_le_one (by linarith)).mpr hs)
    (by rw [div_pow, Real.sq_sqrt hnh0.le, one_pow, one_div_one_div]; simp)
  let P := poissonSample uniformTime (n:ℝ≥0)
  have hle := (windowRecord_measurable hmesh).comap_le
  have hprob : IsProbabilityMeasure (P.trim hle) := by
    constructor
    rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ (windowField p h)), measure_univ]
  obtain ⟨G, hG, hGν, hgood⟩ := @H Batch (windowField p h) (P.trim hle) hprob _ _
    (hmesh.trim hle (fun _ _ ht => windowJumps_mem hh ht) (windowField_cells p h)) hε
  have hG' : MeasurableSet G := hle _ hG
  let φ : Batch → ℝ := Gᶜ.indicator fun _ => 1
  have hφm : Measurable[windowField p h] φ :=
    Measurable.indicator measurable_const hG.compl
  have hφ : Measurable φ := hφm.mono hle le_rfl
  have hφi : Integrable φ P := (integrable_const (1:ℝ)).indicator hG'.compl
  let S := Ioc p (p+h)
  have hS : MeasurableSet S := measurableSet_Ioc
  have hind : IndepFun (fun w => (φ w, countIn S w)) (countIn Sᶜ) P :=
    indep_of_indep_of_le_left (windowRecord_indep n p hh)
      (hφm.prodMk (windowField_count p h)).comap_le
  obtain ⟨-, h2⟩ := (htr n hn).2 φ (countIn S) (countIn Sᶜ) _ hφ hφi
    (fun w => indicator_nonneg (fun _ _ => zero_le_one) _) (measurable_countIn hS)
    (measurable_countIn hS.compl) (ae_of_all _ (size_partition S))
    (countIn_law uniformTime n hS.compl) (outside_rate n hp hh hph hh2) hind
  have hφP : (∫ w, φ w ∂P) ≤ ν := by
    rw [integral_indicator_const _ hG'.compl, smul_eq_mul, mul_one]
    rwa [measureReal_def, trim_measurableSet_eq hle hG.compl] at hGν
  refine ⟨times f ⁻¹' Gᶜ, hD.measurable_times n hG'.compl, ?_, fun X hX => ?_⟩
  · have hm : Measurable (fun (X : Fin n → ℝ) i => prim f (X i)) := Measurable.of_eval fun i =>
      (prim_cont hD.cont).measurable.comp (measurable_pi_apply i)
    have h3 : (iidLaw (densLaw f) n).real (times f ⁻¹' Gᶜ) =
        ∫ x, φ (draw n x) ∂iidLaw uniformTime n := by
      have : (fun x => φ (draw n x)) = (draw n ⁻¹' Gᶜ).indicator fun _ => (1:ℝ) := rfl
      rw [this, integral_indicator_const _ (measurable_draw n hG'.compl), smul_eq_mul, mul_one,
        ← hD.pi_map n, measureReal_def, measureReal_def,
        Measure.map_apply hm (measurable_draw n hG'.compl)]
      rfl
    rw [h3]
    exact h2.trans (mul_le_mul_of_nonneg_left hφP (by linarith))
  · exact hgood _ (not_not.mp hX)

/-! ### Window coordinates -/

/-- The position of an observation of the cell in window coordinates. -/
theorem cell_ncard (hr : Reg f X) (hpos : ∀ i, 0 < f (X i)) (hh : 0 < h) (hnh : 1 ≤ (n:ℝ)*h)
    {u : ℝ → ℝ} (hgap : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x → prim f x ∈ Ioc p (p+h) →
      preState (1/√((n:ℝ)*h)) (windowJumps p h (times f X)) ((prim f x-p)/h) -
        u ((prim f x-p)/h) = gap X B x/√((n:ℝ)*h)) (S : ℝ → ℝ → Prop) :
    Set.ncard {i : Fin n | prim f (X i) ∈ Ioc p (p+h) ∧
        S ((prim f (X i)-p)/h) (gap X B (X i))} =
      Set.ncard {t | t ∈ windowJumps p h (times f X) ∧ S t (√((n:ℝ)*h) *
        (preState (1/√((n:ℝ)*h)) (windowJumps p h (times f X)) t - u t))} := by
  classical
  have hs : 0 < √((n:ℝ)*h) := Real.sqrt_pos.mpr (by linarith)
  have hg (i) (hi : prim f (X i) ∈ Ioc p (p+h)) : √((n:ℝ)*h) *
      (preState (1/√((n:ℝ)*h)) (windowJumps p h (times f X)) ((prim f (X i)-p)/h) -
        u ((prim f (X i)-p)/h)) = gap X B (X i) := by
    rw [hgap _ (Ioo_subset_Icc_self (hr.mem i)) (hpos i) hi]; field_simp
  refine Set.ncard_congr (fun i _ => (prim f (X i)-p)/h) ?_ ?_ ?_
  · rintro i ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [windowJumps, ite_eq_left hr.inj]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    · rwa [hg i h1]
  · intro i j _ _ hij
    exact hr.inj (sub_left_injective ((div_left_inj₀ hh.ne').mp hij))
  · rintro t ⟨h1, h2⟩
    rw [windowJumps, ite_eq_left hr.inj] at h1
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    have hi := (Finset.mem_filter.mp hi).2
    refine ⟨i, ⟨hi, ?_⟩, rfl⟩
    rwa [← hg i hi]

theorem tri_scale {c : ℝ} (hc : 0 < c) (a x : ℝ) : tri a (c*x) = tri (a/c) x / c := by
  unfold tri
  rw [abs_mul, abs_of_pos hc, div_div_eq_mul_div, div_div_eq_mul_div, div_right_comm,
    mul_div_cancel_right₀ _ hc.ne', mul_comm c]

end OracleCount.SharpCount
