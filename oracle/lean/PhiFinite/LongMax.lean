module

public import PhiFinite.Defs
public import SharpCount.Flat
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The maximum of a normal walk

`walk_max`: a normal walk of N steps exceeds t in absolute value with probability at most
4 exp(-t²/(2N)). At the first passage of t the rest of the walk is not negative with probability at
least 1/2, so the maximum is not much larger than the end (`first_passage`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (sig sig_le sig_sum sig_forall sig_indep neg_prob)
variable {t : ℝ} {N : ℕ}

theorem walk_sig {S : Set ℕ} {i j : ℕ} (h : i ≤ j) (hS : ∀ l, i ≤ l → l < j → l ∈ S) :
    Measurable[sig S] fun g : ℕ → ℝ => psum g j - psum g i := by
  have e : (fun g : ℕ → ℝ => psum g j - psum g i) =
      fun g => ∑ l ∈ Finset.Ico i j, g l := funext fun g => psum_sub g h
  rw [e]
  exact sig_sum fun l hl => by rw [Finset.mem_Ico] at hl; exact hS l hl.1 hl.2

/-- An increment is not negative with probability at least 1/2. -/
theorem half_up (i j : ℕ) :
    1/2 ≤ gaussLaw.real {g | 0 ≤ psum g j - psum g i} := by
  set A : Set (ℕ → ℝ) := {g | 0 ≤ psum g j - psum g i}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const ((psum_measurable j).sub (psum_measurable i))
  have h1 := neg_prob hA
  have h2 : (univ : Set (ℕ → ℝ)) ⊆ A ∪ {g | (fun l => -g l) ∈ A} := by
    intro g _
    have e (k : ℕ) : psum (fun l => -g l) k = -psum g k := by
      simp [psum]
    rcases le_total 0 (psum g j - psum g i) with h | h
    · exact .inl h
    · refine .inr ?_
      change 0 ≤ _
      rw [e, e]; linarith
  have h3 := (measureReal_mono (μ := gaussLaw) h2).trans (measureReal_union_le _ _)
  rw [probReal_univ, h1] at h3
  linarith

/-- The first passage of t at time d. -/
def passage (t : ℝ) (d : ℕ) : Set (ℕ → ℝ) :=
  {g | t < psum g d ∧ ∀ j < d, psum g j ≤ t}

theorem passage_sig (t : ℝ) (d : ℕ) : MeasurableSet[sig (Iio d)] (passage t d) := by
  have h (j : ℕ) (hj : j ≤ d) : Measurable[sig (Iio d)] fun g : ℕ → ℝ => psum g j := by
    have := walk_sig (S := Iio d) (Nat.zero_le j) fun l _ hl => hl.trans_le hj
    simpa [psum_zero] using this
  have e : passage t d = {g | t < psum g d} ∩
      {g | ∀ j, j < d → g ∈ {g | psum g j ≤ t}} := rfl
  rw [e]
  refine MeasurableSet.inter ?_ (sig_forall fun j hj => ?_)
  · exact h d le_rfl measurableSet_Ioi
  · exact h j hj.le measurableSet_Iic

theorem first_passage (t : ℝ) (N : ℕ) : gaussLaw.real {g | ∃ d ≤ N, t < psum g d} ≤
    2 * gaussLaw.real {g | t ≤ psum g N} := by
  classical
  let B (d : ℕ) : Set (ℕ → ℝ) := {g | 0 ≤ psum g N - psum g d}
  have hB (d : ℕ) : MeasurableSet (B d) :=
    measurableSet_le measurable_const ((psum_measurable N).sub (psum_measurable d))
  have hA (d : ℕ) : MeasurableSet (passage t d) := sig_le _ _ (passage_sig t d)
  have h1 : {g : ℕ → ℝ | ∃ d ≤ N, t < psum g d} ⊆
      ⋃ d ∈ Finset.range (N+1), passage t d := by
    rintro g ⟨d, hd, h⟩
    have hex : ∃ d, t < psum g d := ⟨d, h⟩
    have h2 := Nat.find_min' hex h
    simp only [mem_iUnion]
    exact ⟨Nat.find hex, Finset.mem_range.2 (by omega), Nat.find_spec hex, fun j hj =>
      not_lt.1 (Nat.find_min hex hj)⟩
  have h2 (d : ℕ) (hd : d ∈ Finset.range (N+1)) :
      gaussLaw.real (passage t d) ≤ 2 * gaussLaw.real (passage t d ∩ B d) := by
    have hd' : d ≤ N := by rw [Finset.mem_range] at hd; omega
    have h3 : MeasurableSet[sig (Ici d)] (B d) :=
      walk_sig (S := Ici d) hd' (fun l hl _ => hl) measurableSet_Ici
    rw [sig_indep (Iio_disjoint_Ici le_rfl) (passage_sig t d) h3]
    have h4 := half_up d N
    have h5 : 0 ≤ gaussLaw.real (passage t d) := measureReal_nonneg
    have h6 := mul_le_mul_of_nonneg_left h4 h5
    change _ ≤ gaussLaw.real (passage t d) * gaussLaw.real (B d) at h6
    linarith
  have h3 : ∑ d ∈ Finset.range (N+1), gaussLaw.real (passage t d ∩ B d) =
      gaussLaw.real (⋃ d ∈ Finset.range (N+1), passage t d ∩ B d) := by
    refine (measureReal_biUnion_finset (fun a _ b _ hab => ?_) fun d _ =>
      (hA d).inter (hB d)).symm
    refine Set.disjoint_left.2 fun g h h' => ?_
    rcases lt_or_gt_of_ne hab with h4 | h4
    · exact absurd (h'.1.2 a h4) (not_le.2 h.1.1)
    · exact absurd (h.1.2 b h4) (not_le.2 h'.1.1)
  have h4 : (⋃ d ∈ Finset.range (N+1), passage t d ∩ B d) ⊆ {g | t ≤ psum g N} := by
    intro g hg
    simp only [mem_iUnion] at hg
    obtain ⟨d, _, h5, h6⟩ := hg
    have h5 : t < psum g d := h5.1
    have h6 : 0 ≤ psum g N - psum g d := h6
    change t ≤ _
    linarith
  calc _ ≤ ∑ d ∈ Finset.range (N+1), gaussLaw.real (passage t d) :=
        (measureReal_mono h1 (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ d ∈ Finset.range (N+1), 2 * gaussLaw.real (passage t d ∩ B d) := Finset.sum_le_sum h2
    _ = 2 * gaussLaw.real (⋃ d ∈ Finset.range (N+1), passage t d ∩ B d) := by
        rw [← Finset.mul_sum, h3]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono h4) zero_le_two

/-- The tail of the end of the walk. -/
theorem walk_tail (ht : 0 ≤ t) (N : ℕ) :
    gaussLaw.real {g | t ≤ psum g N} ≤ Real.exp (-t^2/(2*N)) := by
  have hl : HasLaw (fun g : ℕ → ℝ => psum g N) (gaussianReal 0 N) gaussLaw := by
    simpa [psum] using gaussLaw_sum (Finset.range N)
  have h : HasSubgaussianMGF (fun g : ℕ → ℝ => psum g N) N gaussLaw := by
    constructor
    · intro s
      have h1 : Integrable (fun x : ℝ => Real.exp (s*x)) (gaussianReal 0 N) :=
        integrable_exp_mul_gaussianReal s
      rw [← hl.map_eq] at h1
      exact h1.comp_aemeasurable hl.aemeasurable
    · intro s
      rw [mgf_gaussianReal hl]; simp
  simpa using h.measure_ge_le ht

/-- **The maximum of a normal walk.** -/
theorem walk_max (ht : 0 ≤ t) (N : ℕ) :
    gaussLaw.real {g | ∃ d ≤ N, t < |psum g d|} ≤ 4 * Real.exp (-t^2/(2*N)) := by
  set A : Set (ℕ → ℝ) := {g | ∃ d ≤ N, t < psum g d}
  have hA : MeasurableSet A := by
    have e : A = ⋃ d, ⋃ _ : d ≤ N, {g | t < psum g d} := by ext g; simp [A]
    rw [e]
    exact MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (psum_measurable d)
  have h1 : {g : ℕ → ℝ | ∃ d ≤ N, t < |psum g d|} ⊆ A ∪ {g | (fun l => -g l) ∈ A} := by
    rintro g ⟨d, hd, h⟩
    rcases lt_abs.1 h with h | h
    · exact .inl ⟨d, hd, h⟩
    · exact .inr ⟨d, hd, by simpa [psum] using h⟩
  have h2 := (measureReal_mono (μ := gaussLaw) h1).trans (measureReal_union_le _ _)
  rw [neg_prob hA] at h2
  have h3 := (first_passage t N).trans (mul_le_mul_of_nonneg_left (walk_tail ht N) zero_le_two)
  change gaussLaw.real A ≤ _ at h3
  linarith

end OracleCount.PhiFinite
