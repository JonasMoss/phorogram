module
public import GridCounts.ConeDensityTrial
public import GridCounts.ConeGuard
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! # A Poisson guard on any finite set of outward observation times

For oracle/notes/ratio-one-general.md, §3, Lemma 1, rate. Sort the
times, starting at zero, and apply the exponential crossing estimate.
Physical sites may run in either direction. Only the variance per
unit of elapsed time and the maximum jump size enter the bound.
-/

open Function Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem visit_times {S : Set ℝ} (hs : S.Finite) (h0 : 0 ∈ S)
    (hp : ∀ s ∈ S, 0 ≤ s) :
    ∃ v : ℕ → ℝ, v 0 = 0 ∧ Monotone v ∧ range v = S := by
  classical
  let F := hs.toFinset
  have hc : 0 < F.card := Finset.card_pos.mpr ⟨0,hs.mem_toFinset.mpr h0⟩
  let e := F.orderEmbOfFin rfl
  let k (i : ℕ) : Fin F.card := ⟨min i (F.card-1),by omega⟩
  let v i := e (k i)
  have hm : Monotone v := fun _ _ h => e.monotone (show k _ ≤ k _ from min_le_min h le_rfl)
  have hv : range v = S := by
    have he : range e = S := by rw [F.range_orderEmbOfFin]; simp [F]
    rw [← he]
    refine Subset.antisymm (range_comp_subset_range k e) ?_
    rintro _ ⟨i,rfl⟩
    have hi : k i.val = i := Fin.ext (by simp only [k]; omega)
    exact ⟨i.val,congrArg e hi⟩
  refine ⟨v,le_antisymm ?_ (hp _ (show v 0 ∈ S by rw [← hv]; exact mem_range_self _)),hm,hv⟩
  obtain ⟨i,hi⟩ : (0:ℝ) ∈ range v := hv.symm ▸ h0
  exact (hm (Nat.zero_le i)).trans_eq hi

variable {P : Measure ℝ} [IsProbabilityMeasure P] {N : ℕ}
  {c t C : ℝ} {S : Set ℝ} {x : ℝ → ℝ}

private theorem poisson_step_guard {X : ℕ → Batch → ℝ} {s : ℕ → ℝ}
    {I : ℕ → Set ℝ} (hm : ∀ i, MeasurableSet (I i))
    (hi : Pairwise (Disjoint on I))
    (he : ∀ i b, step X i b = c * ((countIn (I i) b:ℝ) - N * P.real (I i)))
    (hv : ∀ i, (N:ℝ) * P.real (I i) * c^2 ≤ C*(s (i+1)-s i))
    (hs : Monotone s) (h0 : s 0 = 0)
    (ht : 0 < t) (hc : C*t ≤ 1/2) (hj : t*|c| ≤ 1) (R : ℝ) :
    (poissonSample P N).real {b | ∃ j, R ≤ s j ∧ 31+s j ≤ |X j b-X 0 b|} ≤
      2*exp (-t*(31+R/2)) := by
  let f (i : ℕ) (k : ℕ) := c * ((k:ℝ) - N * P.real (I i))
  have hstep : step X = fun i => f i ∘ countIn (I i) := funext fun i => funext (he i)
  refine GuardMGF.infinite ?_ ?_ hs h0 ht hc ?_ 31 R
  · rw [hstep]
    exact fun i => Measurable.of_discrete.comp (measurable_countIn (hm i))
  · rw [hstep]
    suffices iIndepFun (fun i => countIn (I i)) (poissonSample P N) from
      this.comp f (fun _ => Measurable.of_discrete)
    apply iIndepFun_iff_finset.mpr
    intro F
    exact countIn_independent P N (S := fun j : F => I j) (fun j => hm j)
      (fun _ _ h => hi (Subtype.val_injective.ne h))
  · intro i u hu
    let r := (N:ℝ≥0)*(P (I i)).toNNReal
    have hr : (r:ℝ) = N*P.real (I i) := by simp [r,measureReal_def,ENNReal.coe_toNNReal_eq_toReal]
    rw [show step X i = fun b => c * ((countIn (I i) b:ℝ) - r) by rw [hr]; exact funext (he i)]
    exact GuardMGF.poisson ⟨(measurable_countIn (hm i)).aemeasurable,countIn_law P N (hm i)⟩
      (by rw [hr]; exact hv i) (by rw [abs_mul,hu]; exact hj)


/-- A single outward walk. Repeat visits have zero variance. -/
theorem poisson_outward (hs : S.Finite) (h0 : 0 ∈ S) (hp : ∀ s ∈ S, 0 ≤ s)
    (hx : Monotone x ∨ Antitone x) (hn : ∀ s ∈ S, 0 ≤ x s)
    (hv : ∀ a ∈ S, ∀ b ∈ S, a ≤ b →
      (N:ℝ)*P.real (Ioc (min (x a) (x b)) (max (x a) (x b))) * c^2 ≤ C*(b-a))
    (ht : 0 < t) (hc : C*t ≤ 1/2) (hj : t*|c| ≤ 1) (R : ℝ) :
    (poissonSample P N).real {b | ∃ s ∈ S, R ≤ s ∧
      31+s ≤ |centeredCount P N c 0 (x s) b - centeredCount P N c 0 (x 0) b|} ≤
      2*exp (-t*(31+R/2)) := by
  obtain ⟨v,hz,hm,hr⟩ := visit_times hs h0 hp
  let y := x ∘ v
  let X := fun i b => centeredCount P N c 0 (y i) b
  have hm' (i) : v i ∈ S := by rw [← hr]; exact mem_range_self _
  have hy (i) : 0 ≤ y i := hn _ (hm' i)
  have hvar (i) := hv _ (hm' i) _ (hm' (i+1)) (hm (Nat.le_succ i))
  suffices (poissonSample P N).real {b | ∃ j, R ≤ v j ∧ 31+v j ≤ |X j b-X 0 b|} ≤
      2*exp (-t*(31+R/2)) by
    refine (measureReal_mono ?_).trans this
    rintro b ⟨s,hs,hR,hb⟩
    obtain ⟨j,rfl⟩ : s ∈ range v := hr.symm ▸ hs
    exact ⟨j,hR,by simpa only [X,y,comp_apply,hz] using hb⟩
  rcases hx with h|h
  · have ho : Monotone y := h.comp hm
    refine poisson_step_guard (c := c) (I := fun i => Ioc (y i) (y (i+1)))
      (fun _ => measurableSet_Ioc) ?_ ?_ ?_ hm hz ht hc hj R
    · intro i j hne
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · exact Ioc_disjoint_Ioc_of_le (ho hlt)
      · exact (Ioc_disjoint_Ioc_of_le (ho hgt)).symm
    · exact fun i b => centeredCount_sub (hy i) (ho (Nat.le_succ i)) N c b
    · intro i
      have hle := h (hm (Nat.le_succ i))
      simpa only [y,comp_apply,min_eq_left hle,max_eq_right hle] using hvar i
  · have ho : Antitone y := h.comp_monotone hm
    refine poisson_step_guard (c := -c) (I := fun i => Ioc (y (i+1)) (y i))
      (fun _ => measurableSet_Ioc) ?_ ?_ ?_ hm hz ht hc (by rwa [abs_neg]) R
    · intro i j hne
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · exact (Ioc_disjoint_Ioc_of_le (ho hlt)).symm
      · exact Ioc_disjoint_Ioc_of_le (ho hgt)
    · intro i b
      rw [step,← neg_sub,neg_mul]
      exact congrArg Neg.neg (centeredCount_sub (hy (i+1)) (ho (Nat.le_succ i)) N c b)
    · intro i
      have hle := h (hm (Nat.le_succ i))
      simpa only [y,comp_apply,min_eq_right hle,max_eq_left hle,neg_sq] using hvar i

end OracleCount.GridCone
