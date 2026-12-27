module
public import Penalised.FastRigidityShift
import Mathlib.Tactic

/-! Bridge perturbations share anchors on the coarse grid. Charge the squared change at a cut to the mesh increments since its last anchor. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityBridge
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalGrid RigidityRows SurvivalMenu
open scoped Classical

variable {m : ℕ} {G : Grid m} {z z' : Vec m} {u v A t : ℝ}

def diff (G : Grid m) (z z' : Vec m) (u : ℝ) :=
  RefreshPrune.noise G z u - RefreshPrune.noise G z' u

def cells (G : Grid m) (u A : ℝ) :=
  Finset.univ.filter fun j : Fin m => ((j.val:ℝ)+1)*G.step ∈ Ioc (u-A) u

def Anchors (G : Grid m) (z z' : Vec m) (A : ℝ) :=
  ∀ u, SurvivalConfidence.vertex G u → ∃ v, aligned G v ∧ v ≤ u ∧ u-v ≤ A ∧ diff G z z' v = 0

theorem diff_eq (G : Grid m) (z z' : Vec m) (u : ℝ) :
    diff G z z' u = RefreshPrune.noise G (z-z') u := by
  unfold diff RefreshPrune.noise
  rw [← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [ite_sub_ite]

theorem segment (hv : aligned G v) (hu : aligned G u) (h : v ≤ u) (z : Vec m) :
    (RefreshPrune.noise G z u - RefreshPrune.noise G z v)^2 ≤
      (u-v)*∑ j ∈ cells G u (u-v), (z j)^2 := by
  have hh : aligned G (u-v) := by
    simpa using aligned_sub G hu hv (i := 1) (by simpa)
  have hs := RigidityRows.size G hv hh
  have he := RigidityRows.increment G v (sub_nonneg.mpr h) z
  rw [add_sub_cancel] at he
  have hw : (∑ j, hit G v (u-v) j * z j)^2 ≤
      (∑ j, hit G v (u-v) j) * ∑ j ∈ cells G u (u-v), (z j)^2 := by
    have hc := (cells G u (u-v)).sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ)) z
    simpa [cells,hit,ite_mul,← Finset.sum_filter] using hc
  rw [he,mul_pow,sq_sqrt G.pos.le]
  refine (mul_le_mul_of_nonneg_left hw G.pos.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem local_sq (h : Anchors G z z' A) (hu : SurvivalConfidence.vertex G u) :
    diff G z z' u ^ 2 ≤ A*∑ j ∈ cells G u A, (z j-z' j)^2 := by
  obtain ⟨v,hv,h₁,h₂,h₀⟩ := h u hu
  rw [diff_eq] at h₀ ⊢
  have he := segment hv (SurvivalFeasible.align hu) h₁ (z-z')
  rw [h₀,sub_zero] at he
  refine he.trans (mul_le_mul h₂ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((sub_nonneg.mpr h₁).trans h₂))
  simp only [Pi.sub_apply]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  exact Finset.monotone_filter_right _ (fun _ _ h' => Ioc_subset_Ioc (sub_le_sub_left h₂ u) le_rfl h')


variable {D B : Bins} {f : ℝ × ℝ → ℝ}

theorem sum_sq (hd : legal G D) (hs : B ⊆ D) (h : Anchors G z z' A) (ha : 0 ≤ A)
    (hv : ∀ e ∈ D, SurvivalConfidence.vertex G (f e))
    (hsep : ∀ e ∈ D, ∀ g ∈ D, e.2 ≤ g.1 → f e + A ≤ f g) :
    (∑ e ∈ B, diff G z z' (f e)^2) ≤ A * PressureGaussian.energy (z-z') := by
  have dis : (B:Set (ℝ × ℝ)).PairwiseDisjoint (fun e => cells G (f e) A) := by
    intro e he g hg hne
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨h₃,h₄⟩ := (Finset.mem_filter.mp hj').2
    rcases (hd.1.sep _ (hs he) _ (hs hg)).resolve_left hne with h'|h'
    · linarith [hsep _ (hs he) _ (hs hg) h']
    linarith [hsep _ (hs hg) _ (hs he) h']
  refine (Finset.sum_le_sum (s := B) fun e he => local_sq h (hv e (hs he))).trans ?_
  rw [← Finset.mul_sum,← Finset.sum_biUnion dis]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)) ha

end OracleCount.Penalised.Extreme.Fast.RigidityBridge
