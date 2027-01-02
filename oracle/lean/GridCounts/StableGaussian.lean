module
public import GridCounts.StableGaussianFiber
public import GridCounts.StableGaussianDensity
public import GridCounts.StableGaussianTail
import Mathlib.Tactic

/-! # A selective Gaussian comparison at a single height

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
The inner interval can be much smaller than the Gaussian scale. Its
probability pays for the outer shell without an inverse mesh factor.
No measurable choice of centers or radii is needed.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {u D H η : ℝ} {i j : Fin k} {E F : Set (Fin k → ℝ)}

theorem stable_gaussian_cutoff (E : Set (Fin k → ℝ)) (i j : Fin k)
    (hu : 0 < u) (hH : 0 < H) :
    (normalProduct 0 (fun _ : Fin k => u.toNNReal)).real E ≤
      (normalProduct 0 (fun _ : Fin k => u.toNNReal)).real
        {v | v ∈ E ∧ |v i| ≤ H ∧ |v j| ≤ H} + 4*exp (-(H^2/(2*u))) := by
  let A := {v : Fin k → ℝ | v ∈ E ∧ |v i| ≤ H ∧ |v j| ≤ H}
  have hs : E ⊆ A ∪ ({v : Fin k → ℝ | H < |v i|} ∪ {v : Fin k → ℝ | H < |v j|}) := by
    intro v hv
    by_cases hi : |v i| ≤ H
    · by_cases hj : |v j| ≤ H
      · exact Or.inl ⟨hv,hi,hj⟩
      exact Or.inr (Or.inr (lt_of_not_ge hj))
    exact Or.inr (Or.inl (lt_of_not_ge hi))
  refine ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans ?_))
  exact (add_le_add (stable_gaussian_tail i hu hH) (stable_gaussian_tail j hu hH)).trans_eq
    (by ring)

theorem stable_gaussian_exp (hu : 0 < u) (_hD : 0 < D) (hH : 0 < H) (hη : 0 ≤ η)
    (hij : i ≠ j) (he : MeasurableSet E) (hf : MeasurableSet F)
    (h : ∀ v : Fin k → ℝ, ∃ c r : ℝ, 0 ≤ r ∧ r ≤ D ∧
      (∀ z : ℝ, (v + fun t => if t = i then z else if t = j then -z else 0) ∈ E →
        r ≤ |z-c| ∧ |z-c| ≤ (1+η)*r) ∧
      (∀ z : ℝ, |z-c| < r → (v + fun t => if t = i then z else if t = j then -z else 0) ∈ F))
    (hη1 : η ≤ 1) (hsmall : 10*D*H + 20*D^2 ≤ u) :
    (normalProduct 0 (fun _ : Fin k => u.toNNReal)).real E ≤
      exp 1*η*(normalProduct 0 (fun _ : Fin k => u.toNNReal)).real F + 4*exp (-(H^2/(2*u))) := by
  let A := {v : Fin k → ℝ | v ∈ E ∧ |v i| ≤ H ∧ |v j| ≤ H}
  have hcoord (t : Fin k) : Measurable (fun v : Fin k → ℝ => |v t|) := by fun_prop
  have hm : MeasurableSet A := he.inter ((measurableSet_le (hcoord i)
    measurable_const).inter (measurableSet_le (hcoord j) measurable_const))
  let μ := normalProduct 0 (fun _ : Fin k => u.toNNReal)
  have ht := stable_gaussian_cutoff E i j hu hH
  refine ht.trans (add_le_add ?_ le_rfl)
  have hv : ∀ _ : Fin k, 0 < u.toNNReal := fun _ => Real.toNNReal_pos.mpr hu
  have hs := stableShift_measurable i j
  have hi : ∀ z, stableShift i j z i = z := by simp [stableShift]
  let g := normalDensity 0 (fun _ : Fin k => u.toNNReal)
  have hsub : μ A ≤ ENNReal.ofReal (exp 1*η) * μ F := by
    unfold μ
    rw [normalProduct_eq_withDensity 0 hv,withDensity_apply _ hm,withDensity_apply _ hf]
    refine stable_fiber_compare hm hf hs hi (measurable_normalDensity _ _).ennreal_ofReal
      ENNReal.ofReal_ne_top ?_
    intro v
    obtain ⟨c,r,hr,hrD,hrE,hrF⟩ := h v
    let S := {z | v+stableShift i j z ∈ A}
    have hS : MeasurableSet S := hm.preimage (hs.const_add v)
    have hA : ∀ z ∈ S, r ≤ |z-c| ∧ |z-c| ≤ (1+η)*r := fun z hz => hrE z hz.1
    refine stable_weighted_shell hr hη hS (fun z => g (v + stableShift i j z))
      (fun _ => normalDensity_nonneg _ _ _) hA hrF ?_
    intro z hz w hw
    refine stable_density hu hij hsmall v z w hz.2.1 hz.2.2 ?_
    have hz' := (hA z hz).2
    rw [← sub_sub_sub_cancel_right w z c]
    refine (abs_sub _ _).trans ?_
    linarith only [hw,hz',hrD,mul_le_mul_of_nonneg_right hη1 hr]
  have hn : ENNReal.ofReal (exp 1*η)*μ F ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hreal := ENNReal.toReal_mono hn hsub
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hreal

theorem stable_gaussian (hu : 0 < u) (hD : 0 < D) (hH : 0 < H) (hη : 0 ≤ η)
    (hij : i ≠ j) (he : MeasurableSet E) (hf : MeasurableSet F)
    (h : ∀ v : Fin k → ℝ, ∃ c r : ℝ, 0 ≤ r ∧ r ≤ D ∧
      (∀ z : ℝ, (v + fun t => if t = i then z else if t = j then -z else 0) ∈ E →
        r ≤ |z-c| ∧ |z-c| ≤ (1+η)*r) ∧
      (∀ z : ℝ, |z-c| < r → (v + fun t => if t = i then z else if t = j then -z else 0) ∈ F))
    (hη1 : η ≤ 1) (hsmall : 10*D*H + 20*D^2 ≤ u) :
    (normalProduct 0 (fun _ : Fin k => u.toNNReal)).real E ≤
      exp 1*η*(normalProduct 0 (fun _ : Fin k => u.toNNReal)).real F + 32*u^2/H^4 := by
  exact (stable_gaussian_exp hu hD hH hη hij he hf h hη1 hsmall).trans
    (add_le_add le_rfl (stable_two_tail hu hH))

end OracleCount.GridCone
