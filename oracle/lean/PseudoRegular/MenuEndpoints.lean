module

public import PseudoRegular.MenuAngle
import Mathlib.Tactic

open MeasureTheory Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

variable {n : ℕ} {β : ℝ}

theorem countGain_integrable (w q : ℕ) :
    Integrable (fun g => countGain g w q) gaussLaw := by
  unfold countGain
  exact (integrable_const _).sub (integrable_finsetSum _ fun j _ =>
    (gaussLaw_sum_sq_integrable _).div_const _)

theorem menu_coordinate_integrable (D : ℝ) (i : ℕ) :
    Integrable (fun g => √D * g i) gaussLaw := by
  have hi : Integrable (fun g => g i ^ 2) gaussLaw := by
    simpa using gaussLaw_sum_sq_integrable {i}
  refine Integrable.const_mul (f := fun (g : ℕ → ℝ) => g i) ?_ _
  refine ((integrable_const (1:ℝ)).add hi).mono' (measurable_pi_apply i).aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
  constructor <;> nlinarith [sq_nonneg (g i - 1),sq_nonneg (g i + 1)]

/-- Use the actual grid maximum as a witness at the count endpoint. -/
theorem menu_count_endpoint (hn : 0 < n) (hb : 0 < β) (w q : Fin n → ℕ) :
    ∃ Y : (ℕ → ℝ) → ℝ, Integrable Y gaussLaw ∧
      (∀ᵐ g ∂gaussLaw, ∃ i, Y g ≤ countGain g (w i) (q i)) ∧
      (∫ g, menuSoft β (fun i => countGain g (w i) (q i)) ∂gaussLaw) ≤
        (∫ g, Y g ∂gaussLaw) + log n / β := by
  let X := fun g i => countGain g (w i) (q i)
  have hx (i) : Continuous fun g => X g i := by unfold X countGain; fun_prop
  have hi (i) : Integrable (fun g => X g i) gaussLaw := countGain_integrable _ _
  have hs : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  let Y := fun g => univ.sup' hs (X g)
  have hm : Continuous Y := Continuous.finset_sup'_apply _ fun i _ => hx i
  have hy : Integrable Y gaussLaw := by
    have ht : Integrable (fun g => ∑ i, |X g i|) gaussLaw :=
      integrable_finsetSum _ fun i _ => (hi i).abs
    refine ht.mono' hm.measurable.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    obtain ⟨i,hi',he⟩ := exists_mem_eq_sup' hs (X g)
    rw [Real.norm_eq_abs,show Y g = _ from he]
    exact single_le_sum (f := fun i => |X g i|) (fun _ _ => abs_nonneg _) hi'
  refine ⟨Y,hy,ae_of_all _ fun g => ?_,?_⟩
  · obtain ⟨i,_,he⟩ := exists_mem_eq_sup' hs (X g)
    exact ⟨i,he.le⟩
  have hh := menuSoft_integrable hn hb (X := X) (fun i => (hx i).measurable) hi
  have hb' := integral_mono hh (hy.add (integrable_const (log n / β)))
    (fun g => menuSoft_le hn hb (fun i => le_sup' (X g) (mem_univ i)))
  simp only [Pi.add_apply] at hb'
  rw [integral_add hy (integrable_const _),integral_const,probReal_univ,one_smul] at hb'
  exact hb'

/-- The independent endpoint dominates every pointwise lower witness. -/
theorem menu_normal_endpoint (hn : 0 < n) (hb : 0 < β) (D : ℝ)
    (Z : (ℕ → ℝ) → ℝ) (hZ : Integrable Z gaussLaw)
    (hz : ∀ g, ∃ i : Fin n, Z g ≤ g i) :
    √D * (∫ g, Z g ∂gaussLaw) ≤
      ∫ g, menuSoft β (fun i : Fin n => √D * g i) ∂gaussLaw := by
  rw [← integral_const_mul]
  have hi := menuSoft_integrable hn hb (X := fun (g : ℕ → ℝ) i => √D * g i)
    (fun i => by fun_prop) (fun i => menu_coordinate_integrable D i)
  refine integral_mono (hZ.const_mul _) hi (fun g => ?_)
  obtain ⟨i,h⟩ := hz g
  exact (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans (le_menuSoft hb (fun j : Fin n => √D * g j) i)

end OracleCount.PseudoRegular
