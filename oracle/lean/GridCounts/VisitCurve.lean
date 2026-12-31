module
public import GridCounts.VisitCurveLine
public import GridCounts.ConeDensityLimit
import Mathlib.Tactic

/-! # Interpolation in the distribution coordinate

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Changing the
horizontal coordinate by F costs at most 1/m in energy when the
increments of F dominate m times the physical lengths. Scaling the
vertical coordinate by √n converts the centred empirical mass into
the centred count at every knot after one further factor of √n.
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {x : ℕ → ℝ} {j : ℕ} {m n : ℝ} {F f : ℝ → ℝ}

theorem visit_curve (Y : ℝ → ℝ) (hx : ∀ i < j, x i < x (i+1)) (hm : 0 < m)
    (hn : 0 ≤ n) (hF : ∀ i < j, m*(x (i+1)-x i) ≤ F (x (i+1))-F (x i)) :
    ∃ v : ℝ → ℝ,
      (∀ A B, HasEnergyOn v A B
        ((n * ∑ i ∈ Finset.range j, (Y (x (i+1))-Y (x i))^2/(x (i+1)-x i))/m)) ∧
      (∀ i ≤ j, √n * v (F (x i)) = n * Y (x i)) ∧
      (∀ t ≤ F (x 0), v t = √n * Y (x 0)) ∧
      (∀ t ≥ F (x j), v t = √n * Y (x j)) := by
  have hf (i : ℕ) (hi : i < j) : F (x i) < F (x (i+1)) :=
    sub_pos.mp ((mul_pos hm (sub_pos.mpr (hx i hi))).trans_le (hF i hi))
  obtain ⟨v,hv,he,hl,hr⟩ := visit_polyline (x := fun i => F (x i))
    (fun i => √n * Y (x i)) hf
  refine ⟨v,fun A B => (hv A B).mono le_rfl le_rfl ?_,?_,hl,hr⟩
  · rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hp := mul_pos hm (sub_pos.mpr (hx i hi'))
    rw [← mul_sub,mul_pow,sq_sqrt hn,mul_div_assoc',div_div,mul_comm _ m]
    exact div_le_div_of_nonneg_left (by positivity) hp (hF i hi')
  · intro i hi
    rw [he i hi,← mul_assoc,mul_self_sqrt hn]

theorem visit_density_curve (Y : ℝ → ℝ) (hx : ∀ i < j, x i < x (i+1))
    (hs : ∀ i ≤ j, x i ∈ Icc (0:ℝ) 1)
    (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m) (hl : ∀ u ∈ Icc (0:ℝ) 1, m ≤ f u)
    (hn : 0 ≤ n) :
    ∃ v : ℝ → ℝ,
      (∀ A B, HasEnergyOn v A B
        ((n * ∑ i ∈ Finset.range j, (Y (x (i+1))-Y (x i))^2/(x (i+1)-x i))/m)) ∧
      (∀ i ≤ j, √n * v ((densLaw f).real (Ioc 0 (x i))) = n * Y (x i)) ∧
      (∀ t ≤ (densLaw f).real (Ioc 0 (x 0)), v t = √n * Y (x 0)) ∧
      (∀ t ≥ (densLaw f).real (Ioc 0 (x j)), v t = √n * Y (x j)) := by
  apply visit_curve (F := fun u => (densLaw f).real (Ioc 0 u)) Y hx hm hn
  intro i hi
  have hp : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ f u := fun u hu => hm.le.trans (hl u hu)
  have h₁ := hs i hi.le
  have h₂ := hs (i+1) hi
  have hint (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : IntervalIntegrable f volume 0 u :=
    (hf.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
  rw [mul_comm,densLaw_interval hf hp le_rfl h₂.1 h₂.2,
    densLaw_interval hf hp le_rfl h₁.1 h₁.2,
    intervalIntegral.integral_interval_sub_left (hint _ h₂) (hint _ h₁),
    ← densLaw_interval hf hp h₁.1 (hx i hi).le h₂.2]
  exact densLaw_lower hf hm hl h₁.1 (hx i hi).le h₂.2

end OracleCount.GridCone
