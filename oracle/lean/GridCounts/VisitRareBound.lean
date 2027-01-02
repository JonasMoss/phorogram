module

public import GridCounts.VisitRareCells
public import GridCounts.VisitMoment
import Mathlib.Tactic

/-! # From quiet visits to all visits inside a root

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). One random
variable pays for the nonquiet cells at every scale. Its fourth
moment is bounded uniformly in the root and in the finest depth.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Dyadic

private theorem local_geometric {m : ℕ} {V : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i ≤ m, V i ≤ 2*(D*√((2:ℝ)^i)) + 1/5*∑ j ∈ Finset.range i, V j) :
    V m ≤ 20*D*√((2:ℝ)^m) := by
  refine (past_sum m (fun _ _ => by positivity) h).trans ?_
  simp_rw [mul_left_comm _ D,← Finset.mul_sum]
  calc
    _ ≤ 2*(D*(10*√((2:ℝ)^m))) := by gcongr; exact geometric_past m
    _ = _ := by ring

theorem local_visits_of_quiet :
    ∃ D : ℝ, 0 < D ∧ ∀ n d m k : ℕ, ∀ T : ℝ, 0 < T → (n:ℝ) = T^3 →
      1 ≤ d → k < 2^d → 1 ≤ (n:ℝ)*width (d+m) →
      ∃ Z : (Fin n → ℝ) → ℝ, Measurable Z ∧ (∀ X, 0 ≤ Z X) ∧
        Integrable (fun X => Z X ^ 4) (iidLaw linearLaw n) ∧
        (∫ X, Z X ^ 4 ∂iidLaw linearLaw n) ≤ D ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ P : Finset ℝ,
          (∀ y ∈ P, y ∈ Ioc (left d k) (right d k)) → ∀ B : ℝ, 0 ≤ B →
          (∀ j ≤ m, (((P.image (cellOf (d+j))).filter
            (QuietCell n T (sampleTimes n X) (d+j))).card:ℝ) ≤ B * √((2:ℝ)^j)) →
          ((P.image (cellOf (d+m))).card:ℝ) ≤ 20*(Z X+B)*√((2:ℝ)^m) := by
  obtain ⟨D,hD,hrare⟩ := rare_cells_local
  refine ⟨3*D,by positivity,?_⟩
  intro n d m k T hT hn hd hk hm
  have hcount (j) (hj : j ≤ m) : 1 ≤ (n:ℝ)*width (d+j) :=
    hm.trans (mul_le_mul_of_nonneg_left (width_anti.antitone (by omega)) (Nat.cast_nonneg n))
  choose! W hWm hW0 hWi hWb hWa using fun j hj => hrare n d j k T hT hn hd hk (hcount j hj)
  obtain ⟨Z,hZm,hZ0,hZi,hZb,hZw⟩ := visit_fourth (m := m) (fun _ => {0})
    (fun j _ => W j) hD.le (fun j _ => by rw [Finset.card_singleton]; exact Nat.one_le_pow _ _ (by decide))
    (fun j hj _ _ => hWm j hj) (fun j hj _ _ => hWi j hj)
    (fun j hj _ _ => hWb j hj)
  refine ⟨Z,hZm,hZ0,hZi,hZb,?_⟩
  have hall := ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => hWa j hj
  filter_upwards [hall] with X hX P hP B hB hQ
  refine local_geometric (V := fun j => ((P.image (cellOf (d+j))).card:ℝ))
    (add_nonneg (hZ0 X) hB) ?_
  intro j hj
  have hw : W j X ≤ Z X * √((2:ℝ)^j) := by
    rw [mul_comm]
    refine (hZw j hj 0 (Finset.mem_singleton_self _) X).trans
      (mul_le_mul_of_nonneg_right ?_ (hZ0 X))
    apply le_sqrt_of_sq_le
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
  refine (hX j hj P hP).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
  rw [add_mul,add_comm (Z X * _)]
  exact add_le_add (hQ j hj) hw

end OracleCount.GridCone
