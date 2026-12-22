module

public import Count.Comparator
public import Count.Majorant
public import Count.GridSup

/-! Expected occupied-bin bounds for the linear density on [0,1].
All grids and all their tied minimizers enter a single supremum. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount


variable {n : ℕ}

private theorem integral_small {f : (Fin n → ℝ) → ℝ} {T c : ℝ}
    (hf : Integrable f (iidLaw linearLaw n)) (hb : ∀ᵐ X ∂iidLaw linearLaw n, f X ≤ n)
    (hn : (n:ℝ) = T^3) (ht : T ≤ c) :
    (∫ X, f X ∂iidLaw linearLaw n) ≤ c*T^2 := by
  refine (integral_mono_ae hf (integrable_const (n:ℝ)) hb).trans ?_
  rw [integral_const,probReal_univ,one_smul,hn]
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg T)]

/-- A finite-sample implication for arbitrary data-dependent bin choices.
Only the loss and occupied count need to be observable. The risk assumption
is written in scaled form so the statement also covers n = 0. -/
theorem expected_occupied_upper (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ B : (Fin n → ℝ) → Bins,
      (∀ᵐ X ∂iidLaw linearLaw n, PartitionOn (fun _ => True) (B X)) →
      AEMeasurable (fun X => (occupied X (B X):ℝ)) (iidLaw linearLaw n) →
      Integrable (fun X => totalLoss X (B X)) (iidLaw linearLaw n) →
      (n:ℝ)^(2/3:ℝ) * (∫ X, totalLoss X (B X) ∂iidLaw linearLaw n) ≤ A →
      Integrable (fun X => (occupied X (B X):ℝ)) (iidLaw linearLaw n) ∧
      (∫ X, (occupied X (B X):ℝ) ∂iidLaw linearLaw n) ≤ C * (n:ℝ)^(2/3:ℝ) := by
  obtain ⟨C,hC,h⟩ := occupied_majorant A hA
  refine ⟨C+2,by positivity,?_⟩
  intro n B hB hm hi hrisk
  let T := (n:ℝ) ^ (1/3:ℝ)
  obtain ⟨ht,hn,he⟩ := cube_scale n
  have hb : ∀ᵐ X ∂iidLaw linearLaw n, (occupied X (B X):ℝ) ≤ n := by
    filter_upwards [hB] with X hx
    exact_mod_cast hx.occupied_le X
  have hm' := Integrable.of_bound hm.aestronglyMeasurable (n:ℝ) (by
    filter_upwards [hb] with X hx
    simpa using hx)
  refine ⟨hm',?_⟩
  rw [← he] at hrisk ⊢
  by_cases hT : 2 ≤ T
  · let F := fun X => totalLoss X (B X)
    let D := fun X => (n:ℝ) * max (hi.aemeasurable.mk F X) 0
    have hd : Measurable D := measurable_const.mul (hi.aemeasurable.measurable_mk.max measurable_const)
    have hd0 (X) : 0 ≤ D X := mul_nonneg (by positivity) (le_max_right _ _)
    have heq : D =ᵐ[iidLaw linearLaw n] (fun X => (n:ℝ) * F X) := by
      filter_upwards [hB,hi.aemeasurable.ae_eq_mk] with X hx he'
      have hf : 0 ≤ F X := by
        rw [show F X = totalLoss X (B X) from rfl,hx.totalLoss_eq]
        exact intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)
      change F X = hi.aemeasurable.mk F X at he'
      unfold D
      rw [← he',max_eq_left hf]
    have hdi : Integrable D (iidLaw linearLaw n) := (hi.const_mul (n:ℝ)).congr heq.symm
    have hde : (∫ X, D X ∂iidLaw linearLaw n) ≤ A*T := by
      rw [integral_congr_ae heq,integral_const_mul,hn]
      unfold F T
      linarith only [mul_le_mul_of_nonneg_right hrisk ht]
    obtain ⟨U,_,_,hui,hue,hu⟩ := h n T hT hn D hd hd0 hdi hde
    refine (integral_mono_ae hm' hui ?_).trans (hue.trans
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+2) (sq_nonneg T)))
    filter_upwards [hB,hu,heq] with X hx hxu hxd
    exact hxu _ _ hx hxd.ge
  · exact integral_small hm' hb hn (show T ≤ C+2 by linarith)

/-- The supremum is inside the expectation. This includes arbitrary
data-dependent grid sizes and every tie-breaking rule. -/
theorem expected_gridSup_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Integrable gridSup (iidLaw linearLaw n) ∧
      (∫ X, gridSup X ∂iidLaw linearLaw n) ≤ C * (n:ℝ)^(2/3:ℝ) := by
  obtain ⟨A,hA,hc⟩ := common_comparator
  obtain ⟨C,hC,h⟩ := occupied_majorant A hA
  refine ⟨C+16,by positivity,?_⟩
  intro n
  let T := (n:ℝ) ^ (1/3:ℝ)
  obtain ⟨ht,hn,he⟩ := cube_scale n
  have hi : Integrable gridSup (iidLaw linearLaw n) :=
    Integrable.of_bound (gridSup_measurable n).aestronglyMeasurable n (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (gridSup_nonneg X)]
      exact gridSup_le_n X)
  refine ⟨hi,?_⟩
  rw [← he]
  by_cases hT : 16 ≤ T
  · obtain ⟨D,hm,h0,hdi,hde,hcomp⟩ := hc n T hT hn
    obtain ⟨U,_,hu0,hui,hue,hu⟩ := h n T (by linarith) hn D hm h0 hdi hde
    have hbound : ∀ᵐ X ∂iidLaw linearLaw n, gridSup X ≤ U X + 4*T := by
      filter_upwards [hcomp,hu] with X hx hxu
      apply gridSup_le (by linarith [hu0 X])
      intro G B hB
      by_cases hG : 4*T ≤ (G:ℝ)
      · obtain ⟨B',hB',hb⟩ := hx G hG
        have hl : totalLoss X B ≤ totalLoss X B' := by simpa using hB.bound B' hB'
        exact (hxu _ _ hB.valid ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)).trans hb)).trans
          (le_add_of_nonneg_right (by positivity))
      · have : (occupied X B:ℝ) ≤ G := by exact_mod_cast hB.valid.occupied_grid_le X
        linarith [hu0 X]
    refine (integral_mono_ae hi (hui.add (integrable_const (4*T))) hbound).trans ?_
    rw [integral_add' hui (integrable_const _),integral_const,probReal_univ,one_smul]
    change _ ≤ (C+16)*T^2
    nlinarith only [hue,hT,sq_nonneg T]
  · exact integral_small hi (ae_of_all _ gridSup_le_n) hn (show T ≤ C+16 by linarith)

end OracleCount
