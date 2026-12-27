module
public import Penalised.FastSurvivalGrid
import Mathlib.Tactic

/-! Sum the second moments across an arbitrary finite family of levels. The coarse coordinates may be retained unconditionally. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalCell
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalPair SurvivalGrid PressureGrid PressureGaussian RefreshNormal
open scoped Classical

variable {m : ℕ} {G : Grid m} {R F L U : ℝ}

structure Layer (G : Grid m) where
  P : Barrier
  x : ℝ
  N : ℕ
  start : aligned G x
  mesh : aligned G P.h

structure Cell (G : Grid m) where
  base : ℕ
  J : ℕ
  fine : Fin J → Layer G

structure Fits (C : Cell G) (R F L U : ℝ) : Prop where
  ratio : 1 ≤ R
  cost : 1 ≤ F
  logs : 0 ≤ L
  levels : (C.J:ℝ)+1 ≤ U
  coarse : (C.base:ℝ) ≤ 2*R
  fine : ∀ i, SurvivalLevel.Size (C.fine i).P (C.fine i).N R F L

variable (C : Cell G)

def part : Option (Fin C.J) → Vec m → ℝ
  | none => fun _ => C.base
  | some i => SurvivalGrid.count G (C.fine i).P (C.fine i).x (C.fine i).N

def total (z : Vec m) := ∑ i, part C i z

theorem total_eq (z : Vec m) : total C z = C.base +
    ∑ i, SurvivalGrid.count G (C.fine i).P (C.fine i).x (C.fine i).N z := by
  rw [total,Fintype.sum_option]
  rfl

theorem lp_part (i : Option (Fin C.J)) : MemLp (part C i) 2 (joint (Fin m)) := by
  cases i with
  | none => exact memLp_const _
  | some i => exact SurvivalGrid.lp ..

theorem lp : MemLp (total C) 2 (joint (Fin m)) :=
  memLp_finsetSum _ fun i _ => lp_part C i

theorem part_second (hs : Fits C R F L U) (i : Option (Fin C.J)) :
    (∫ z, part C i z ^ 2 ∂joint (Fin m)) ≤ 10 * F^4 * R^2 * (1+L) := by
  cases i with
  | some i => exact SurvivalGrid.second G _ (C.fine i).start (C.fine i).mesh (hs.fine i)
  | none =>
    have hF := hs.cost
    have hR := hs.ratio
    have hL := hs.logs
    simp only [part,integral_const,probReal_univ,one_smul]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hs.coarse 2).trans ?_
    calc
      _ ≤ 10 * 1^4 * R^2 * (1+(0:ℝ)) := by nlinarith [sq_nonneg R]
      _ ≤ _ := by gcongr

theorem energy (z : Vec m) :
    total C z ^ 2 ≤ ((C.J:ℝ)+1)*∑ i, part C i z ^ 2 := by
  simpa [total] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ => (1:ℝ)) (fun i => part C i z))

def cap (R F L U : ℝ) := 10 * F^4 * R^2 * (1+L) * U^2

theorem second (hs : Fits C R F L U) :
    (∫ z, total C z ^ 2 ∂joint (Fin m)) ≤ cap R F L U := by
  have hi (i) (_ : i ∈ Finset.univ) := (lp_part C i).integrable_sq
  refine (integral_mono (lp C).integrable_sq
    ((integrable_finsetSum Finset.univ hi).const_mul ((C.J:ℝ)+1)) (energy C)).trans ?_
  rw [integral_const_mul,integral_finsetSum _ hi]
  have he := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => part_second C hs i
  simp only [Finset.card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at he
  have hl := hs.logs
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (C.J:ℝ)+1)).trans ?_
  rw [← mul_assoc,← sq,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs.levels 2) (by positivity)

end OracleCount.Penalised.Extreme.Fast.SurvivalCell
