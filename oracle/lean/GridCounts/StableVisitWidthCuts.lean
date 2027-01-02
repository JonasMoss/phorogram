module
public import GridCounts.StableVisitPeriodicCuts
public import GridCounts.StableMarkCost
public import GridCounts.StableBridgeClip
import Mathlib.Tactic

/-! # Cutting at exceptional widths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
In addition to periodic cuts, remove the starts of very short and very
long bins. Each short bin loses half a clipped duration credit. Each
long bin consumes at least the prescribed logarithmic cost.
-/

open Real Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem visit_short_widths {x : ℕ → ℝ} {j : ℕ} {t ρ d : ℝ}
    (hd : 0 < d) (hclip : (j:ℝ) - bridgeClip t d x j ≤ ρ*t/2) :
    (((range j).filter fun n => markWidth t x n < d/2).card:ℝ) ≤ ρ*t := by
  let A := (range j).filter fun n => markWidth t x n < d/2
  let f n := 1 - min 1 (markWidth t x n / d)
  have hc : (A.card:ℝ)*(1/2) ≤ (j:ℝ) - bridgeClip t d x j := by
    calc
      _ = ∑ _n ∈ A, (1/2:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ n ∈ A, f n := by
        refine sum_le_sum fun n hn => ?_
        have h : markWidth t x n / d ≤ 1/2 :=
          (div_le_iff₀ hd).mpr (by linarith only [(mem_filter.mp hn).2])
        unfold f
        linarith only [(min_le_right 1 _).trans h]
      _ ≤ ∑ n ∈ range j, f n := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => sub_nonneg.mpr (min_le_left _ _))
      _ = _ := by simp [f,sum_sub_distrib,markWidth,bridgeClip]
  change (A.card:ℝ) ≤ ρ*t
  linarith only [hc,hclip]

private theorem visit_long_widths {x : ℕ → ℝ} {j : ℕ} {t ρ K : ℝ}
    (hx : ∀ n < j, x n < x (n+1)) (ht : 0 < t) (hK : 0 < K)
    (hρ : 0 < ρ) (hbudget : markBudget t x j ≤ K*t) :
    (((range j).filter fun n => exp (K/ρ) < markWidth t x n).card:ℝ) ≤ ρ*t := by
  let B := (range j).filter fun n => exp (K/ρ) < markWidth t x n
  let f n := log (1+markWidth t x n)
  change (B.card:ℝ) ≤ ρ*t
  apply le_of_mul_le_mul_right _ (div_pos hK hρ)
  calc
    _ = ∑ _n ∈ B, K/ρ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ B, f n := by
      refine sum_le_sum fun n hn => ?_
      have h : exp (K/ρ) ≤ 1 + markWidth t x n :=
        (mem_filter.mp hn).2.le.trans (le_add_of_nonneg_left zero_le_one)
      exact (log_exp _).symm.trans_le (log_le_log (exp_pos _) h)
    _ ≤ ∑ n ∈ range j, f n := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun n hn _ => log_nonneg (le_add_of_nonneg_right
        (markWidth_pos ht (hx n (mem_range.mp hn))).le))
    _ ≤ markBudget t x j := le_add_of_nonneg_left (Nat.cast_nonneg _)
    _ ≤ K*t := hbudget
    _ = _ := by field_simp

theorem VisitSections.width_cuts {ι : Type} {Y : VisitSections ι}
    {S : Set ℝ} {L t K ρ d : ℝ} {P : ℕ}
    (hy : Route S 0 L Y.x Y.j) (hj : ∀ i, Y.b i < Y.j)
    (ht : 0 < t) (hK : 0 < K) (hρ : 0 < ρ) (hd : 0 < d)
    (hP : 0 < P) (hp : K ≤ ρ*P) (hbudget : markBudget t Y.x Y.j ≤ K*t)
    (hclip : (Y.j:ℝ) - bridgeClip t d Y.x Y.j ≤ ρ*t/2) :
    ∃ C : Finset ℝ, (C.card:ℝ) ≤ 3*ρ*t ∧ ∀ Z : Finset ℝ, C ⊆ Z →
      ∀ i, (Y.piece Z i).card ≤ P ∧ ∀ n ∈ Y.piece Z i,
        d/2 ≤ markWidth t Y.x n ∧ markWidth t Y.x n ≤ exp (K/ρ) := by
  obtain ⟨D,hD,hd'⟩ := Y.periodic_cuts hy (fun i => (hj i).le) hP
  have hc : (D.card:ℝ) ≤ ρ*t := by
    refine hD.trans ((div_le_iff₀ (by exact_mod_cast hP : 0 < (P:ℝ))).mpr ?_)
    refine ((markBudget_ge ht hy.inc).trans hbudget).trans ?_
    exact (mul_le_mul_of_nonneg_right hp ht.le).trans_eq (by ring)
  let A := (range Y.j).filter fun n => markWidth t Y.x n < d/2
  let B := (range Y.j).filter fun n => exp (K/ρ) < markWidth t Y.x n
  refine ⟨D ∪ (A ∪ B).image Y.x,?_,?_⟩
  · have hu := (card_union_le D ((A ∪ B).image Y.x)).trans
      (Nat.add_le_add_left (card_image_le.trans (card_union_le _ _)) _)
    have hu' := (Nat.cast_le (α:=ℝ)).mpr hu
    push_cast at hu'
    have ha : (A.card:ℝ) ≤ ρ*t := visit_short_widths hd hclip
    have hb : (B.card:ℝ) ≤ ρ*t := visit_long_widths hy.inc ht hK hρ hbudget
    linarith only [hu',hc,ha,hb]
  intro Z hz i
  refine ⟨hd' Z (union_subset_iff.mp hz).1 i,?_⟩
  intro n hn
  have hnj := mem_range.mpr ((mem_Icc.mp (mem_filter.mp hn).1).2.trans_lt (hj i.1))
  have he : n ∉ A ∪ B := fun h =>
    (mem_filter.mp hn).2.1 (hz (mem_union_right _ (mem_image_of_mem _ h)))
  exact ⟨le_of_not_gt (fun h => he (mem_union_left _ (mem_filter.mpr ⟨hnj,h⟩))),
    le_of_not_gt (fun h => he (mem_union_right _ (mem_filter.mpr ⟨hnj,h⟩)))⟩

end OracleCount.GridCone
