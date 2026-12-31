module
public import GridCounts.VisitEnergyMerge
public import GridCounts.ConeLocal
import Mathlib.Tactic

/-! # Comparing a whole grid run with a single bin

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Apply the
cubic merge inequality to prefixes of the run. The target and
density need slope bounds only between its endpoints.
-/

open Real Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {x : ℕ → ℝ} {j : ℕ} {M Y f q : ℝ → ℝ} {A B D E p : ℝ}

theorem BestPath.visit_energy_path {F : ℝ → ℝ → ℝ} (hx : BestPath S F x j)
    (h : CentredOn (S ∩ Icc A B) M f Y)
    (hf : BoundedSlope A B E f) (hq : BoundedSlope A B D q)
    (hA : A ≤ x 0) (hB : x j ≤ B) :
    (∑ i ∈ Finset.range j, (Y (x (i+1))-Y (x i))^2/(x (i+1)-x i)) +
      2*(histogramFee M q 0 (x 0) (x j) - pathCost (histogramFee M q 0) x 0 j) ≤
      (Y (x j)-Y (x 0))^2/(x j-x 0) + (2*D^2+2*E^2)*(x j-x 0)^3 := by
  have hm (i : ℕ) (hi : i ≤ j) : x i ∈ S ∩ Icc A B :=
    ⟨hx.mem i hi,hA.trans (hx.ordered (Nat.zero_le i) hi),(hx.ordered hi le_rfl).trans hB⟩
  generalize hj : j = k
  have hk : k ≤ j := hj.ge
  clear hj
  induction k with
  | zero => simp [pathCost,histogramFee]
  | succ k ih =>
    rw [Finset.sum_range_succ,← pathCost_add _ _ (Nat.zero_le k) (Nat.le_succ k),
      pathCost_single]
    by_cases h₀ : k = 0
    · subst k
      have h₁ := sub_pos.mpr (hx.inc 0 hk)
      simp only [Finset.sum_range_zero,show pathCost (histogramFee M q 0) x 0 0 = 0 by
        simp [pathCost],zero_add,sub_self,mul_zero,add_zero]
      exact le_add_of_nonneg_right (by positivity)
    have h₁ := hx.mono (Nat.pos_of_ne_zero h₀) (Nat.le_of_succ_le hk)
    have h₂ := hx.inc k hk
    have h₃ := visit_energy_merge h hf hq (hm 0 (Nat.zero_le _))
      (hm k (Nat.le_of_succ_le hk)) (hm _ hk) h₁ h₂
    have hn : 0 ≤ (2*D^2+2*E^2)*(x (k+1)-x k)^3 :=
      mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr h₂.le) _)
    linarith only [ih (Nat.le_of_succ_le hk),h₃,hn]

/-- The additive overhead for a price p is at most twice the number
of bins times its negative part. Nonnegative prices give no overhead. -/
theorem BestPath.visit_energy_price (hx : BestPath S (histogramFee M q p) x j)
    (h : CentredOn (S ∩ Icc A B) M f Y)
    (hf : BoundedSlope A B E f) (hq : BoundedSlope A B D q)
    (hA : A ≤ x 0) (hB : x j ≤ B) :
    (∑ i ∈ Finset.range j, (Y (x (i+1))-Y (x i))^2/(x (i+1)-x i)) ≤
      (Y (x j)-Y (x 0))^2/(x j-x 0) + (2*D^2+2*E^2)*(x j-x 0)^3 +
      2*j*max (-p) 0 := by
  by_cases hj : j = 0
  · subst j
    simp
  let y := fun k : ℕ => if k = 0 then x 0 else x j
  have hy (k : ℕ) (_ : k ≤ 1) : y k ∈ S := by
    unfold y
    split <;> exact hx.mem _ (by omega)
  have hi (k : ℕ) (hk : k < 1) : y k < y (k+1) := by
    have : k = 0 := by omega
    subst k
    exact hx.mono (Nat.pos_of_ne_zero hj) le_rfl
  have hp := hx.best y 1 rfl rfl hy hi
  have he (a b) : histogramFee M q p a b = histogramFee M q 0 a b + p := by
    simp [histogramFee]
  have he' : pathCost (histogramFee M q p) x 0 j =
      pathCost (histogramFee M q 0) x 0 j + j*p := by
    simp only [pathCost,he,Finset.sum_add_distrib,Finset.sum_const,
      Nat.card_Ico,tsub_zero,nsmul_eq_mul]
  rw [he',pathCost_single,he] at hp
  change _ ≤ histogramFee M q 0 (x 0) (x j) + p at hp
  have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
  have h₂ := mul_le_mul_of_nonneg_left (le_max_left (-p) 0) (sub_nonneg.mpr h₁)
  linarith only [hp,h₂,le_max_right (-p) 0,hx.visit_energy_path h hf hq hA hB]

end OracleCount.GridCone
