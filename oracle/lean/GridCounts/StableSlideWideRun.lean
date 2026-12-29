module
public import GridCounts.StableVariationLimit
import Mathlib.Tactic

/-! # Starts near a run spanning too much time

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A span longer than Z still costs at least Z when each width is truncated
at Z. Each bin contributes to at most 3M possible starts.
-/

open Finset Real MeasureTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def wideStarts (Z : ℝ) (M : ℕ) (x : ℕ → ℝ) (j : ℕ) :=
  (range j).filter fun i => ∃ c d : ℕ, c ≤ d ∧ c ≤ i+M ∧ i ≤ d ∧ d ≤ j ∧ d-c ≤ M ∧ Z < x d-x c

private theorem wide_charge {j M : ℕ} {f : ℕ → ℝ} {Z : ℝ}
    (hf : ∀ k < j, 0 ≤ f k) (U : Finset ℕ)
    (hc : ∀ i ∈ U, Z ≤ ∑ k ∈ (range j).filter (fun k => i ≤ k+M ∧ k < i+2*M), f k) :
    U.card*Z ≤ 3*(M:ℝ)*∑ k ∈ range j, f k := by
  have hs := sum_le_sum hc
  simp_rw [sum_filter] at hs
  rw [sum_const,nsmul_eq_mul,sum_comm] at hs
  rw [mul_sum]
  refine hs.trans (sum_le_sum fun k hk => ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf k (mem_range.mp hk))
  have hsub : (U.filter fun i => i ≤ k+M ∧ k < i+2*M) ⊆ Ico (k+1-2*M) (k+M+1) := by
    intro i hi
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hi
    exact mem_Ico.mpr (by omega)
  have hcard := card_le_card hsub
  rw [Nat.card_Ico] at hcard
  exact_mod_cast hcard.trans (show k+M+1-(k+1-2*M) ≤ 3*M by omega)

theorem Route.wideStarts_le {S : Set ℝ} {l r Z : ℝ} {x : ℕ → ℝ} {j : ℕ}
    (hx : Route S l r x j) (hZ : 0 < Z) (M : ℕ) :
    (wideStarts Z M x j).card*Z ≤
      3*(M:ℝ)*∑ k ∈ range j, min Z (x (k+1)-x k) := by
  let f (k : ℕ) := min Z (x (k+1)-x k)
  have hf (k : ℕ) (hk : k < j) : 0 ≤ f k :=
    le_min hZ.le (sub_nonneg.mpr (hx.inc k hk).le)
  apply wide_charge hf
  intro i hi
  obtain ⟨_,c,d,hcd,hc,hd,hj,hM,hw⟩ := mem_filter.mp hi
  let T := (range j).filter fun k => i ≤ k+M ∧ k < i+2*M
  have hn (k) (hk : k ∈ T) : 0 ≤ f k := hf k (mem_range.mp (mem_filter.mp hk).1)
  have hsub : Ico c d ⊆ T := by
    intro k hk
    obtain ⟨hl,hr⟩ := mem_Ico.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  by_cases h : ∃ k ∈ Ico c d, Z < x (k+1)-x k
  · obtain ⟨k,hk,hk'⟩ := h
    exact (min_eq_left hk'.le).symm.trans_le (single_le_sum hn (hsub hk))
  push Not at h
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hn k hk)
  refine hw.le.trans_eq ?_
  rw [← sum_Ico_sub x hcd]
  exact sum_congr rfl fun k hk => (min_eq_right (h k hk)).symm

theorem stable_wide_starts {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ Z : ℝ, 0 < Z → Z ≤ 1 → ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧
        ∀ w ∉ E, ∀ M : ℕ, 0 < M → ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
          ((wideStarts Z M x j).card:ℝ) ≤ K*M/√Z := by
  obtain ⟨C,hC,h⟩ := stable_variation_width R hR
  refine ⟨3*(C/q),by positivity,?_⟩
  filter_upwards [h] with u hu k hk hl hr Z hZ hZ'
  have he : C * √Z ≤ 2*(C/q)*√Z/2*(2*q/2) := by field_simp; exact le_rfl
  obtain ⟨E,hE,hv⟩ := stable_width_tail (show 0 < 2*(C/q)*√Z by positivity) he
    (hu k hk hl hr Z hZ hZ')
  refine ⟨E,by simpa using hE,?_⟩
  intro w hw M _ x j hx
  have ht : (∑ i ∈ range j, min Z (x (i+1)-x i)) ≤ C/q*√Z := by
    linarith only [hv w hw hx]
  apply le_of_mul_le_mul_right _ hZ
  refine (hx.1.wideStarts_le hZ M).trans
    ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_)
  field_simp
  rw [sq_sqrt hZ.le]

end OracleCount.GridCone
