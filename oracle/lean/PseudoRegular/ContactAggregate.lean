module

public import PseudoRegular.ContactScore
public import PseudoRegular.MergeLipBad
public import PseudoRegular.ScoreMean
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

variable {r upper : Bool} {N x η ε δ : ℝ} {X v : Path}
variable {τ : ℝ} {K k : ℕ} {W : ℝ → ℝ} {B : Bins} {Z : Set ℝ}

open AlmostSure PriceLimit
variable {r' : Bool} {A s : ℝ} {Y : ℕ → Path}

/-- Compare sums on two subsets that agree outside a small exceptional set. -/
private theorem sum_outside_bad {S T D H : Finset ℕ} {f g : ℕ → ℝ} {b : ℝ}
    (hd : D ⊆ S) (ht : D ⊆ T) (hh : S \ D ⊆ H) (hb : 0 ≤ b)
    (hf : ∀ k, f k ≤ b) (hg : ∀ k, 0 ≤ g k) (hle : ∀ k ∈ D, f k ≤ g k) :
    ∑ k ∈ S, f k ≤ (∑ k ∈ T, g k) + H.card*b := by
  have hex : ∑ k ∈ S \ D, f k ≤ H.card*b := by
    refine (Finset.sum_le_sum (fun k _ => hf k)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hh)) hb
  rw [← Finset.sum_sdiff hd, add_comm]
  exact add_le_add ((Finset.sum_le_sum hle).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun k _ _ => hg k))) hex

/-- The two sources of exceptional blocks for the contact score are
large movements, and, for upper run comparisons, large slopes. -/
def contactBad (r upper : Bool) (K : ℕ) (τ δ : ℝ) (u : ℝ → ℝ) : Finset ℕ :=
  moveBad K τ δ u ∪ (if r && upper then lipBad K τ δ u else ∅)

theorem contactBad_card (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (ht : 0 < τ) (hτ : √τ ≤ δ^2)
    (hL : 1/τ ≤ K*τ) (hs : 0 ≤ s) (hb : PartOn 0 (K*τ) B)
    (hc : pathPay r' s W B ≤ 5*(K*τ))
    (hm : r = true → upper = true → MergeStable s W B) :
    ((contactBad r upper K τ δ (mergeCurve B W)).card : ℝ) ≤ 805*(K*τ)/δ^2 := by
  have hd : δ ≤ 1 := by linarith
  have hd' := pow_le_one₀ hδ.le hd (n := 2)
  have ht' : τ ≤ 1 := by
    simpa only [sq_sqrt ht.le,one_pow] using
      pow_le_pow_left₀ (sqrt_nonneg _) (hτ.trans hd') 2
  have h1 : 1 ≤ K*τ := ((one_le_div ht).mpr ht').trans hL
  have h2 := moveBad_card hb ht hδ ((mergeEnergy_le_pay r' hs W hb).trans hc)
  have h3 : 1/τ ≤ K*τ/δ^2 := hL.trans (le_div_self (by positivity) (by positivity) hd')
  rw [mul_div_assoc] at h2 ⊢
  unfold contactBad
  split
  · next hu =>
    obtain ⟨hr,hu⟩ := Bool.and_eq_true_iff.mp hu
    have h4 := lipBad_card (hm hr hu) hb ht ht' h1 hδ hd hs hc
    refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    linarith only [h2,h3,h4]
  rw [Finset.union_empty]
  linarith only [h2,Nat.cast_nonneg (α := ℝ) ((moveBad K τ δ (mergeCurve B W)).card)]

theorem contactTile_aggregate (r upper : Bool) (hN : 0 < N) (hδ : 0 < δ) (ht : 0 < τ)
    (hW : ContinuousOn W (Icc 0 (K*τ)))
    (hY : ∀ k : ℕ, ∀ u : I, Y k u = (√τ)⁻¹ * (W (k*τ+τ*u.val) - W (k*τ)))
    (hb : ((contactBad r upper K τ δ (mergeCurve B W)).card : ℝ) ≤ 805*(K*τ)/δ^2)
    {G : Finset ℕ} {y : ℕ → ℝ} (hG : G ⊆ Finset.range K)
    (hg : ((Finset.range K \ G).card : ℝ) ≤ 5*(K*τ)/δ^2)
    (hy : ∀ k ∈ G, |startOffset τ W (mergeCurve B W) k - y k| ≤ 3*δ) :
    let Z := pathContact W B (K*τ)
    let C := ∑ k ∈ Finset.range K, thinCost r ((τ/N)^3) (thinTile Z 0 τ k) / (τ/N)^(5/2:ℝ)
    let V := ∑ k ∈ G, √τ * envScore r upper N (4*δ) (y k) (Y k)
    let E := 810*thinEnvCap N*√τ/δ^2*(K*τ)
    if upper then C ≤ V+E else V ≤ C+E := by
  let Z := pathContact W B (K*τ)
  let C := fun k => thinCost r ((τ/N)^3) (thinTile Z 0 τ k) / (τ/N)^(5/2:ℝ)
  let V := fun k => √τ * envScore r upper N (4*δ) (y k) (Y k)
  let M := √τ * thinEnvCap N
  have hm : 0 ≤ M := mul_nonneg (sqrt_nonneg _) (thinEnvCap_pos hN).le
  let H := contactBad r upper K τ δ (mergeCurve B W) ∪ (Finset.range K \ G)
  let D := Finset.range K \ H
  have hd : D ⊆ Finset.range K := Finset.sdiff_subset
  have hd' : D ⊆ G := by
    intro k hk
    obtain ⟨hk,hh⟩ := Finset.mem_sdiff.mp hk
    exact Classical.byContradiction fun h => hh (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk,h⟩))
  have hh {T : Finset ℕ} (h : T ⊆ Finset.range K) : T \ D ⊆ H := by
    intro k hk
    obtain ⟨hk,hk'⟩ := Finset.mem_sdiff.mp hk
    exact Classical.byContradiction fun hn => hk' (Finset.mem_sdiff.mpr ⟨h hk,hn⟩)
  have he : H.card*M ≤ 810*thinEnvCap N*√τ/δ^2*(K*τ) := by
    have hw : (H.card : ℝ) ≤ 805*(K*τ)/δ^2 + 5*(K*τ)/δ^2 := by
      refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
      rw [Nat.cast_add]
      exact add_le_add hb hg
    exact (mul_le_mul_of_nonneg_right hw hm).trans_eq (by unfold M; ring)
  have hz : IsCompact Z := pathContact_compact hW B
  have hl (k : ℕ) : 0 ≤ C k := div_nonneg
    (thinCost_nonneg (by positivity) (hz.inter_right isClosed_Icc)) (by positivity)
  have hu (k : ℕ) : C k ≤ M := thinCost_tile_cap r hN ht hz k
  have hl' (k : ℕ) : 0 ≤ V k := mul_nonneg (sqrt_nonneg _)
    (thinEnv_nonneg _ _ hN (by positivity) _)
  have hu' (k : ℕ) : V k ≤ M := mul_le_mul_of_nonneg_left
    (thinEnv_le_cap _ _ hN (by positivity) _) (sqrt_nonneg _)
  have hdv (k) (hk : k ∈ D) : if upper then C k ≤ V k else V k ≤ C k := by
    have hki := Finset.mem_range.mp (hd hk)
    have hno : k ∉ contactBad r upper K τ δ (mergeCurve B W) :=
      fun h => (Finset.mem_sdiff.mp hk).2 (Finset.mem_union_left _ h)
    refine contactTile_bound r upper hN ht hδ hki (hY k) (hy k (hd' hk)) ?_ ?_
    · exact fun t h => le_of_not_gt fun he => hno (Finset.mem_union_left _
        (mem_moveBad.mpr ⟨hki,t,h,he⟩))
    intro hr hup s hs t ht
    exact le_of_not_gt fun he => hno (Finset.mem_union_right _ (by
      simp only [hr,hup,Bool.and_self,ite_true]
      exact mem_lipBad.mpr ⟨hki,s,hs,t,ht,he⟩))
  dsimp only
  split
  · next h =>
    exact (sum_outside_bad hd hd' (hh (Finset.Subset.refl _)) hm hu hl'
      (fun k hk => by simpa only [ite_eq_left h] using hdv k hk)).trans
      (add_le_add_right he _)
  · next h =>
    exact (sum_outside_bad hd' hd (hh hG) hm hu' hl
      (fun k hk => by simpa only [ite_eq_right h] using hdv k hk)).trans
      (add_le_add_right he _)

end OracleCount.PseudoRegular
