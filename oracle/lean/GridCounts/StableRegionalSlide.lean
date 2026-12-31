module
public import GridCounts.StableRegionalBusy
import Mathlib.Tactic

/-! # A count bound for exceptional sliding intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each reference edge lies in at most N of the intervals. Bound the
sum by translating the start set separately at each offset.
-/

open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Dyadic
open scoped NNReal ENNReal Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset

theorem regional_slide {f : ℕ → ℝ} {j N : ℕ} {H X : ℝ}
    (hn : 0 < N) (hh : 0 < H) (hf : ∀ i < j, 0 ≤ f i)
    (hb : (N:ℝ)*(∑ i ∈ range j, f i) ≤ H*X) :
    ∃ I : Finset ℕ, (I.card:ℝ) ≤ X ∧ ∀ a ∉ I, a+N ≤ j →
      ∑ i ∈ Finset.Ico a (a+N), f i < H := by
  let I := (Finset.range j).filter fun a =>
    a+N ≤ j ∧ H ≤ ∑ i ∈ Finset.Ico a (a+N), f i
  refine ⟨I,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hh
    refine le_trans ?_ hb
    have hsub (k) (hk : k ∈ Finset.range N) : I.image (·+k) ⊆ Finset.range j := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr ((Nat.add_lt_add_left (mem_range.mp hk) a).trans_le
        (mem_filter.mp ha).2.1)
    calc
      _ = ∑ _ ∈ I, H := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ a ∈ I, ∑ i ∈ Finset.Ico a (a+N), f i :=
        sum_le_sum fun _ h => (mem_filter.mp h).2.2
      _ = ∑ k ∈ range N, ∑ i ∈ I.image (·+k), f i := by
        simp_rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        exact (sum_image (f:=f) (fun _ _ _ _ h => Nat.add_right_cancel h)).symm
      _ ≤ ∑ _ ∈ range N, ∑ i ∈ range j, f i :=
        sum_le_sum fun k hk =>
          sum_le_sum_of_subset_of_nonneg (hsub k hk) fun i hi _ => hf i (mem_range.mp hi)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  intro a ha h
  exact lt_of_not_ge fun h' => ha (mem_filter.mpr ⟨mem_range.mpr (by omega),h,h'⟩)

theorem regional_sparse {J : Finset ℕ} {a : ℝ} {N : ℕ} (hn : 0 < N)
    (hb : 2*(J.card:ℝ) ≤ a) (j : ℕ) :
    ∃ I : Finset ℕ, (I.card:ℝ) ≤ a ∧ ∀ i ∉ I, i+N ≤ j →
      (((Finset.Ico i (i+N)).filter (· ∈ J)).card:ℝ) < (N:ℝ)/2 := by
  let f (k : ℕ) := if k ∈ J then (1:ℝ) else 0
  have hf (S : Finset ℕ) : ∑ k ∈ S, f k = ((S.filter (· ∈ J)).card:ℝ) := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hh : (N:ℝ)*(∑ i ∈ range j, f i) ≤ N/2*a := by
    rw [hf]
    have hc := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card
      (show (Finset.range j).filter (· ∈ J) ⊆ J from fun _ h => (mem_filter.mp h).2))
    have h' := mul_le_mul_of_nonneg_left (show
      (((Finset.range j).filter (· ∈ J)).card:ℝ) ≤ a/2 by linarith) (Nat.cast_nonneg (α:=ℝ) N)
    linarith
  simpa only [hf] using regional_slide hn (by positivity : 0 < (N:ℝ)/2)
    (fun _ _ => by unfold f; split <;> simp) hh

open OracleCount.Penalised.Local

theorem Route.regional_truncated {S : Set ℝ} {r c ρ X : ℝ} {x : ℕ → ℝ} {j N : ℕ}
    (hx : Route S 0 r x j) (hn : 0 < N) (hc : 0 < c) (hr : 0 < ρ)
    (hb : (N:ℝ)*(∑ i ∈ range j, min c (x (i+1)-x i)) ≤ ρ*X) :
    ∃ I : Finset ℕ, (I.card:ℝ) ≤ X ∧ ∀ a ∉ I, a+N ≤ j → ρ ≤ x (a+N)-x a →
      ∃ i, a ≤ i ∧ i < a+N ∧ c < x (i+1)-x i := by
  obtain ⟨I,hI,hi⟩ := regional_slide hn hr
    (fun i hj => le_min hc.le (sub_nonneg.mpr (hx.inc i hj).le)) hb
  refine ⟨I,hI,?_⟩
  intro a ha hj hs
  by_contra! h
  apply (hi a ha hj).not_ge
  refine hs.trans_eq ?_
  rw [← sum_Ico_sub x (Nat.le_add_right a N)]
  exact sum_congr rfl fun i hi =>
    (min_eq_right (h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)).symm

theorem stable_regional_truncated {R ε q ρ : ℝ}
    (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) (hρ : 0 < ρ) :
    ∃ c > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      ∀ N : ℕ, 0 < N → (N:ℝ) ≤ t →
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
        ∃ I : Finset ℕ, (I.card:ℝ) ≤ ε*t ∧ ∀ a ∉ I, a+N ≤ j → ρ*(N:ℝ)^2/t^2 ≤ x (a+N)-x a →
          ∃ i, a ≤ i ∧ i < a+N ∧ c*(N:ℝ)^2/t^2 < x (i+1)-x i := by
  obtain ⟨C,hC,h⟩ := stable_variation_width R hR
  let c := min 1 ((ρ*ε*q/C)^2)
  have hc : 0 < c := by unfold c; positivity
  have hce : C*√c ≤ ρ*ε*q := by
    rw [← le_div_iff₀' hC,sqrt_le_iff]
    exact ⟨by positivity,min_le_right _ _⟩
  refine ⟨c,hc,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr t N hN hn
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  let D := c*(N:ℝ)^2/t^2
  have hD : 0 < D := by unfold D; positivity
  have hD' : D ≤ 1 := by
    unfold D
    rw [div_le_one (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
  have hh : C*√D ≤ (2*ρ*ε*(N:ℝ)/t)/2*(2*q/2) := by
    unfold D
    rw [sqrt_div (by positivity),sqrt_mul hc.le,sqrt_sq (Nat.cast_nonneg _),sqrt_sq ht.le]
    exact le_trans (le_of_eq (by ring : C*(√c*N/t) = C*√c*(N/t)))
      ((mul_le_mul_of_nonneg_right hce (by positivity : 0 ≤ (N:ℝ)/t)).trans_eq (by ring))
  obtain ⟨E,hE,he⟩ := stable_width_tail (by positivity : 0 < 2*ρ*ε*(N:ℝ)/t) hh
    (h k hk hl hr D hD hD')
  refine ⟨E,by linarith,?_⟩
  intro p hp x j hx
  refine hx.1.regional_truncated hN hD (by positivity) ?_
  have ht' := he p hp hx
  rw [show 2*ρ*ε*N/t = 2*(ρ*ε*N/t) by ring] at ht'
  exact (mul_le_mul_of_nonneg_left (show
    (∑ i ∈ range j, min D (x (i+1)-x i)) ≤ ρ*ε*N/t by linarith only [ht'])
    (Nat.cast_nonneg (α:=ℝ) N)).trans_eq (by field_simp)

end OracleCount.GridCone
