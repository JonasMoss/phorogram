module
public import GridCounts.StableCrossBand
public import GridCounts.StableCrossNested
import Mathlib.Tactic

/-! # Bounding all crossing bins of a competing path

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Each tested edge is paid for by its own reduced cost or
by a site in the split band of an optimal edge. A site pays for
at most two edges, even when other parts of the path change.
-/

open Set (Icc Ioo)
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset
open scoped Classical

variable {S : Set ℝ} {l r s D η : ℝ} {W : ℝ → ℝ}
  {x y : ℕ → ℝ} {j m : ℕ} {N : Finset ℝ}

theorem crossesEdge.charge {a b u v : ℝ} (h : crossesEdge W s D a b u v)
    (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r)
    (hu : u ∈ S ∩ Icc l r) (hv : v ∈ S ∩ Icc l r)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hw : 0 < s)
    (hopt : edgeExcess S l (fee W id 0) a b = 0)
    (hN : ∀ p ∈ S ∩ Ioo l r, splitBand W p D η a b → p ∈ N) :
    u ∈ N ∨ v ∈ N ∨ η*s^3 ≤ 8*edgeExcess S l (fee W id 0) u v := by
  have hmem {p : ℝ} (hp : p ∈ S ∩ Icc l r) (ht : splitBand W p D η a b) : p ∈ N :=
    hN p ⟨hp.1,ha.2.1.trans_lt ht.1,ht.2.1.trans_le hb.2.2⟩ ht
  have hz : η*s^3 ≤ 8*s^3 :=
    mul_le_mul_of_nonneg_right (by linarith only [hη₁]) (by positivity)
  rcases h with ⟨⟨h₁,h₂,h₃,hc⟩,hD⟩ | ⟨⟨h₁,h₂,h₃,hc⟩,hD⟩ | hn | hn
  · rcases cross_band_left hs hl ha hu hb hv hη hη₁ hw h₁ h₂ h₃ hc hopt hD with h|h
    · exact .inl (hmem hu h)
    · exact .inr (.inr h)
  · exact .inr ((cross_band_right hs hl hu ha hv hb hη hη₁ hw h₁ h₂ h₃ hc hopt hD).imp_left
      (hmem hv))
  · have he := hn.excess hw hs hl ha hu hv hb
    rw [hopt,zero_add] at he
    exact .inr (.inr (hz.trans (mul_le_mul_of_nonneg_left he (by norm_num))))
  · have he := hn.excess hw hs hl hu ha hb hv
    rw [hopt,add_zero] at he
    exact .inr (.inr (hz.trans (mul_le_mul_of_nonneg_left he (by norm_num))))

/-- This estimate holds simultaneously over every competing path y.
The covering set N may depend on the optimal path but need not depend
on y. -/
theorem crossBins_bound (hs : (S ∩ Icc l r).Finite)
    (hx : Route S l r x j) (hb : BestPath S (fee W id 0) x j)
    (hy : Route S l r y m) (hη : 0 < η) (hη₁ : η ≤ 1) (hw : 0 < s)
    (hN : ∀ p ∈ S ∩ Ioo l r, ∀ i < j, splitBand W p D η (x i) (x (i+1)) → p ∈ N) :
    ((crossBins W s D x j y m).card:ℝ) ≤ 2*(N.card:ℝ) +
      8*(pathCost (fee W id 0) y 0 m - segmentValue S l r (fee W id 0))/(η*s^3) := by
  let F := fee W id 0
  let U := (range m).filter fun i => y i ∈ N
  let V := (range m).filter fun i => y (i+1) ∈ N
  let T := (range m).filter fun i => η*s^3 ≤ 8*edgeExcess S l F (y i) (y (i+1))
  have hsub : crossBins W s D x j y m ⊆ U ∪ V ∪ T := by
    intro i hi
    obtain ⟨him,t,ht,hc⟩ := mem_crossBins.mp hi
    have h := hc.charge (N := N) hs (hx.left ▸ hx.mem 0 (Nat.zero_le _))
      (hx.site ht.le) (hx.site ht) (hy.site him.le) (hy.site him)
      hη.le hη₁ hw (hx.edgeExcess_zero hs hb ht) (fun p hp => hN p hp t ht)
    simp only [U,V,T,F,mem_union,mem_filter,mem_range,him,true_and,or_assoc]
    exact h
  have hU : U.card ≤ N.card := by
    apply card_le_card_of_injOn y (fun _ h => (mem_filter.mp h).2)
    intro i hi k hk heq
    exact hy.mono.injOn (mem_range.mp (mem_filter.mp hi).1).le
      (mem_range.mp (mem_filter.mp hk).1).le heq
  have hV : V.card ≤ N.card := by
    apply card_le_card_of_injOn (fun i => y (i+1)) (fun _ h => (mem_filter.mp h).2)
    intro i hi k hk heq
    exact Nat.succ.inj (hy.mono.injOn (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hk).1) heq)
  have hT : (T.card:ℝ) ≤ 8*(pathCost F y 0 m - segmentValue S l r F)/(η*s^3) := by
    rw [le_div_iff₀ (by positivity)]
    have he := hy.edgeExcess_bound hs F (I := T) (fun _ h => mem_range.mp (mem_filter.mp h).1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8))
    rw [Finset.mul_sum]
    have hz := Finset.sum_le_sum (s := T) (f := fun _ => η*s^3)
      (g := fun i => 8*edgeExcess S l F (y i) (y (i+1))) (fun _ h => (mem_filter.mp h).2)
    simpa only [Finset.sum_const,nsmul_eq_mul] using hz
  refine le_trans ?_ (add_le_add le_rfl hT)
  have hbound : (crossBins W s D x j y m).card ≤ 2*N.card+T.card := by
    have h₁ := card_le_card hsub
    have h₂ := card_union_le U V
    have h₃ := card_union_le (U ∪ V) T
    omega
  exact_mod_cast hbound

end OracleCount.GridCone
