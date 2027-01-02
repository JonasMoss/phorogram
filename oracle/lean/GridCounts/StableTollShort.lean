module
public import GridCounts.StableTollIntervalCost
import Mathlib.Tactic

/-! # Short intervals pay little at either sign

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Discard the few intervals with large doubled-price gains. Their
reference and rival starts both fit in the remaining error budget.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y : ℕ → ℝ} {j m a b c d : ℕ} {ι : Type} {I : Finset ι} {f g : ι → ℕ}

def tollShort (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K : ℕ) (v e : ℝ) : Prop :=
  ∀ {ι : Type} (I : Finset ι) (f g : ι → ℕ), tollFamily I f g j →
    (∀ i ∈ I, g i ≤ f i + K) → ∑ i ∈ I, tollLocal S W x (f i) (g i) v ≤ e*|v|

theorem tollLight.short {u t B D e H : ℝ} {K : ℕ}
    (hl : tollLight (latticeSites 0 u) W x j v γ e)
    (hu : 0 < u) (ht : 0 < t) (hB : 0 < B) (hD : 0 < D) (hg : 0 < γ)
    (hx : Route (latticeSites 0 u) 0 r x j) (ox : BestPath (latticeSites 0 u) (fee W id 0) x j)
    (hc : tollGain (latticeSites 0 u) 0 x (fee W id (2*v)) j ≤ H)
    (hb : (1+2*(1+6*B/D))*((K:ℝ)+1)*H ≤ e*γ)
    (hy : ∀ ⦃y m⦄, turnNear (latticeSites 0 u) 0 r H W y m →
      ((farVisitKnots u r (B/t^2) W y m).card:ℝ) ≤ e ∧ (m:ℝ)-bridgeClip t D y m ≤ e) :
    tollShort (latticeSites 0 u) W x j K v (4*e) := by
  intro ι I f g hi hk
  let S := latticeSites 0 u
  have hs := sampleSites_finite 0 0 r hu
  let P (i : ι) := tollLocal S W x (f i) (g i) (2*v) ≤ γ
  let J := I.filter fun i => ¬P i
  have hsub : J ⊆ I := filter_subset _ _
  have hj := hi.subset hsub
  have h₁ := hl (I.filter P) f g (fun i h =>
    ⟨(hi.1 i (mem_filter.mp h).1).1,(hi.1 i (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩)
    (hi.subset (filter_subset _ _)).2
  have hcard : (J.card:ℝ)*γ ≤ H := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ ((hj.local_sum hx hs W (2*v)).trans hc)
    exact sum_le_sum fun _ h => (lt_of_not_ge (mem_filter.mp h).2).le
  have hcost : (J.card:ℝ)*K + (1+6*B/D)*(2*((J.card:ℝ)*(K+1))) ≤ e := by
    have ht' := (mul_le_mul_of_nonneg_left hcard
      (by positivity : 0 ≤ (1+2*(1+6*B/D))*((K:ℝ)+1))).trans hb
    rw [← mul_assoc] at ht'
    have hh := le_of_mul_le_mul_right ht' hg
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) J.card]
  obtain ⟨y,m,hy',hbest,hgain⟩ := hj.cost (fun i h => hk i (hsub h)) hx ox hs v
  obtain ⟨hf,hclip⟩ := hy (hx.toll_light_near ox hs hy' hbest hc)
  have hp := hj.pack (fun i h => hk i (hsub h)) hx ox hy' hB hD ht
  rw [← sum_filter_add_sum_filter_not I P]
  refine (add_le_add h₁ hgain).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hp,hf,hclip,hcost]) (abs_nonneg _)

end OracleCount.GridCone
