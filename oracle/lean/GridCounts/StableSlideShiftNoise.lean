module
public import GridCounts.StableSlideNoise
public import GridCounts.StableSlideShiftCover
import Mathlib.Tactic

/-! # Large oscillations among occupied overlapping intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Select rare cells at each of the three offsets separately, using the
same exceptional probability budget at each offset. The cover then
charges each shifted interval to a selected cell with multiplicity at most N.
-/

open MeasureTheory Real Filter Finset
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_slide_shift_noise {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
      (k:ℝ)*u ≤ R → ∀ {h L : ℝ} {N : ℕ}, 0 < h → 3 ≤ N → L = N*h → L ∈ latticeSites 0 u →
        ∀ J : ℕ, L*2^(2*J) ≤ 1 →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
            ∀ I : Finset ℕ, (∀ i ∈ I, (i+2)/N ∈ occupiedCells L x j) →
              (∀ i ∈ I, cellOsc u (i*h) L (100*((J:ℝ)+1)) (linePath w)) →
                (I.card:ℝ) ≤ K*N/(2^J*√L) := by
  obtain ⟨K,hK,hsel⟩ := stable_cell_select hR (show 0 < q/3 by positivity)
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [hsel,self_mem_nhdsWithin] with u hsel hu
  change 0 < u at hu
  intro k hk hl hr h L N hh hn heq hlat J hJ
  have hn₀ : 0 < N := by omega
  have hL : 0 < L := by rw [heq]; positivity
  have hg : 0 < u/N := by positivity
  let r := 20*((J:ℝ)+1)
  let T (w : Path × Path) (x : ℕ → ℝ) (j : ℕ) (a : ℝ) :=
    (occupiedCells L x j).filter fun i : ℕ => cellOsc (u/N) (a+i*L) L r (linePath w)
  have sel (a : ℝ) : ∃ E : Set (Path × Path), lineLaw.real E ≤ q/3 ∧ ∀ w ∉ E,
      ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
        ((T w x j a).card:ℝ) ≤ K/(2^J*√L) := by
    let Q (i : ℕ) := {W | cellOsc (u/N) (a+i*L) L r W}
    have he (i : ℕ) (w : Path × Path) :
        w ∈ cellEvent a L Q i ↔ cellOsc (u/N) (a+i*L) L r (linePath w) := by
      change cellOsc (u/N) (a+i*L) L r (slopeTrace (a+i*L) (a+((i:ℝ)+1)*L) w) ↔ _
      rw [add_one_mul,← add_assoc]
      exact cellOsc_trace le_rfl le_rfl w
    have hs : cellSmall a L J Q := by
      refine ⟨fun _ => cellOsc_measurable hg _ _ _,fun i => ?_⟩
      rw [show cellEvent a L Q i = {w | cellOsc (u/N) (a+i*L) L r (linePath w)}
        from Set.ext (he i)]
      exact (cellOsc_bound hg hL _ r).trans (slide_exp J)
    obtain ⟨E,hE,h'⟩ := hsel k hk hl hr L hL J hJ a Q hs
    refine ⟨E,hE,?_⟩
    intro w hw x j hx
    exact h' w hw hx _ (filter_subset _ _) fun i hi => (he i w).mpr (mem_filter.mp hi).2
  obtain ⟨E,hE,hm⟩ := sel (-L)
  obtain ⟨F,hF,h₀⟩ := sel 0
  obtain ⟨G,hG,hp⟩ := sel L
  refine ⟨E ∪ F ∪ G,(measureReal_union_le _ _).trans ?_,?_⟩
  · linarith only [measureReal_union_le (μ := lineLaw) E F,hE,hF,hG]
  intro w hw x j hx I hocc hbad
  have h₁ := hm w (fun e => hw (.inl (.inl e))) hx
  have h₂ := h₀ w (fun e => hw (.inl (.inr e))) hx
  have h₃ := hp w (fun e => hw (.inr e)) hx
  have hc : I.card ≤ ((T w x j (-L)).card+(T w x j 0).card+(T w x j L).card)*N := by
    refine slide_cover_card hn₀ fun i hi => ?_
    have hbad' := hbad i hi
    rw [show 100*((J:ℝ)+1) = 5*r by unfold r; ring] at hbad'
    simp only [T,mem_filter,hocc i hi,true_and]
    exact slide_osc_cover hh hn heq hlat (by unfold r; positivity) hbad'
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hc'
  refine hc'.trans ((mul_le_mul_of_nonneg_right (add_le_add (add_le_add h₁ h₂) h₃)
    (Nat.cast_nonneg N)).trans ?_)
  exact le_of_eq (by ring)

end OracleCount.GridCone
