module
public import GridCounts.StableSlideAssign
public import GridCounts.StableSlideShiftNoise
public import GridCounts.StableSlideShiftTail
import Mathlib.Tactic

/-! # A conflict bound covering all eligible long edges

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use overlapping cells with step h. Each occupied cell pays for at most a constant times L/h shifts, both in the hit bound and for large oscillations.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_slide_shift {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ {L D g γ h : ℝ} {J n m N : ℕ},
      0 < g → 0 ≤ γ → 0 < n → g = m*u → h = n*g → 3 ≤ N → L = N*h →
      1024*(100*((J:ℝ)+1))^2*h ≤ L → 8*h ≤ D → L ≤ D → 32*γ < D^2*g → L*2^(2*J) ≤ 1 →
      ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
            ((slideKnots (latticeSites 0 u) (u*k) D γ h L v w x j).card:ℝ) ≤
              K*N/(n*√L) + K*N/(2^J*√L) := by
  obtain ⟨C,hC,h₁⟩ := stable_slide_shift_tail hR (half_pos hq)
  obtain ⟨B,hB,h₂⟩ := stable_slide_shift_noise hR (half_pos hq)
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with u h₁ h₂ hu k hk hl hr L D g γ h J n m N
    hg hγ hn hm hh' hN hL hs hd hD hgap hJ v hv
  change 0 < u at hu
  subst h
  have hh : 0 < n*g := by positivity
  have hN' : 0 < N := by omega
  have hL₀ : 0 < L := by rw [hL]; positivity
  have hD₀ := hL₀.trans_le hD
  have hA : 1 ≤ 100*((J:ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) J]
  have hL' : 16*(n*g) ≤ L := by
    linarith only [hs,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) hA) hh.le,hh]
  have hL₁ : L ≤ 1 :=
    (le_mul_of_one_le_right hL₀.le (one_le_pow₀ (by norm_num))).trans hJ
  have hlat (i : ℕ) : i*(n*g) ∈ latticeSites 0 u := by
    refine ⟨(i:ℤ)*n*m,?_⟩
    rw [hm]
    push_cast
    ring
  let F := slideInterior (u*k) (n*g) L
  let G (i : ℕ) := slideGridFlag hu (u*k) D γ (i*(n*g)) L g n (v i)
  obtain ⟨E,hE,he⟩ := h₁ k hk hl hr hh hN' hL hL₁ hγ hn F G
    (fun i _ => measurableSet_slideGridFlag hu hD₀ (hv i))
    (fun i hi => slideGridFlag_bound hu hD₀ (by positivity) (mem_filter.mp hi).2
      hg hm hn hL' hd hgap (hv i))
  obtain ⟨E',hE',he'⟩ := h₂ k hk hl hr hh hN hL (hL.symm ▸ hlat N) J hJ
  refine ⟨E ∪ E',(measureReal_union_le _ _).trans ((add_le_add hE hE').trans_eq (add_halves q)),?_⟩
  intro w hw x j hx
  let U := F.filter fun i => w ∈ G i
  let V := F.filter fun i : ℕ => (i+2)/N ∈ occupiedCells L x j ∧
    cellOsc u (i*(n*g)) L (100*((J:ℝ)+1)) (linePath w)
  have h₃ := he w (fun h => hw (Or.inl h))
  have h₄ := he' w (fun h => hw (Or.inr h)) hx V
    (fun _ hi => (mem_filter.mp hi).2.1) (fun _ hi => (mem_filter.mp hi).2.2)
  have hcnt : (slideKnots (latticeSites 0 u) (u*k) D γ (n*g) L v w x j).card ≤ (U ∪ V).card := by
    refine slideKnots_assign hu hx.1 hh hD hL ?_
    intro i hi ho hp hc
    apply mem_union.mpr
    by_cases hb : cellOsc u (i*(n*g)) L (100*((J:ℝ)+1)) (linePath w)
    · exact Or.inr (mem_filter.mpr ⟨hi,ho,hb⟩)
    refine Or.inl (mem_filter.mpr ⟨hi,slideGridFlag_of_conflict hu hD₀ (by positivity)
      (mem_filter.mp hi).2 hg hm hn hA hs hd hgap (hlat i) ?_ hp hb hc⟩)
    rw [hL,← add_mul,← Nat.cast_add]
    exact hlat _
  have hc := Nat.cast_le (α := ℝ) |>.mpr (hcnt.trans (card_union_le U V))
  rw [Nat.cast_add] at hc
  refine hc.trans ((add_le_add h₃ h₄).trans (add_le_add ?_ ?_))
  · gcongr
    exact le_add_of_nonneg_right hB.le
  gcongr
  exact le_add_of_nonneg_left hC.le

end OracleCount.GridCone
