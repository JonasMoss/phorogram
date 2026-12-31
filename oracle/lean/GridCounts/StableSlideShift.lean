module
public import GridCounts.StableSlidePairCell
public import GridCounts.StableSlideAssign
public import GridCounts.StableSlideShiftNoise
public import GridCounts.StableSlideShiftTail
import Mathlib.Tactic

/-! # A conflict bound covering all eligible long edges

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use overlapping cells with step h. The hit bound grows linearly with
the number of directions. A single oscillation test covers all directions,
so the exceptional probability budget is independent of their number.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem slide_union_weight {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (A : Finset ℤ) (G : ℤ → Set (Path × Path))
    (h : ∀ a ∈ A, n*lineLaw.real (G a) ≤ t) :
    n/(A.card+1)*lineLaw.real (⋃ a ∈ A, G a) ≤ t := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le A G) hn.le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm t,add_mul,one_mul]
  exact le_add_of_nonneg_right ht

theorem stable_pair_shift_many_max {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ {L D g γ h : ℝ} {J n m N f : ℕ},
      0 < g → 0 ≤ γ → 0 < n → g = m*u → h = n*g → 3 ≤ N → L = N*h → f*h ≤ L/4 →
      1024*(100*((J:ℝ)+1))^2*h ≤ L → 8*h ≤ D → L ≤ D → 32*γ < D^2*g → L*2^(2*J) ≤ 1 →
      ∀ A : Finset ℤ, ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
            ∃ I : Finset ℕ, (∀ a ∈ A, ∀ i ∈ slideInterior (u*k) h L,
              (i+2)/N ∈ occupiedCells L x j →
              |slideDir D (v i (outsideTrace (i*h) (i*h+L) w) + a)| * √L ≤ 1 →
              ∀ hu : 0 < u, pairConflict (latticeSites 0 u) (u*k) D γ (i*h) (i*h+L)
                (slideSites hu (i*h+2*h) (i*h+3*h+f*h)) (fun W => v i W + a) w → i ∈ I) ∧
              (I.card:ℝ) ≤
              (K*(A.card+1))*N/(n*max (√L) (1/((1/u)^((1:ℝ)/5)))) + (K*(A.card+1))*N/(2^J*√L) := by
  obtain ⟨C,hC,h₁⟩ := stable_slide_shift_tail_real_max hR (half_pos hq)
  obtain ⟨B,hB,h₂⟩ := stable_slide_shift_noise hR (half_pos hq)
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with u h₁ h₂ hu k hk hl hr L D g γ h J n m N f
    hg hγ hn hm hh' hN hL hBf hs hd hD hgap hJ A v hv
  change 0 < u at hu
  subst h
  have hh : 0 < n*g := by positivity
  have hN' : 0 < N := by omega
  have hL₀ : 0 < L := by rw [hL]; positivity
  have hD₀ := hL₀.trans_le hD
  have hA : 1 ≤ 100*((J:ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) J]
  have hL' : 16*(n*g)+f*(n*g) ≤ L := by
    linarith only [hBf,hs,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) hA) hh.le,hh]
  have hL₁ : L ≤ 1 :=
    (le_mul_of_one_le_right hL₀.le (one_le_pow₀ (by norm_num))).trans hJ
  have hlat (i : ℕ) : i*(n*g) ∈ latticeSites 0 u := by
    refine ⟨(i:ℤ)*n*m,?_⟩
    rw [hm]
    push_cast
    ring
  let F := slideInterior (u*k) (n*g) L
  let G (i : ℕ) (a : ℤ) := pairGridFlag hu (u*k) D γ (i*(n*g)) L g (f*(n*g)) n (fun W => v i W + a)
  let H (i : ℕ) := ⋃ a ∈ A, G i a
  have hv' (i : ℕ) (a : ℤ) : Measurable (fun W => v i W + a) := (hv i).add_const a
  have hweight : 0 < (n:ℝ)/(A.card+1) := by positivity
  obtain ⟨E,hE,he⟩ := h₁ k hk hl hr hh hN' hL hL₁ hγ hweight F H
    (fun i _ => MeasurableSet.biUnion A.countable_toSet fun a _ =>
      measurableSet_pairGridFlag hu hD₀ (hv' i a))
    (fun i hi => slide_union_weight (Nat.cast_pos.mpr hn) (by positivity) A (G i)
      fun a _ => pairGridFlag_bound hu hD₀ (by positivity) (mem_filter.mp hi).2
        hg hm hn (by positivity) hL' hd hgap (hv' i a))
  obtain ⟨E',hE',he'⟩ := h₂ k hk hl hr hh hN hL (hL.symm ▸ hlat N) J hJ
  refine ⟨E ∪ E',(measureReal_union_le _ _).trans ((add_le_add hE hE').trans_eq (add_halves q)),?_⟩
  intro w hw x j hx
  let U := F.filter fun i => w ∈ H i
  let V := F.filter fun i : ℕ => (i+2)/N ∈ occupiedCells L x j ∧
    cellOsc u (i*(n*g)) L (100*((J:ℝ)+1)) (linePath w)
  have h₃ := he w (fun h => hw (Or.inl h))
  have h₄ := he' w (fun h => hw (Or.inr h)) hx V
    (fun _ hi => (mem_filter.mp hi).2.1) (fun _ hi => (mem_filter.mp hi).2.2)
  refine ⟨U ∪ V,?_,?_⟩
  · intro a ha i hi ho hp hu' hc
    apply mem_union.mpr
    by_cases hb : cellOsc u (i*(n*g)) L (100*((J:ℝ)+1)) (linePath w)
    · exact Or.inr (mem_filter.mpr ⟨hi,ho,hb⟩)
    refine Or.inl (mem_filter.mpr ⟨hi,Set.mem_iUnion₂.mpr ⟨a,ha,?_⟩⟩)
    refine pairGridFlag_of_conflict hu hD₀ (by positivity)
      (mem_filter.mp hi).2 hg hm hn rfl hBf hA hs hd hgap (hlat i) ?_ hp hb hc
    rw [hL,← add_mul,← Nat.cast_add]
    exact hlat _
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_union_le U V)
  rw [Nat.cast_add] at hc
  refine hc.trans ((add_le_add h₃ h₄).trans (add_le_add ?_ ?_))
  · rw [div_mul_eq_mul_div,div_div_eq_mul_div,mul_right_comm C]
    gcongr
    exact le_add_of_nonneg_right hB.le
  have hB' : B ≤ (C+B)*(A.card+1) :=
    (le_add_of_nonneg_left hC.le).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  gcongr

theorem stable_pair_shift_many {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ {L D g γ h : ℝ} {J n m N f : ℕ},
      0 < g → 0 ≤ γ → 0 < n → g = m*u → h = n*g → 3 ≤ N → L = N*h → f*h ≤ L/4 →
      1024*(100*((J:ℝ)+1))^2*h ≤ L → 8*h ≤ D → L ≤ D → 32*γ < D^2*g → L*2^(2*J) ≤ 1 →
      ∀ A : Finset ℤ, ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
            ∃ I : Finset ℕ, (∀ a ∈ A, ∀ i ∈ slideInterior (u*k) h L,
              (i+2)/N ∈ occupiedCells L x j →
              |slideDir D (v i (outsideTrace (i*h) (i*h+L) w) + a)| * √L ≤ 1 →
              ∀ hu : 0 < u, pairConflict (latticeSites 0 u) (u*k) D γ (i*h) (i*h+L)
                (slideSites hu (i*h+2*h) (i*h+3*h+f*h)) (fun W => v i W + a) w → i ∈ I) ∧
              (I.card:ℝ) ≤
              (K*(A.card+1))*N/(n*√L) + (K*(A.card+1))*N/(2^J*√L) := by
  obtain ⟨K,hK,h⟩ := stable_pair_shift_many_max hR hq
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with u hu k hk hl hr L D g γ h J n m N f
    hg hγ hn hm hh hN hL hf hs hd hD hgap hJ A v hv
  have hN' : 0 < N := by omega
  have hL₀ : 0 < L := by rw [hL,hh]; positivity
  obtain ⟨E,hE,he⟩ := hu k hk hl hr hg hγ hn hm hh hN hL hf hs hd hD hgap hJ A v hv
  refine ⟨E,hE,?_⟩
  intro w hw x j hx
  obtain ⟨I,hI,hc⟩ := he w hw hx
  refine ⟨I,hI,hc.trans (add_le_add ?_ le_rfl)⟩
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))

theorem stable_slide_shift_many {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ {L D g γ h : ℝ} {J n m N : ℕ},
      0 < g → 0 ≤ γ → 0 < n → g = m*u → h = n*g → 3 ≤ N → L = N*h →
      1024*(100*((J:ℝ)+1))^2*h ≤ L → 8*h ≤ D → L ≤ D → 32*γ < D^2*g → L*2^(2*J) ≤ 1 →
      ∀ A : Finset ℤ, ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
            ((A.biUnion fun a => slideKnots (latticeSites 0 u) (u*k) D γ h L
              (fun i W => v i W + a) w x j).card:ℝ) ≤
              (K*(A.card+1))*N/(n*√L) + (K*(A.card+1))*N/(2^J*√L) := by
  obtain ⟨K,hK,h⟩ := stable_pair_shift_many hR hq
  refine ⟨K,hK,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr L D g γ h' J n m N
    hg hγ hn hm hh hN hL hs hd hD hgap hJ A v hv
  change 0 < u at hu
  have hh' : 0 < h' := by rw [hh]; positivity
  have hL' : 0 < L := by
    rw [hL]
    have : 0 < N := by omega
    positivity
  obtain ⟨E,hE,he⟩ := h k hk hl hr (f:=0) hg hγ hn hm hh hN hL
    (show (0:ℕ)*h' ≤ L/4 by simpa using (by positivity : (0:ℝ) ≤ L/4)) hs hd hD hgap hJ A v hv
  refine ⟨E,hE,?_⟩
  intro w hw x j hx
  obtain ⟨I,hI,hc⟩ := he w hw hx
  refine (Nat.cast_le.mpr (slideKnots_assign_many hu hx.1 hh' hD hL A ?_)).trans hc
  intro a ha i hi ho hp hco
  apply hI a ha i hi ho hp hu
  simp only [Nat.cast_zero,zero_mul,add_zero]
  exact hco.pair (sampleSites_finite _ _ _ hu) (hL'.trans_le hD)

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
  obtain ⟨K,hK,h⟩ := stable_slide_shift_many hR hq
  refine ⟨K*(1+1),by positivity,?_⟩
  filter_upwards [h] with u hu k hk hl hr L D g γ h J n m N
    hg hγ hn hm hh hN hL hs hd hD hgap hJ v hv
  simpa only [singleton_biUnion,add_zero,card_singleton,Nat.cast_one] using
    hu k hk hl hr hg hγ hn hm hh hN hL hs hd hD hgap hJ {0} v hv

end OracleCount.GridCone
