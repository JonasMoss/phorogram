module
public import GridCounts.StableSlideCell
public import GridCounts.StableSlideNoise
public import GridCounts.StableSlideTail
import Mathlib.Tactic

/-! # Counting competing long edges on occupied cells

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use one prediction from the exterior per cell. A separate nearly optimal pair can witness each conflict. The exceptional set works simultaneously for every path used to select the occupied cells.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def slideConflicts {u : ℝ} (hu : 0 < u) (r D γ h L : ℝ) (F : Finset ℕ)
    (v : ℕ → (ℝ → ℝ) → ℤ) (w : Path × Path) (x : ℕ → ℝ) (j : ℕ) : Finset ℕ :=
  (F ∩ occupiedCells L x j).filter fun i =>
    |slideDir D (v i (outsideTrace (i*L) (i*L+L) w))| * √L ≤ 1 ∧
    slideConflict (latticeSites 0 u) r D γ (i*L) (i*L+L)
      (slideSites hu (i*L+2*h) (i*L+3*h)) (v i) w

theorem stable_slide {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ {L D g γ : ℝ} {J n m ℓ : ℕ},
      0 < L → 0 < D → 0 < g → 0 ≤ γ → 0 < n → g = m*u → L = ℓ*u →
      1024*(20*((J:ℝ)+1))^2*(n*g) ≤ L → 8*(n*g) ≤ D → 32*γ < D^2*g → L*2^(2*J) ≤ 1 →
      ∀ F : Finset ℕ, (∀ i ∈ F, i*L+L ≤ u*k) →
        ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i ∈ F, Measurable (v i)) →
          ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
            ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
              ((slideConflicts hu (u*k) D γ (n*g) L F v w x j).card:ℝ) ≤
                K/(n*√L) + K/(2^J*√L) := by
  obtain ⟨C,hC,h₁⟩ := stable_slide_tail hR (half_pos hq)
  obtain ⟨B,hB,h₂⟩ := stable_slide_noise hR (half_pos hq)
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [h₁,h₂] with u h₁ h₂ hu k hk hl hr L D g γ J n m ℓ
    hL hD hg hγ hn hm hℓ hs hd hgap hJ F hF v hv
  have hh : 0 < n*g := by positivity
  have hA : 1 ≤ 20*((J:ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) J]
  have hL' : 16*(n*g) ≤ L := by
    linarith only [hs,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) hA) hh.le,hh]
  have hL₁ : L ≤ 1 :=
    (le_mul_of_one_le_right hL.le (one_le_pow₀ (by norm_num))).trans hJ
  let G (i : ℕ) := slideGridFlag hu (u*k) D γ (i*L) L g n (v i)
  obtain ⟨E,hE,he⟩ := h₁ k hk hl hr hL hL₁ hγ hn F G
    (fun i hi => measurableSet_slideGridFlag hu hD (hv i hi))
    (fun i hi => slideGridFlag_bound hu hD (by positivity) (hF i hi)
      hg hm hn hL' hd hgap (hv i hi))
  obtain ⟨E',hE',he'⟩ := h₂ k hk hl hr L hL J hJ
  refine ⟨E ∪ E',(measureReal_union_le _ _).trans ((add_le_add hE hE').trans_eq (add_halves q)),?_⟩
  intro w hw x j hx
  have h₃ := he w (fun h => hw (Or.inl h))
  have h₄ := he' w (fun h => hw (Or.inr h)) hx
  let U := F.filter fun i => w ∈ G i
  let V := (occupiedCells L x j).filter fun i : ℕ => cellOsc u (i*L) L (20*((J:ℝ)+1)) (linePath w)
  have hsub : slideConflicts hu (u*k) D γ (n*g) L F v w x j ⊆ U ∪ V := by
    intro i hi
    obtain ⟨hi,hp,hc⟩ := mem_filter.mp hi
    obtain ⟨hi₁,hi₂⟩ := mem_inter.mp hi
    apply mem_union.mpr
    by_cases ho : cellOsc u (i*L) L (20*((J:ℝ)+1)) (linePath w)
    · exact Or.inr (mem_filter.mpr ⟨hi₂,ho⟩)
    refine Or.inl (mem_filter.mpr ⟨hi₁,slideGridFlag_of_conflict hu hD (by positivity)
      (hF i hi₁) hg hm hn hA hs hd hgap ?_ ?_ hp ho hc⟩)
    · refine ⟨(i:ℤ)*ℓ,?_⟩
      rw [hℓ]
      push_cast
      ring
    refine ⟨((i:ℤ)+1)*ℓ,?_⟩
    rw [hℓ]
    push_cast
    ring
  have hh' := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le U V))
  rw [Nat.cast_add] at hh'
  exact hh'.trans ((add_le_add h₃ h₄).trans (add_le_add
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hB.le) (by positivity))
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity))))

end OracleCount.GridCone
