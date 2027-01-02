module
public import GridCounts.StableThickSpan
public import GridCounts.StableVariationLimit
import Mathlib.Tactic

/-! # A fixed positive width in every run with many edges

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Runs containing a positive fraction of the natural knot scale have
positive span. Choose the truncation threshold so that all bins below
it, even along the whole route, have smaller total length.
-/

open Set MeasureTheory Real Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local

variable {R ε q : ℝ}

theorem Route.thick_edge {S : Set ℝ} {l r d ρ : ℝ} {x : ℕ → ℝ} {j a b : ℕ}
    (hx : Route S l r x j) (hd : 0 < d) (hρ : 0 < ρ)
    (h : 2*(∑ i ∈ Finset.range j, min d (x (i+1)-x i)) ≤ ρ)
    (hab : a ≤ b) (hb : b ≤ j) (hs : ρ < x b-x a) :
    ∃ i, a ≤ i ∧ i < b ∧ d < x (i+1)-x i := by
  by_contra! hn
  have hz : x b-x a ≤ ∑ i ∈ Finset.range j, min d (x (i+1)-x i) := by
    rw [← Finset.sum_Ico_sub x hab]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (s:=Finset.Ico a b) ?_ ?_)
    · exact Finset.sum_le_sum fun i hi => (min_eq_right
        (hn i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)).symm.le
    · exact fun i hi => Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le hb)
    · exact fun i hi _ => le_min hd.le
        (sub_nonneg.mpr (hx.inc i (Finset.mem_range.mp hi)).le)
  linarith only [hρ,h,hs,hz]

theorem stable_thick_near (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ d > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) x j →
            ∀ ⦃a b : ℕ⦄, b ≤ j → ε*t ≤ ((b-a:ℕ):ℝ) →
              ∃ i, a ≤ i ∧ i < b ∧ d < x (i+1)-x i := by
  obtain ⟨ρ,hρ,δ,hδ,h₁⟩ := stable_thick_span hR hε (half_pos hq)
  obtain ⟨C,hC,h₂⟩ := stable_variation_width R hR
  let d := min 1 ((ρ/2*(q/2)/C)^2)
  have hd : 0 < d := lt_min one_pos (by positivity)
  have he : C * √d ≤ ρ/2*(q/2) := by
    rw [← le_div_iff₀' hC,sqrt_le_iff]
    exact ⟨by positivity,min_le_right _ _⟩
  have hR' := zero_lt_one.trans_le hR
  refine ⟨d,hd,δ,hδ,?_⟩
  filter_upwards [h₁,h₂,Ioo_mem_nhdsGT (show (0:ℝ) < (1/4)/(δ*R) by positivity)]
    with u h₁ h₂ hu k hk hl hr t L
  obtain ⟨E,hE,he'⟩ := h₁ k hk hl hr
  obtain ⟨F,hF,hf⟩ := stable_width_tail hρ he (h₂ k hk hl hr d hd (min_le_left _ _))
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans
    ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx a b hb hn
  have hδ' : δ*L*u ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hδ.le) hu.1.le).trans ?_
    exact (lt_div_iff₀' (mul_pos hδ hR')).mp hu.2 |>.le
  have hh := hf p (fun h => hp (Or.inr h)) (hx.mono hδ')
  have hu' := hu.1
  have ht : 0 < t := by unfold t; positivity
  have hba := Nat.cast_pos.mp ((mul_pos hε ht).trans_le hn)
  exact hx.1.thick_edge hd hρ hh (by omega) hb (he' p (fun h => hp (Or.inl h)) hx hb hn)

theorem stable_thick (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ d > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) 0 (linePath p) x j →
            ∀ ⦃a b : ℕ⦄, b ≤ j → ε*t ≤ ((b-a:ℕ):ℝ) →
              ∃ i, a ≤ i ∧ i < b ∧ d < x (i+1)-x i := by
  obtain ⟨d,hd,δ,hδ,h⟩ := stable_thick_near hR hε hq
  refine ⟨d,hd,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr t
  change 0 < u at hu
  obtain ⟨E,hE,he⟩ := h k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x j hx a b hb hn
  exact he p hp (hx.mono (by positivity)) hb hn

end OracleCount.GridCone
