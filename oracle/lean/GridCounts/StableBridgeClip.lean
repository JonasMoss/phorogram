module
public import GridCounts.StableDeleteRare
public import GridCounts.StableScale
import Mathlib.Tactic

/-! # Clipped duration rewards on near-optimal Gaussian routes

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The test from oracle/notes/micro-bridge.md §1 with cutoff D in
microscopic units. Charge each loss except possibly the final one
to a deletion exception. The cutoff is uniform over all routes.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def bridgeClip (t D : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, min 1 ((x (i+1)-x i)*t^2/D)

theorem Route.bridgeClip_error {S : Set ℝ} {l r t a d D : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j : ℕ} (hx : Route S l r x j) (ht : 0 < t)
    (hD : 0 < D) (ha : D ≤ a) :
    |(j:ℝ) - bridgeClip t D x j| ≤
      ((deleteExceptions W (a/t^2) d x j).card:ℝ) + 1 := by
  let I := insert (j-1) (deleteExceptions W (a/t^2) d x j)
  have hc : I.card ≤ (deleteExceptions W (a/t^2) d x j).card + 1 :=
    card_insert_le _ _
  unfold bridgeClip
  rw [show (j:ℝ) = ∑ _i ∈ range j, (1:ℝ) by simp, ← sum_sub_distrib]
  rw [abs_of_nonneg (sum_nonneg fun i _ => sub_nonneg.mpr (min_le_left _ _))]
  calc
    _ ≤ ∑ i ∈ range j, (if i ∈ I then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro i hi
      have hij := mem_range.mp hi
      split_ifs with h
      · exact sub_le_self _ (le_min zero_le_one
          (div_nonneg (mul_nonneg (sub_nonneg.mpr (hx.inc i hij).le) (sq_nonneg _)) hD.le))
      · have hi' : i < j-1 := by
          have : i ≠ j-1 := fun he => h (mem_insert.mpr (.inl he))
          omega
        have hw : a/t^2 < x (i+1)-x i := lt_of_not_ge fun hw =>
          h (mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_range.mpr hi',Or.inl hw⟩)))
        have h₁ : 1 ≤ (x (i+1)-x i)*t^2/D :=
          (one_le_div hD).mpr (ha.trans ((div_lt_iff₀ (by positivity)).mp hw).le)
        rw [min_eq_left h₁,sub_self]
    _ ≤ _ := by
      rw [← sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_one]
      have he := (card_le_card (show (range j).filter (· ∈ I) ⊆ I from
        fun _ hi => (mem_filter.mp hi).2)).trans hc
      exact_mod_cast he

theorem stable_bridge_clip {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ D₀ > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) x j →
            ∀ D : ℝ, 0 < D → D ≤ D₀ → |(j:ℝ) - bridgeClip t D x j| ≤ ε*L*t := by
  obtain ⟨a,ha,δ,hδ,he⟩ := stable_delete hR (half_pos hε) hq
  refine ⟨a^2,by positivity,δ,hδ,?_⟩
  filter_upwards [he,stable_large_scale.eventually_ge_atTop (1/(ε/2)),
    self_mem_nhdsWithin] with u he ht hu k hk hl hr
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  have ht' : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,h⟩ := he k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x j hx D hD hd
  refine (hx.1.bridgeClip_error (W:=linePath p) (d:=a/t^2) ht' hD hd).trans ?_
  have h₁ : 1 ≤ t*(ε/2) := (div_le_iff₀ (half_pos hε)).mp ht
  have h₂ := mul_le_mul_of_nonneg_left hl (mul_pos ht' (half_pos hε)).le
  unfold t at *
  linarith only [h p hp hx,h₁,h₂]

end OracleCount.GridCone
