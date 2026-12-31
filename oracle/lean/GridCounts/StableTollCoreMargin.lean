module
public import GridCounts.StableTollCoreTest
public import GridCounts.StableTollPatch
import Mathlib.Tactic

/-! # Uniform control of the two ends

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The small total length estimate pays for the two margins at once over
all length bands. It also works for both signs of every small price.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v P d e D M B : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N : ℕ} {I J : Finset ℕ}
variable {F : ℕ → ℕ → ℝ} {U : ℕ → ℝ} {L n : ℕ}
variable {R u t h ε q ρ η μ c L : ℝ}

theorem Route.toll_core_margin (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (hK : 0 < K) (hN : (N:ℝ) ≤ D) (he : 0 ≤ e)
    (ht : tollTotal S W x j D v e) :
    tollBand j N (tollData S W x v) K N ≤ tollCoreBand j (tollData S W x v) K N + 2*(e*|v|) := by
  have h₀ : 0 ≤ e*|v| := mul_nonneg he (abs_nonneg _)
  by_cases hn : K ≤ N
  · have h (a b : ℕ) (ha : a ≤ b) (hb : b ≤ j) (h : b-a ≤ N) :
        tollData S W x v a b ≤ e*|v| := by
      rcases ha.eq_or_lt with rfl|hl
      · rw [hx.toll_diag W v _ hb]
        exact h₀
      exact ht.single hl hb ((Nat.cast_le.mpr h).trans hN)
    refine (hx.toll_core_loss hs W v hK hn).trans ?_
    rw [two_mul,← add_assoc]
    exact add_le_add (add_le_add le_rfl (h _ _ (Nat.zero_le _) (min_le_left ..) (by omega)))
      (h _ _ (Nat.sub_le ..) le_rfl (by omega))
  simpa [tollBand,tollCoreBand,Finset.Ico_eq_empty_of_le (lt_of_not_ge hn).le] using
    mul_nonneg zero_le_two h₀

theorem stable_toll_core_margin (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ d > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ h : ℝ, 0 < h → h ≤ d → ∀ K N : ℕ, 0 < K → (N:ℝ) ≤ δ*L*t →
          tollPairBand S (linePath p) x j K N (linePrice u h) ≤
            tollPairCore S (linePath p) x j K N (linePrice u h) + h*ε*L*u := by
  obtain ⟨d,hd,δ,hδ,hh⟩ := stable_toll_total hR (show 0 < ε/4 by positivity) hq
  refine ⟨d,hd,δ,hδ,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with u hh hu k hk hl hr t L S
  change 0 < u at hu
  have hs := sampleSites_finite 0 0 (u*k) hu
  have hL : 0 < L := zero_lt_one.trans_le hl
  have ht : 0 < t := by unfold t; positivity
  have he : 0 ≤ ε/4*L*t := by positivity
  obtain ⟨E,hE,hh⟩ := hh k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x j hx ox h hpos hsmall K N hK hN
  have h₁ : tollTotal S (linePath p) x j (δ*L*t) (linePrice u (-h)) (ε/4*L*t) :=
    hh p hp hx ox (-h) (by rwa [abs_neg,abs_of_pos hpos])
  rw [show linePrice u (-h) = -linePrice u h by simp [linePrice]] at h₁
  have h₂ : tollTotal S (linePath p) x j (δ*L*t) (linePrice u h) (ε/4*L*t) :=
    hh p hp hx ox h (by rwa [abs_of_pos hpos])
  have hb := add_le_add (hx.toll_core_margin hs hK hN he h₁)
    (hx.toll_core_margin hs hK hN he h₂)
  rw [abs_neg,abs_of_pos (show 0 < linePrice u h by unfold linePrice; positivity)] at hb
  unfold tollPairBand tollPairCore
  have heq : linePrice u h * (ε/4*L*t) = h*(ε/4)*L*u := linePrice_window hu h L (ε/4)
  linarith only [hb,heq]

end OracleCount.GridCone
