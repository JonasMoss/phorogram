module
public import GridCounts.StableTollLocal
import Mathlib.Tactic

/-! # A simultaneous estimate for families of returning signed prefixes

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For any subset of the prescribed sites, choose a separate competing
prefix ending at or beyond the next site and an excess allowance. Control the sum
of the original tolls above the respective allowances.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r : ℝ} {x : ℕ → ℝ} {j : ℕ} {A P I : Finset ℝ}

def returningFamily (S : Set ℝ) (l r : ℝ) (x : ℕ → ℝ) (j : ℕ)
    (A P I : Finset ℝ) (F : ℝ → ℝ → ℝ) (H : ℝ → ℝ) :=
  ∀ z ∈ I, let b := pinNext A r z
           ∃ d, UsesSite x j d ∧ b ≤ d ∧ (d = b ∨ ∀ p ∈ P, p ≤ z ∨ d ≤ p) ∧
             ∃ y k, Route S l d y k ∧ pathCost F y 0 k ≤ segmentValue S l d F + H z ∧
               tollReturn P x j z d y k

theorem Route.toll_family (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hp : viaSites P x j) (ha : viaSites A x j) (hi : I ⊆ A)
    {F : ℝ → ℝ → ℝ} {H : ℝ → ℝ} (h : returningFamily S l r x j A P I F H) :
    (∑ z ∈ I, max 0 (pinToll S l z (pinNext A r z) F - H z)) ≤
      3 * (pathCost F x 0 j - tollPrefix S l P F r) := by
  refine le_trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi
    (fun _ _ _ => sub_nonneg.mpr tollSpan_le))) (hx.toll_span_sum hs hp ha F)
  refine sum_le_sum fun z hz => max_le (sub_nonneg.mpr tollSpan_le) (sub_le_sub le_rfl ?_)
  have h₀ := ha z (hi hz)
  have hm : UsesSite x j (pinNext A r z) ∧ z ≤ pinNext A r z := by
    rcases pinNext_mem A r z with h₁|⟨h₁,h₂⟩
    · rw [h₁]
      obtain ⟨i,hi,rfl⟩ := h₀
      exact ⟨⟨j,le_rfl,hx.right⟩,(hx.site hi).2.2⟩
    exact ⟨ha _ h₁,h₂.le⟩
  obtain ⟨d,hd,hbd,hg,y,k,hy,hc,hr⟩ := h z hz
  exact le_of_not_gt fun hgt => (hx.tollSpan_gt_iff hs h₀ hm.1 hm.2).mp hgt
    d hd hbd hg y k hy hc hr

theorem stable_toll_family {R ε q : ℝ} (hR : 1 ≤ R) (C : ℝ) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ,
      0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R →
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*n) x j →
            BestPath S (fee (linePath p) id 0) x j →
            ∀ h : ℝ, 0 ≤ h → h ≤ a →
            ∀ A I : Finset ℝ, viaSites A x j → I ⊆ A →
            ∀ H : ℝ → ℝ, ∀ v : ℝ, v = -linePrice u h ∨ v = linePrice u h →
              let F := fee (linePath p) id v
              returningFamily S 0 (u*n) x j A (widePins (C/t^2) x j) I F H →
              (∑ z ∈ I, max 0 (pinToll S 0 z (pinNext A (u*n) z) F - H z)) ≤ h*ε*L*u := by
  obtain ⟨a,ha,hw⟩ := stable_pin_price hR C (show 0 < ε/3 by positivity) hq
  refine ⟨a,ha,?_⟩
  filter_upwards [hw,self_mem_nhdsWithin] with u hw hu n hn hl hr
  change 0 < u at hu
  intro L t S
  obtain ⟨E,hE,he⟩ := hw n hn hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x j hx hb h hh hha A I hA hI H v hv F hf
  have hs : (S ∩ Icc 0 (u*n)).Finite := sampleSites_finite _ _ _ hu
  have hm : pathCost (fee (linePath p) id 0) x 0 j = lineZeroMin n u p :=
    hx.optimum_cost hs hb
  refine (hx.toll_family hs (widePins_via (C/t^2) x j) hA hI hf).trans ?_
  have h₁ := he p hp hx hb h hh hha
  dsimp only at h₁
  rw [linePrice_window hu,← hm] at h₁
  have h₂ := (hx.pin_bounds hs (linePath p) (C/t^2) (-v)).2
  rw [fee_path_price] at h₂
  unfold F L
  rw [hx.tollPrefix_end,fee_path_price]
  unfold t at *
  rcases hv with rfl|rfl
  · rw [neg_neg] at h₂
    linarith only [h₁,h₂]
  linarith only [h₁,h₂]

end OracleCount.GridCone
