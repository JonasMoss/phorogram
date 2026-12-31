module
public import GridCounts.StableScaleWindow
import Mathlib.Tactic

/-! # The remaining tail approximates the price gain

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Only the sparsest constraint set is needed to bound the two errors
from imposing constraints and allowing extensions. No minimum price is
needed in the approximation.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {n j : ℕ} {u ε q R D B C : ℝ} {p : Path × Path} {S : Set ℝ}
  {l r : ℝ} {x : ℕ → ℝ}

theorem Route.pinValue_anti (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (W : ℝ → ℝ) (v : ℝ) (hd : D ≤ C) :
    pinValue S l r W C x j v ≤ pinValue S l r W D x j v := by
  obtain ⟨y,k,hy,hp,he⟩ := mem_routeCosts.mp (hx.pin_min hs W D v).1
  exact (hx.pin_min hs W C v).2 (mem_routeCosts.mpr ⟨y,k,hy,hp.mono hd,he⟩)

theorem Route.toll_gain_bounds (hu : 0 < u)
    (hx : Route (latticeSites 0 u) 0 (u*n) x j) (hb : BestPath (latticeSites 0 u)
      (fee (linePath p) id 0) x j) (hd : D ≤ C) (h : ℝ) {H : ℝ} (hH : 0 ≤ H) :
    let S := latticeSites 0 u
    let v := linePrice u h
    let W := linePath p
    let V := pinValue S 0 (u*n) W C x j
    let U := tollTail S 0 (u*n) W D C x j v H
    0 ≤ priceGain n u h p - U ∧
    priceGain n u h p - U ≤ 4*(2*lineZeroMin n u p - (V (-v) + V v)) +
      (pinCost S 0 (u*n) W D x j v - pinTail S 0 (u*n) W D x j v H) := by
  intro S v W V U
  have hs : (S ∩ Icc 0 (u*n)).Finite := sampleSites_finite _ _ _ hu
  have hm : pathCost (fee W id 0) x 0 j = lineZeroMin n u p := hx.optimum_cost hs hb
  have he (w : ℝ) : pinValue S 0 (u*n) W D x j w ≤ lineZeroMin n u p + j*w := by
    have h₁ := (hx.pin_bounds hs W D w).2
    rwa [fee_path_price,hm] at h₁
  have h₁ := hx.tollTail_error hs W D C v H
  rw [hm] at h₁
  change 0 ≤ (2 * lineZeroMin n u p - (segmentValue S 0 (u*n) (fee W id (-v)) +
      segmentValue S 0 (u*n) (fee W id v))) - U ∧ _
  constructor
  · have h₂ := (tollTail_le S 0 (u*n) W D C x j v H).trans (hx.pin_tail_bounds hs W D v hH).1
    unfold pinCost at h₂
    unfold U
    linarith only [he v,he (-v),h₂]
  change 2 * lineZeroMin n u p - (segmentValue S 0 (u*n) (fee W id (-v)) +
      segmentValue S 0 (u*n) (fee W id v)) - U ≤ _
  unfold V U pinCost
  linarith only [h₁,hx.pinValue_anti hs W v hd,hx.pinValue_anti hs W (-v) hd]

theorem stable_toll_gain (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∀ B > (0:ℝ), ∀ C ≥ B, ∃ a > (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ, 0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R →
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*n) x j →
            BestPath S (fee (linePath p) id 0) x j →
            ∀ h ∈ Icc 0 a,
              let v := linePrice u h
              let U := tollTail S 0 (u*n) (linePath p) (B/t^2) (C/t^2) x j v (c*√B*v)
              0 ≤ priceGain n u h p - U ∧ priceGain n u h p - U ≤ h*ε*L*u := by
  obtain ⟨c,hc,hc'⟩ := stable_pin_tail hR (half_pos hε) (half_pos hq)
  refine ⟨c,hc,?_⟩
  intro B hB C hC
  obtain ⟨a,ha,hm⟩ := stable_pin_price hR C (show 0 < ε/8 by positivity) (half_pos hq)
  refine ⟨a,ha,?_⟩
  filter_upwards [hc' B hB,hm,self_mem_nhdsWithin] with u ht hm hu n hn hl hr
  change 0 < u at hu
  intro L t S
  obtain ⟨E,hE,he⟩ := ht n hn hl hr
  obtain ⟨F,hF,hf⟩ := hm n hn hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves q)),?_⟩
  intro p hp x j hx hb h hh v U
  have hh₀ := hh.1
  have hH : 0 ≤ c*√B*v := by unfold v linePrice; positivity
  have h₁ := hx.toll_gain_bounds hu hb (div_le_div_of_nonneg_right hC (sq_nonneg t)) h hH
  have h₂ := hf p (fun h => hp (.inr h)) hx hb h hh.1 hh.2
  dsimp only at h₂
  rw [linePrice_window hu] at h₂
  refine ⟨h₁.1,h₁.2.trans ?_⟩
  dsimp only [L,t,S,v]
  linarith only [h₂,he p (fun h => hp (.inl h)) hx hb h hh.1]

end OracleCount.GridCone
