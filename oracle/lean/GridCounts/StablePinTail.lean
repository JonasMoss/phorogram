module
public import GridCounts.StablePinSum
import Mathlib.Tactic

/-! # Discarding all bounded contributions to the cost of pinning

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At width B in microscopic units only the part of each charge
above a small multiple of √B times the price needs to be retained.
The multiplier is independent of the width cutoff and of the mesh.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def pinTail (S : Set ℝ) (l r : ℝ) (W : ℝ → ℝ) (D : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (v H : ℝ) :=
  let A := widePins D x j
  ∑ a ∈ A, max 0 (pinCharge S l a (pinNext A r a) W v - H)

variable {S : Set ℝ} {l r D v H : ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ} {j : ℕ}

theorem Route.pin_tail_bounds (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (W : ℝ → ℝ) (D v : ℝ) (hH : 0 ≤ H) :
    let C := pinCost S l r W D x j v
    let T := pinTail S l r W D x j v H
    T ≤ C ∧ C ≤ T + (widePins D x j).card*H := by
  have hl : l ∈ S := hx.left ▸ hx.mem _ (Nat.zero_le _)
  have hr : r ∈ S := hx.right ▸ hx.mem _ le_rfl
  dsimp only [pinTail]
  rw [hx.pin_cost_sum hs]
  constructor
  · refine sum_le_sum fun a ha => max_le ?_ (sub_le_self _ hH)
    exact add_nonneg (pinToll_nonneg hs hl hr (hx.pin_sites D) ha _)
      (pinToll_nonneg hs hl hr (hx.pin_sites D) ha _)
  · rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_le_sum fun _ _ => sub_le_iff_le_add.mp (le_max_right _ _)

theorem stable_pin_tail {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∀ B > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ,
      0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R →
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*n) x j →
            BestPath S (fee (linePath p) id 0) x j →
            ∀ h : ℝ, 0 ≤ h →
              let v := linePrice u h
              pinCost S 0 (u*n) (linePath p) (B/t^2) x j v ≤
                pinTail S 0 (u*n) (linePath p) (B/t^2) x j v (c*√B*v) + h*ε*L*u := by
  obtain ⟨K,hK,h⟩ := stable_pin_sites hR hq
  refine ⟨ε/K,by positivity,?_⟩
  intro B hB
  filter_upwards [h B hB,self_mem_nhdsWithin] with u h hu n hn hl hr
  change 0 < u at hu
  intro L t S
  obtain ⟨E,hE,he⟩ := h n hn hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x j hx hb h hh v
  have hv : 0 ≤ v := by unfold v linePrice; positivity
  have hH : 0 ≤ ε/K*√B*v := by positivity
  refine (hx.pin_tail_bounds (sampleSites_finite _ _ _ hu) (linePath p)
    (B/t^2) v hH).2.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (he p hp hx hb) hH).trans ?_
  have heq : K*t/√B * (ε/K*√B*v) = h*ε*u := by
    rw [show K*t/√B * (ε/K*√B*v) = linePrice u h*(ε*1*t) by
      unfold v; field_simp]
    unfold t
    rw [linePrice_window hu,mul_one]
  exact heq.trans_le (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (mul_nonneg hh hε.le) hl) hu.le)

end OracleCount.GridCone
