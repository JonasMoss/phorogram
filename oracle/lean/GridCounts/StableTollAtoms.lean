module
public import GridCounts.StableTollSparse
public import GridCounts.StableScaleTail
import Mathlib.Tactic

/-! # Keeping only arbitrarily large multiples of the fee

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For each assigned price the paired prefix gain is concentrated on a
small set of knots. The outer pins may include every reference knot.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r a b z e f s R σ γ v d c : ℝ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {i j m n : ℕ}

theorem Route.toll_support_cost (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (W : ℝ → ℝ) (D v H : ℝ) :
    pinCost S l r W D x j v - pinTail S l r W D x j v H ≤
      (tollSupport S l r W v (widePins D x j)).card*H := by
  let A := widePins D x j
  let c := fun a => pinCharge S l a (pinNext A r a) W v
  rw [hx.pin_cost_sum hs, pinTail]
  change (∑ a ∈ A, c a) - (∑ a ∈ A, max 0 (c a - H)) ≤
    ((A.filter (fun a => 0 < c a)).card : ℝ) * H
  rw [← sum_sub_distrib,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_le_sum fun a _ => ?_
  split
  · linarith only [le_max_right (0:ℝ) (c a-H)]
  · rename_i hn
    exact sub_nonpos.mpr ((le_of_not_gt hn).trans (le_max_left _ _))

theorem stable_toll_atoms {R ε q A C : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q)
    (hA : 0 < A) :
    ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ,
      0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R → ∀ h : ℝ, 0 ≤ h → h ≤ a →
      let t := (1/u)^((1:ℝ)/5)
      let L := (n:ℝ)*u
      let S := latticeSites 0 u
      let v := linePrice u h
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*n) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ D ≤ C/t^2, ∀ H ∈ Icc 0 (A*v),
          let U := tollTail S 0 (u*n) (linePath p) D (C/t^2) x j v H
          0 ≤ priceGain n u h p - U ∧ priceGain n u h p - U ≤ v*(ε*L*t) := by
  obtain ⟨a,ha,hs⟩ := stable_toll_sparse hR (show 0 < ε/2/A by positivity) (half_pos hq)
  obtain ⟨b,hb,hc⟩ := stable_pin_price hR C (show 0 < ε/8 by positivity) (half_pos hq)
  refine ⟨min a b,lt_min ha hb,?_⟩
  filter_upwards [hs,hc,self_mem_nhdsWithin] with u hs hc hu n hn hl hr h hh hh' t L S v
  change 0 < u at hu
  have hv : 0 ≤ v := by unfold v linePrice; positivity
  obtain ⟨E,hE,he⟩ := hs n hn hl hr h hh (hh'.trans (min_le_left _ _))
  obtain ⟨F,hF,hf⟩ := hc n hn hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx ox D hD H hH U
  obtain ⟨hp,hp'⟩ := not_or.mp hp
  have hm := he p hp hx ox _ (widePins_via D x j)
  have hf' := hf p hp' hx ox h hh (hh'.trans (min_le_right _ _))
  have hsmall := (hx.toll_support_cost (sampleSites_finite 0 0 (u*n) hu)
    (linePath p) D v H).trans (mul_le_mul hm hH.2 hH.1 ((Nat.cast_nonneg _).trans hm))
  have hg := hx.toll_gain_bounds hu ox hD h hH.1
  refine ⟨hg.1,hg.2.trans ?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left hf' (by norm_num : (0:ℝ) ≤ 4)) hsmall).trans_eq ?_
  dsimp only [v,L,t]
  field_simp
  ring

end OracleCount.GridCone
