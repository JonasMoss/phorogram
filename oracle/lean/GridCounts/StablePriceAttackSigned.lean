module
public import GridCounts.StablePriceAttack
public import GridCounts.StableBridgeNear
public import GridCounts.StableSigned
import Mathlib.Tactic

/-! # Matching width increases at opposite prices

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The price interval is chosen before the endpoint tolerance and before
the mesh. At each tested knot the rival and its price may vary.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc Ioo)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def signedIsolated (k : ℕ) (u D a b : ℝ) (p : Path × Path) (x : ℕ → ℝ) (j : ℕ) :=
  (range j).filter fun i => i+2 ≤ j ∧ b ≤ x (i+1)-x i ∧
    x (i+1)-x i + 3*D/4 ≤ x (i+2)-x (i+1) ∧ D ≤ x (i+2)-x (i+1) ∧
    ∃ β y m, |β| ≤ a ∧ BridgeOpt k u β p y m ∧
      ∀ l ≤ m, y l ∉ Ioo (x (i+1)-b) (x (i+1)+b)

theorem stable_signed_isolated {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃β : ℝ⦄ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, |β| ≤ a → BridgeOpt k u β p x j →
          ((signedIsolated k u (1/t) a (ε/t^2) p x j).card:ℝ) ≤ ε*√t := by
  obtain ⟨δ,hδ,he⟩ := stable_price_isolated hR (half_pos hq)
  obtain ⟨K,hK,hf⟩ := stable_negative_count hR (half_pos hq)
  let a := min (1/2) (δ/K)
  refine ⟨a,by unfold a; positivity,?_⟩
  intro ε hε h₁
  filter_upwards [he ε hε h₁,hf,self_mem_nhdsWithin] with u he hf hu k hk hl hr
  change 0 < u at hu
  intro t
  obtain ⟨E,hE,he⟩ := he k hk hl hr
  obtain ⟨F,hF,hf⟩ := hf k hk hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves q)),?_⟩
  intro p hp β x j hβ hx
  have hnear {z : ℝ} {y : ℕ → ℝ} {m : ℕ} (hz : |z| ≤ a) (hy : BridgeOpt k u z p y m) :
      turnNear (latticeSites 0 u) 0 (u*k) (δ*u) (linePath p) y m := by
    obtain ⟨hz₁,hz₂⟩ := le_min_iff.mp hz
    refine (hy.near hk hu (hz₁.trans_lt (by norm_num))).mono ?_
    refine (mul_le_mul_of_nonneg_left (hf p (fun h => hp (.inr h)))
      (show 0 ≤ linePrice u |z| by unfold linePrice; positivity)).trans ?_
    rw [← mul_one K,linePrice_window hu,mul_one]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hK).mp hz₂) hu.le
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (he p (fun h => hp (.inl h)) (hnear hβ hx))
  intro i hi
  obtain ⟨hi,hj,h₁,h₂,h₃,z,y,m,hz,hy,hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,hj,h₁,h₂,h₃,y,m,hnear hz hy,hc⟩

end OracleCount.GridCone
