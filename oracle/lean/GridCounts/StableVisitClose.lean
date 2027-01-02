module
public import GridCounts.StableRampWhole
public import GridCounts.StableVisitDrift
public import GridCounts.StableBridgeNear
import Mathlib.Tactic

/-! # Whole-window height comparison for signed optima

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose a cost tolerance giving the prescribed fraction of a Gaussian
step in the height bound. One price interval then works for every
pair of signed optima, including ties.
-/

open Real MeasureTheory Filter
open Set (Icc)
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_visit_close {R κ q : ℝ} (hR : 1 ≤ R) (hκ : 0 < κ) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃β β' : ℝ⦄, |β| ≤ a → |β'| ≤ a →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, BridgeOpt k u β p x j → BridgeOpt k u β' p y m →
            ∀ z ∈ Icc 0 (u*k),
              |rampHeight (linePath p) x j z - rampHeight (linePath p) y m z| ≤ κ*√u := by
  obtain ⟨C,hC,hw⟩ := stable_ramp_whole hR (half_pos hq)
  obtain ⟨δ,hδ,hδ',hp⟩ := visit_precision hC hκ
  obtain ⟨_,_,hs⟩ := stable_signed hR (half_pos hq)
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨a,ha,ha'⟩ := ((hs (δ/R) (by positivity)).and self_mem_nhdsWithin).exists
  refine ⟨a,ha',?_⟩
  filter_upwards [hw,ha,Ioo_mem_nhdsGT one_pos] with u hw ha hu k hk hl hr
  have hu' := hu.1
  obtain ⟨E,hE,he⟩ := hw k hk hl hr (δ*u) (by positivity)
    ((mul_le_of_le_one_left hu'.le hδ').trans hu.2.le)
  obtain ⟨F,hF,hf⟩ := ha k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p h β β' hβ hβ' x y j m hx hy z hz
  have near {b w n} (hb : |b| ≤ a) (ho : BridgeOpt k u b p w n) :
      turnNear (latticeSites 0 u) 0 (u*k) (δ*u) (linePath p) w n := by
    have hbest := bestPath_bridgeField.mp ho.2.2
    refine (hf p (fun h' => h (Or.inr h')) hb (hbest.route ho.1 ho.2.1) hbest).2.mono ?_
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ δ/R)).trans_eq
        (div_mul_cancel₀ _ hR'.ne')) hu'.le)
  exact (he p (fun h' => h (Or.inl h')) (near hβ hx) (near hβ' hy) z hz).trans
    (hp u u hu' le_rfl).1

end OracleCount.GridCone
