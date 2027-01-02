module
public import GridCounts.StableVisitPairMesh
public import GridCounts.StableVisitFar
import Mathlib.Tactic

/-! # Time localization of visits after changing the sample

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The exceptional set works for all ordered pairs outside it. The
allowed change of increments can be specified after the radius.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


/-- The price and the polygon belong to the destination sample. The
tested starts need only be near optimal on the source sample. -/
def visitPairFarAt (u L v r s δ W G : ℝ) (p w : Path × Path) : Prop :=
  visitIncrementClose u L s p w →
  ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 L δ (linePath p) y m →
  ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 L x j →
    BestPath (latticeSites 0 u) (fee (linePath w) id v) x j →
  ∀ I : Finset ℕ, I ⊆ range m →
    (∀ i ∈ I, ∀ l ≤ j, 3*r < |y i-x l|) →
    (∀ i ∈ I, |rampHeight (linePath w) x j (y i) - linePath w (y i)| ≤ W) →
    (I.card:ℝ) ≤ G

theorem stable_visit_pair_far {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ B > (0:ℝ), ∃ a > (0:ℝ), ∃ δ > (0:ℝ), ∃ τ > (0:ℝ), ∃ d > (0:ℝ),
    ∀ F > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ β : ℝ, |β| ≤ a →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        (∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) y m →
          (m:ℝ) - bridgeClip t d y m ≤ ε/2*L*t) ∧
        ∀ w ∉ E, visitPairFarAt u (u*k) (linePrice u β) (B/t^2) (F*√u)
          (δ*L*u) (τ*√u) (ε*L*t) p w := by
  obtain ⟨d,hd,g,hg,hclip⟩ := stable_bridge_clip hR (half_pos hε) (half_pos hq)
  obtain ⟨H,hH,h⟩ := stable_visit_pair_mesh hR (half_pos hq)
  obtain ⟨T,hT,hT',he⟩ := (eventually_ge_atTop (1:ℝ) |>.and
    ((eventually_ge_atTop ((1+2/d)*H/(ε/2))).and h)).exists
  obtain ⟨a,ha,τ,hτ,hf⟩ := he
  have ht₀ := zero_lt_one.trans_le hT
  have hR' := zero_lt_one.trans_le hR
  let c := min g (1/R)
  refine ⟨2*T^6,by positivity,a,ha,c,by unfold c; positivity,τ,hτ,d,hd,?_⟩
  intro F hF
  filter_upwards [hf F hF,hclip,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    self_mem_nhdsWithin] with u hf hclip hu' hu k hk hl hr β hβ t L
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  let D := (⌈(T^6/t^2)/u⌉₊ : ℝ)*u
  obtain ⟨h₁,h₂,E,hE,he⟩ := hf k hk hl hr β hβ
  have hD : 0 < D := lt_of_lt_of_le (by positivity : 0 < T^6/t^2) h₁
  obtain ⟨F,hF,hf⟩ := hclip k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves q)),?_⟩
  intro p hp
  have hclip' {y m} (hy : turnNear (latticeSites 0 u) 0 (u*k) (c*L*u) (linePath p) y m) :
      (m:ℝ) - bridgeClip t d y m ≤ ε/2*L*t :=
    (le_abs_self _).trans (hf p (fun h => hp (.inr h)) (hy.mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (zero_le_one.trans hl)) hu.le)) d hd le_rfl)
  refine ⟨fun _ _ hy => hclip' hy,?_⟩
  intro w hw hshift y m hy x j hx hbest I hi hfar hheight
  have hnear : c*L*u ≤ 1/4 :=
    (mul_le_of_le_one_left hu.le ((mul_le_mul (min_le_right g (1/R)) hr (zero_le_one.trans hl)
      (by positivity)).trans_eq (div_mul_cancel₀ _ hR'.ne'))).trans hu'
  have hb := he p (fun h => hp (.inl h)) w (fun h => hw (.inl h)) hshift (hy.mono hnear)
    hx hbest I hi (fun i hh r hr => lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (h₂.trans_eq (mul_div_assoc _ _ _).symm) (by norm_num)) (hfar i hh r hr)) hheight
  refine (hy.1.visit_pack_of_cells t hD hd hi
    (fun i h => mem_image_of_mem (fun n => ⌊y n/D⌋₊) h)).trans
    ((add_le_add (hclip' hy) ((mul_le_mul_of_nonneg_left hb (by positivity)).trans
        (visit_credit_rate hd hH hT ht (half_pos hε) hT' h₁ h₂))).trans ?_)
  change ε/2*L*t + ε/2*t ≤ ε*L*t
  nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ ε*t by positivity)]

end OracleCount.GridCone
