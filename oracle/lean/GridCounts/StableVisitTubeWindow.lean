module
public import GridCounts.StableVisitApartWindow
public import GridCounts.StableVisitTubeClose
public import GridCounts.StableVisitClose
public import GridCounts.StableVisitStripScale
public import GridCounts.StableVisitDensity
import Mathlib.Tactic

/-! # Disjoint candidate strips within a fraction of a Gaussian step

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the required fraction first. Every height in one strip is then
close to every height in the other strip at the same time. Selection
of the endpoints is allowed in this geometric statement.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitNearby (b : ℝ) (P r : ℕ) (W : ℝ → ℝ) (D ρ : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  ∀ ⦃a c f g : ℕ⦄, visitSpan b P r i x j a c → visitSpan b P r i y m f g →
    ∀ ⦃s z w : ℝ⦄, (s,z) ∈ visitTube W D (x a) (x c) →
      (s,w) ∈ visitTube W D (y f) (y g) → |w-z| ≤ ρ

theorem stable_visit_tubes {R Q ε q : ℝ} (hR : 1 ≤ R) (hQ : 0 < Q)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ κ > (0:ℝ), ∃ a > (0:ℝ), K*a ≤ Q^3 ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
        1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃β : ℝ⦄, |β| ≤ a → ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
            BridgeOpt k u 0 p x j → BridgeOpt k u β p y m →
            ∀ b > (0:ℝ), ∀ P : ℕ, P*b*t^2 ≤ Q → ∀ r < P,
              (∀ I : Finset ℕ, visitApartError b P r (linePath p) (Q/t^2) K x j y m I ≤ ε*t) ∧
              ∀ i : ℕ, visitWeight b P r x j y m i ≤ K →
                visitNearby b P r (linePath p) (Q/t^2) (κ*√u) x j y m i := by
  obtain ⟨K,hK,a,ha,hKa,hsep⟩ := stable_visit_apart hR hQ hε (half_pos hq)
  refine ⟨K,hK,?_⟩
  intro κ hκ
  obtain ⟨g,hg,hclose⟩ := stable_visit_close hR (half_pos hκ) (half_pos hq)
  refine ⟨min a g,lt_min ha hg,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le).trans hKa,?_⟩
  filter_upwards [hsep,hclose,visit_strip_scale (Q:=Q) (half_pos hκ),self_mem_nhdsWithin]
    with u hsep hclose hscale hu k hk hl hr t
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := hsep k hk hl hr
  obtain ⟨F,hF,hf⟩ := hclose k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp β hβ x y j m hx hy b hb P hP r hr
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hβ
  refine ⟨he p (fun h => hp (.inl h)) h₁ hx hy b hb P hP r hr,?_⟩
  intro i hi a c f g hs hs' s z w hz hw
  have ox := bestPath_bridgeField.mp hx.2.2
  have oy := bestPath_bridgeField.mp hy.2.2
  have rx := ox.route hx.1 hx.2.1
  have ry := oy.route hy.1 hy.2.1
  have hd := (le_div_iff₀ (sq_pos_of_pos ht)).mpr hP
  have hv := visit_tube_price hu ht rfl hK (h₁.trans ((le_div_iff₀' hK).mpr hKa))
  have h₃ : visitLoad b P r x j i ≤ K :=
    (le_add_of_nonneg_right (show 0 ≤ visitLoad b P r y m i from Nat.cast_nonneg _)).trans hi
  have h₄ : visitLoad b P r y m i ≤ K :=
    (le_add_of_nonneg_left (show 0 ≤ visitLoad b P r x j i from Nat.cast_nonneg _)).trans hi
  have h₅ : K*|linePrice u 0| ≤ (Q/t^2)^3 := by simp [linePrice]; positivity
  obtain ⟨ht',hz'⟩ := rx.visit_tube_close ox hb (Nat.zero_lt_of_lt hr) hd h₅ h₃ hs hz
  have hw' := (ry.visit_tube_close oy hb (Nat.zero_lt_of_lt hr) hd hv h₄ hs' hw).2
  have hgap := hf p (fun h => hp (.inr h)) (β:=0) (by simpa using hg.le) h₂ hx hy s ht'
  rw [abs_le]
  constructor <;> linarith only [hscale,abs_le.mp hgap,abs_le.mp hz',abs_le.mp hw']

end OracleCount.GridCone
