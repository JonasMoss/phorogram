module
public import GridCounts.StableVisitTubeWindow
public import GridCounts.StableVisitMove
import Mathlib.Tactic

/-! # A pointwise density estimate for changing strips

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Request any fixed number of site changes after the count threshold
is fixed. This pointwise bound does not assert that changing the
heights preserves the event used to select the two endpoint pairs.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitMoveBound (k : ℕ) (u b : ℝ) (P r : ℕ) (W : ℝ → ℝ) (D J H δ : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  ∀ (v : Fin k → ℝ) (z : ℕ → ℝ) (I : Finset ℕ), (I.card:ℝ) ≤ J →
    (∀ n ∉ I, z n = 0) → (∀ l ∈ visitTouched k I, |v l| ≤ H*√u) →
    (∀ n ∈ I, ∃ a c f g : ℕ, visitSpan b P r i x j a c ∧ visitSpan b P r i y m f g ∧
      ∃ s t : ℝ, (u*n,s) ∈ visitTube W D (x a) (x c) ∧
        (u*n,t) ∈ visitTube W D (y f) (y g) ∧ |z n| ≤ |t-s|) →
    normalDensity 0 (fun _ => u.toNNReal) v ≤
      exp δ * normalDensity 0 (fun _ => u.toNNReal) (visitMove v z)

theorem visitNearby.density {k P r j m i : ℕ} {u b D J H δ κ : ℝ} {W : ℝ → ℝ}
    {x y : ℕ → ℝ} (hn : visitNearby b P r W D (κ*√u) x j y m i)
    (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H) (hd : 4*J*κ*(H+κ) ≤ δ) :
    visitMoveBound k u b P r W D J H δ x j y m i := by
  intro v z I hI hzero hv hp
  refine (visit_move_density hu hκ.le hH.le v z hI hzero ?_ hv).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hd) (normalDensity_nonneg _ _ _))
  intro n hn'
  obtain ⟨a,c,f,g,h₁,h₂,s,t,hs,ht,hz⟩ := hp n hn'
  exact hz.trans (hn h₁ h₂ hs ht)

theorem stable_visit_density {R Q ε q : ℝ} (hR : 1 ≤ R) (hQ : 0 < Q)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ J > (0:ℝ), ∀ H > (0:ℝ), ∀ δ > (0:ℝ),
    ∃ a > (0:ℝ), K*a ≤ Q^3 ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
        1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃β : ℝ⦄, |β| ≤ a → ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
            BridgeOpt k u 0 p x j → BridgeOpt k u β p y m →
            ∀ b > (0:ℝ), ∀ P : ℕ, P*b*t^2 ≤ Q → ∀ r < P,
              (∀ I : Finset ℕ, visitApartError b P r (linePath p) (Q/t^2) K x j y m I ≤ ε*t) ∧
              ∀ i : ℕ, visitWeight b P r x j y m i ≤ K →
                visitMoveBound k u b P r (linePath p) (Q/t^2) J H δ x j y m i := by
  obtain ⟨K,hK,h⟩ := stable_visit_tubes hR hQ hε hq
  refine ⟨K,hK,?_⟩
  intro J hJ H hH δ hδ
  let κ := min 1 (δ/(4*J*(H+1)))
  have hκ : 0 < κ := by unfold κ; positivity
  have hd : 4*J*κ*(H+κ) ≤ δ := by
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left _ _))
      (by positivity : 0 ≤ 4*J*κ)).trans ?_
    rw [mul_right_comm]
    exact (le_div_iff₀' (by positivity : 0 < 4*J*(H+1))).mp (min_le_right _ _)
  obtain ⟨a,ha,hb,hm⟩ := h κ hκ
  refine ⟨a,ha,hb,?_⟩
  filter_upwards [hm,self_mem_nhdsWithin] with u hm hu k hk hl hr t
  change 0 < u at hu
  obtain ⟨E,hE,he⟩ := hm k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp β hβ x y j m hx hy b hb P hP r hr
  obtain ⟨h₁,h₂⟩ := he p hp hβ hx hy b hb P hP r hr
  exact ⟨h₁,fun i hi => (h₂ i hi).density hu hκ hH hd⟩

end OracleCount.GridCone
