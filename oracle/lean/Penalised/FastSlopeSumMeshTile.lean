module
public import Penalised.FastSlopeSumMesh
public import Penalised.FastSlopeSumSelectorCount
import Mathlib.Tactic

/-! Apply the surcharge mesh to the empirical local selectors. See
oracle/notes/response-pressure.md, Integration and the remaining long-only
target. The upper endpoint is L in the doubled score units. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumMeshTile
open Real Set Filter Topology MeasureTheory SlopeSumSelector SlopeSumMesh SlopeSumFit

variable {n k : ℕ} {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
  {f : ℝ → ℝ} {α γ K v C c ε L h w p y D : ℝ}

/-- Left and right secants come directly from the two selectors. -/
theorem counts (hv : Site n k f α γ w h L p v y) (h₀ : Site n k f α γ w h L p 0 y)
    (hk : 0 ≤ K) {F G : ℝ → (Fin n → ℝ) → Bins}
    (hF : ∀ q, Pick ν f α γ w h L K p v q y 1 (F q))
    (hG : ∀ q, Pick ν f α γ w h L K p 0 q y 1 (G q))
    (hu : ∀ q ∈ Icc 0 L, SlopeSumSelector.rate ν h L (F q) ≤ C*exp (-c*q)*D/L + C/L^3) :
    Counts (pressure ν f α γ w h L K p v y) (pressure ν f α γ w h L K p 0 y)
      (fun q => SlopeSumSelector.rate ν h L (F q)) (fun q => SlopeSumSelector.rate ν h L (G q)) L D 1 C c := by
  constructor
  · exact fun a b _ _ _ => (hF a).unit hv hk b
  · intro a b _ _ _
    linarith only [(hG b).unit h₀ hk a]
  · intro q hq
    rw [one_mul] at hq
    exact ⟨SlopeSumSelector.rate_nonneg ..,hu q hq⟩
  exact fun _ _ => SlopeSumSelector.rate_nonneg ..

theorem tests (hC : 0 < C) (hc : 0 < c) (he : 0 < ε) :
    ∃ d > (0:ℝ), ∃ m : ℕ, ∃ η > (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {n k : ℕ} {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
      {f : ℝ → ℝ} {α γ w h K p v y D : ℝ},
    1 ≤ D → 0 ≤ K → Site n k f α γ w h L p v y → Site n k f α γ w h L p 0 y →
    (∀ q ∈ Icc 0 L, ∀ F, Pick ν f α γ w h L K p v q y 1 F →
      SlopeSumSelector.rate ν h L F ≤ C*exp (-c*q)*D/L + C/L^3) →
    (∀ j ∈ Finset.range m, ∀ F G,
      Pick ν f α γ w h L K p v ((j+1:ℕ)*d) y 1 F →
      Pick ν f α γ w h L K p 0 ((j+1:ℕ)*d) y 1 G →
      L*(SlopeSumSelector.rate ν h L F - SlopeSumSelector.rate ν h L G) ≤ η*D) →
    L * ((pressure ν f α γ w h L K p v y 0 - pressure ν f α γ w h L K p v y L) -
      (pressure ν f α γ w h L K p 0 y 0 - pressure ν f α γ w h L K p 0 y L)) ≤ ε*D := by
  obtain ⟨d,hd,m,η,hη,ht⟩ := SlopeSumMesh.tests zero_lt_one hC hc he
  refine ⟨d,hd,m,η,hη,?_⟩
  filter_upwards [ht] with L hl n k ν hν f α γ w h K p v y D hD hk hv h₀ hu hm
  choose F hF using fun q => selector (μ := ν) hv hk q zero_lt_one
  choose G hG using fun q => selector (μ := ν) h₀ hk q zero_lt_one
  have h := hl hD (counts hv h₀ hk hF hG (fun q hq => hu q hq _ (hF q)))
    (fun j hj => hm j hj _ _ (hF _) (hG _))
  rw [one_mul] at h
  exact h

/-- Integrate only in the surcharge argument. The resulting bound is
uniform in every tile specified by the predicate ok. -/
theorem uniform {ι : Type*} {ok : ℕ → ι → Prop} {x : ℕ → ι → ℝ}
    {N : ℕ → ℕ} {μ : (i : ℕ) → Measure (Fin (N i) → ℝ)} [∀ i, IsProbabilityMeasure (μ i)]
    {A W V D Z : ℕ → ℝ} (hL : Tendsto V atTop atTop) (hD : ∀ᶠ i in atTop, 1 ≤ D i)
    (hk : 0 ≤ K) (hC : 0 < C) (hc : 0 < c)
    (hs : ∀ᶠ i in atTop, ∀ t, ok i t → ∃ k,
      Site (N i) k f α γ (A i) (W i) (V i) (Z i) v (x i t) ∧
      Site (N i) k f α γ (A i) (W i) (V i) (Z i) 0 (x i t))
    (hu : ∀ᶠ i in atTop, ∀ t, ok i t → ∀ q ∈ Icc 0 (V i), ∀ F,
      Pick (μ i) f α γ (A i) (W i) (V i) K (Z i) v q (x i t) 1 F →
      SlopeSumSelector.rate (μ i) (W i) (V i) F ≤ C*exp (-c*q)*D i/V i + C/(V i)^3)
    (hm : ∀ q > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ i in atTop, ∀ t, ok i t → ∀ F G,
      Pick (μ i) f α γ (A i) (W i) (V i) K (Z i) v q (x i t) 1 F →
      Pick (μ i) f α γ (A i) (W i) (V i) K (Z i) 0 q (x i t) 1 G →
      V i*(SlopeSumSelector.rate (μ i) (W i) (V i) F -
        SlopeSumSelector.rate (μ i) (W i) (V i) G) ≤ η*D i)
    (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t, ok i t →
      V i * ((pressure (μ i) f α γ (A i) (W i) (V i) K (Z i) v (x i t) 0 -
        pressure (μ i) f α γ (A i) (W i) (V i) K (Z i) v (x i t) (V i)) -
       (pressure (μ i) f α γ (A i) (W i) (V i) K (Z i) 0 (x i t) 0 -
        pressure (μ i) f α γ (A i) (W i) (V i) K (Z i) 0 (x i t) (V i))) ≤ ε*D i := by
  obtain ⟨d,hd,m,η,hη,ht⟩ := SlopeSumMeshTile.tests hC hc he
  have hm' := (eventually_all_finset (Finset.range m)).mpr fun j _ =>
    hm ((j+1:ℕ)*d) (by positivity) η hη
  filter_upwards [hD,hL.eventually ht,hs,hu,hm'] with i hi ht' hs' hu' hmatch t hok
  obtain ⟨k,hv,h₀⟩ := hs' t hok
  exact ht' hi hk hv h₀ (hu' t hok) (fun j hj => hmatch j hj t hok)

end OracleCount.Penalised.Extreme.Fast.SlopeSumMeshTile
