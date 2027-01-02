module
public import Penalised.FastSlopeSumMesh
public import Penalised.FastSlopeSumSelectorCount
import Mathlib.Tactic

/-! Apply the surcharge mesh to the empirical local selectors. See
oracle/notes/response-pressure.md, Integration and the remaining long-only
target. The upper endpoint is L in the doubled score units. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumMeshTrim
open Real Set Filter Topology MeasureTheory SlopeSumSelector SlopeSumMesh SlopeSumFit

variable {n k : ℕ} {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
  {f : ℝ → ℝ} {α γ K v C c ε L h w p y D : ℝ}

/-- All terms use the original population normalisation. No division by
the probability of the retained set occurs. -/
def trimmed (μ : Measure (Fin n → ℝ)) (E : Set (Fin n → ℝ)) (h L : ℝ)
    (F : (Fin n → ℝ) → Bins) := (∫ Y in E, number h L (F Y) ∂μ) / L^4

def pressure (μ : Measure (Fin n → ℝ)) (E : Set (Fin n → ℝ)) (f : ℝ → ℝ)
    (α γ w h L K p v y q : ℝ) :=
  (∫ Y in E, SlopeSumOffer.value f α γ w h L K p v q y Y ∂μ) / SlopeSumBounds.tileWidth h L

theorem trimmed_nonneg (μ : Measure (Fin n → ℝ)) (E : Set (Fin n → ℝ)) (h L : ℝ)
    (F : (Fin n → ℝ) → Bins) : 0 ≤ trimmed μ E h L F :=
  SlopeSumSelector.rate_nonneg (μ.restrict E) h L F

theorem full (μ : Measure (Fin n → ℝ)) (f : ℝ → ℝ) (α γ w h L K p v y q : ℝ)
    (F : (Fin n → ℝ) → Bins) :
    trimmed μ univ h L F = SlopeSumSelector.rate μ h L F ∧
    pressure μ Set.univ f α γ w h L K p v y q =
      SlopeSumSelector.pressure μ f α γ w h L K p v y q := by
  simp only [trimmed,pressure,SlopeSumSelector.rate,SlopeSumSelector.pressure,Measure.restrict_univ,
    and_self]

/-- The same selector, chosen for the full sample law, supplies a secant
on any retained set with no increase of the one-unit slack. -/
theorem unit {q : ℝ} {F : (Fin n → ℝ) → Bins} (E : Set (Fin n → ℝ))
    (r : Pick ν f α γ w h L K p v q y 1 F)
    (J : Site n k f α γ w h L p v y) (hk : 0 ≤ K) (q' : ℝ) :
    pressure ν E f α γ w h L K p v y q - pressure ν E f α γ w h L K p v y q' ≤
      (q'-q)*trimmed ν E h L F + 1/L^4 := by
  have hh := J.safe.small.1
  have hl : 0 < L := by linarith [J.safe.level]
  have hi := SlopeSumOffer.integrable (ν := ν.restrict E) J hk q
  have hi' := SlopeSumOffer.integrable (ν := ν.restrict E) J hk q'
  have hc := (r.count_integrable J).integrableOn (s := E)
  have hcc := hc.const_mul ((q'-q)*h)
  have him := integral_mono_ae (hi.sub hi') (hcc.add (integrable_const (h*1)))
    (ae_restrict_of_ae (r.near.mono fun Y hy => SlopeSumSelector.point J hk hy q'))
  rw [integral_sub' hi hi',integral_add' hcc (integrable_const _),
    integral_const_mul,setIntegral_const,smul_eq_mul] at him
  have hle := mul_le_of_le_one_left (by positivity : 0 ≤ h*1)
    (measureReal_le_one (μ := ν) (s := E))
  unfold pressure trimmed SlopeSumBounds.tileWidth
  rw [← sub_div]
  exact (div_le_div_of_nonneg_right (him.trans (add_le_add le_rfl hle))
    (by positivity)).trans_eq (by field_simp)

/-- Left and right secants come directly from the two selectors. -/
theorem counts {E : Set (Fin n → ℝ)}
    (hv : Site n k f α γ w h L p v y) (h₀ : Site n k f α γ w h L p 0 y)
    (hk : 0 ≤ K) {F G : ℝ → (Fin n → ℝ) → Bins}
    (hF : ∀ q, Pick ν f α γ w h L K p v q y 1 (F q))
    (hG : ∀ q, Pick ν f α γ w h L K p 0 q y 1 (G q))
    (hu : ∀ q ∈ Icc 0 L, trimmed ν E h L (F q) ≤ C*exp (-c*q)*D/L + C/L^3) :
    Counts (pressure ν E f α γ w h L K p v y) (pressure ν E f α γ w h L K p 0 y)
      (fun q => trimmed ν E h L (F q)) (fun q => trimmed ν E h L (G q)) L D 1 C c := by
  constructor
  · exact fun a b _ _ _ => unit E (hF a) hv hk b
  · intro a b _ _ _
    linarith only [unit E (hG b) h₀ hk a]
  · intro q hq
    rw [one_mul] at hq
    exact ⟨trimmed_nonneg ..,hu q hq⟩
  exact fun _ _ => trimmed_nonneg ..

theorem tests (hC : 0 < C) (hc : 0 < c) (he : 0 < ε) :
    ∃ d > (0:ℝ), ∃ m : ℕ, ∃ η > (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {n k : ℕ} {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
      {E : Set (Fin n → ℝ)} {f : ℝ → ℝ} {α γ w h K p v y D : ℝ},
    1 ≤ D → 0 ≤ K → Site n k f α γ w h L p v y → Site n k f α γ w h L p 0 y →
    (∀ q ∈ Icc 0 L, ∀ F, Pick ν f α γ w h L K p v q y 1 F →
      trimmed ν E h L F ≤ C*exp (-c*q)*D/L + C/L^3) →
    (∀ j ∈ Finset.range m, ∀ F G,
      Pick ν f α γ w h L K p v ((j+1:ℕ)*d) y 1 F →
      Pick ν f α γ w h L K p 0 ((j+1:ℕ)*d) y 1 G →
      L*(trimmed ν E h L F - trimmed ν E h L G) ≤ η*D) →
    L * ((pressure ν E f α γ w h L K p v y 0 - pressure ν E f α γ w h L K p v y L) -
      (pressure ν E f α γ w h L K p 0 y 0 - pressure ν E f α γ w h L K p 0 y L)) ≤ ε*D := by
  obtain ⟨d,hd,m,η,hη,ht⟩ := SlopeSumMesh.tests zero_lt_one hC hc he
  refine ⟨d,hd,m,η,hη,?_⟩
  filter_upwards [ht] with L hl n k ν hν E f α γ w h K p v y D hD hk hv h₀ hu hm
  choose F hF using fun q => selector (μ := ν) hv hk q zero_lt_one
  choose G hG using fun q => selector (μ := ν) h₀ hk q zero_lt_one
  have h := hl hD (counts (E := E) hv h₀ hk hF hG (fun q hq => hu q hq _ (hF q)))
    (fun j hj => hm j hj _ _ (hF _) (hG _))
  rw [one_mul] at h
  exact h

/-- Integrate only in the surcharge argument. The resulting bound is
uniform in every tile specified by the predicate ok. -/
theorem uniform {ι : Type*} {ok : ℕ → ι → Prop} {x : ℕ → ι → ℝ}
    {N : ℕ → ℕ} {μ : (i : ℕ) → Measure (Fin (N i) → ℝ)} [∀ i, IsProbabilityMeasure (μ i)]
    {E : (i : ℕ) → ι → Set (Fin (N i) → ℝ)} {A W V D Z : ℕ → ℝ}
    (hL : Tendsto V atTop atTop) (hD : ∀ᶠ i in atTop, 1 ≤ D i)
    (hk : 0 ≤ K) (hC : 0 < C) (hc : 0 < c)
    (hs : ∀ᶠ i in atTop, ∀ t, ok i t → ∃ k,
      Site (N i) k f α γ (A i) (W i) (V i) (Z i) v (x i t) ∧
      Site (N i) k f α γ (A i) (W i) (V i) (Z i) 0 (x i t))
    (hu : ∀ᶠ i in atTop, ∀ t, ok i t → ∀ q ∈ Icc 0 (V i), ∀ F,
      Pick (μ i) f α γ (A i) (W i) (V i) K (Z i) v q (x i t) 1 F →
      trimmed (μ i) (E i t) (W i) (V i) F ≤ C*exp (-c*q)*D i/V i + C/(V i)^3)
    (hm : ∀ q > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ i in atTop, ∀ t, ok i t → ∀ F G,
      Pick (μ i) f α γ (A i) (W i) (V i) K (Z i) v q (x i t) 1 F →
      Pick (μ i) f α γ (A i) (W i) (V i) K (Z i) 0 q (x i t) 1 G →
      V i*(trimmed (μ i) (E i t) (W i) (V i) F -
        trimmed (μ i) (E i t) (W i) (V i) G) ≤ η*D i)
    (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t, ok i t →
      V i * ((pressure (μ i) (E i t) f α γ (A i) (W i) (V i) K (Z i) v (x i t) 0 -
        pressure (μ i) (E i t) f α γ (A i) (W i) (V i) K (Z i) v (x i t) (V i)) -
       (pressure (μ i) (E i t) f α γ (A i) (W i) (V i) K (Z i) 0 (x i t) 0 -
        pressure (μ i) (E i t) f α γ (A i) (W i) (V i) K (Z i) 0 (x i t) (V i))) ≤ ε*D i := by
  obtain ⟨d,hd,m,η,hη,ht⟩ := SlopeSumMeshTrim.tests hC hc he
  have hm' := (eventually_all_finset (Finset.range m)).mpr fun j _ =>
    hm ((j+1:ℕ)*d) (by positivity) η hη
  filter_upwards [hD,hL.eventually ht,hs,hu,hm'] with i hi ht' hs' hu' hmatch t hok
  obtain ⟨k,hv,h₀⟩ := hs' t hok
  exact ht' (E := E i t) hi hk hv h₀ (hu' t hok) (fun j hj => hmatch j hj t hok)

end OracleCount.Penalised.Extreme.Fast.SlopeSumMeshTrim
