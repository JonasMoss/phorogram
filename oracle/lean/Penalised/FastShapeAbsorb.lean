module
public import Penalised.FastShapePacking
import Mathlib.Tactic

/-! Absorb the noise in the tile-wise merge comparisons. The resulting
bound holds for an arbitrary chosen set of tiles. The expectation
version only needs an integrable upper bound for the selected count. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeAbsorb
open Set MeasureTheory ShapePairRate ShapePacking

def K (J : ℝ) := 12*J

variable {J L T R w u v : ℝ}

theorem K_pos (hJ : 1 ≤ J) : 0 < K J := by unfold K; linarith

/-- Common arithmetic for complete bins and for the enlargement by edge
bins. The packing charge R need not be small on the particular sample. -/
theorem absorb {m j y c z : ℝ}
    (hJ : 1 ≤ J) (hL : 100 ≤ L) (ht : T ≤ 101/100*L)
    (hr : 0 ≤ R) (hm : 0 ≤ m) (hj : 0 ≤ j)
    (hmerge : (98/100*L-1)*m ≤ 6/5*y + j*(J*L))
    (hnoise : y ≤ (m+j)*T/2 + R)
    (hc : c ≤ m+2*j) (hz : z ≤ (m+j)*T/2 + 2*j*T + R) :
    c + L⁻¹*z ≤ K J*(j + R/L) := by
  have hp : 0 < L := by linarith
  have h₁ := mul_le_mul_of_nonneg_left ht (add_nonneg hm hj)
  have h₂ := mul_le_mul_of_nonneg_left ht hj
  have h₃ := mul_le_mul_of_nonneg_left hL hm
  have h₄ := mul_le_mul_of_nonneg_right hJ (mul_nonneg hj hp.le)
  have h₅ := mul_le_mul_of_nonneg_right hJ hr
  have h₆ := mul_le_mul_of_nonneg_right hc hp.le
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, inv_mul_eq_div,div_mul_cancel₀ _ hp.ne',mul_assoc,
    add_mul,div_mul_cancel₀ _ hp.ne', K]
  linarith only [hmerge,hnoise,hz,h₁,h₂,h₃,h₄,h₅,h₆,hr,mul_nonneg hj hp.le]

variable {ι : Type*} {n : ℕ} {Q : Measure ℝ} {D : Bins} {X : Fin n → ℝ}
  {s : Finset ι} {p q : ι → ℝ}

/-- Only this input comes from the local merge comparison. -/
def TileBound (Q : Measure ℝ) (X : Fin n → ℝ) (D : Bins) (s : Finset ι)
    (p q : ι → ℝ) (J L : ℝ) : Prop :=
  ∀ i ∈ s, (98/100*L-1)*((insideBins D (p i) (q i)).card : ℝ) ≤
    6/5*(∑ e ∈ insideBins D (p i) (q i), score Q (Ico e.1 e.2) X ^ 2) + J*L

theorem tile_sum (hd : Valid w D)
    (hs : (s : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i)))
    (htile : TileBound Q X D s p q J L) :
    (98/100*L-1)*((complete D s p q).card : ℝ) ≤
      6/5*(∑ e ∈ complete D s p q, square Q X e) + s.card*(J*L) := by
  rw [sum_complete hd hs,card_complete hd hs,Nat.cast_sum]
  have hh := Finset.sum_le_sum htile
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hh
  simpa only [square,← Finset.mul_sum] using hh

theorem remainder_nonneg (hp : Packing Q w u T X R) : 0 ≤ R := by
  simpa using hp ∅ ∅ (by simp) (by simp [separated]) (by simp) (by simp)

theorem complete_bound (hd : Valid w D) (hJ : 1 ≤ J) (hL : 100 ≤ L) (ht : 0 ≤ T)
    (ht' : T ≤ 101/100*L) (hp : Packing Q w u T X R)
    (hs : (s : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i)))
    (hu : ∀ i ∈ s, q i - p i ≤ u) (htile : TileBound Q X D s p q J L) :
    ((complete D s p q).card : ℝ) + L⁻¹ * (∑ e ∈ complete D s p q, square Q X e) ≤
      K J * (s.card + R/L) := by
  have he := complete_noise hd ht hp hs hu
  exact absorb hJ hL ht' (remainder_nonneg hp) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (tile_sum hd hs htile) he (le_add_of_nonneg_right (by positivity))
    (he.trans (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl))

theorem meeting_bound (hd : Valid w D) (hJ : 1 ≤ J) (hL : 100 ≤ L) (ht : 0 ≤ T)
    (ht' : T ≤ 101/100*L) (hp : Packing Q w u T X R)
    (hs : (s : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i)))
    (hu : ∀ i ∈ s, q i - p i ≤ u) (hv : v ≤ u) (htile : TileBound Q X D s p q J L) :
    ((meeting D s p q).card : ℝ) + L⁻¹ * (∑ e ∈ shorts (meeting D s p q) v, square Q X e) ≤
      K J * (s.card + R/L) := by
  refine absorb hJ hL ht' (remainder_nonneg hp) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (tile_sum hd hs htile) (complete_noise hd ht hp hs hu) ?_ (shorts_noise hd ht hp hs hu hv)
  exact_mod_cast meeting_card hd s p q


section Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S : Ω → Finset ι} {A G Y : Ω → ℝ} {a g : ℝ}

/-- Transfer either deterministic estimate to expectation. A can be
the selected cardinal itself or any integrable upper envelope for it.
No independence is needed between the selection and the excess. -/
theorem expected (hJ : 1 ≤ J) (hL : 100 ≤ L)
    (ha : Integrable A μ) (hg : Integrable G μ)
    (hcard : ∀ᵐ ω ∂μ, ((S ω).card : ℝ) ≤ A ω)
    (hA : (∫ ω, A ω ∂μ) ≤ a) (hG : (∫ ω, G ω ∂μ) ≤ g)
    (hm : AEStronglyMeasurable Y μ)
    (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ K J * ((S ω).card + G ω/L)) :
    Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ K J * (a + g/L) := by
  have hk := K_pos hJ
  have hl : 0 < L := by linarith
  have hi : Integrable (fun ω => K J * (A ω + G ω/L)) μ :=
    (ha.add (hg.div_const L)).const_mul _
  have he : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ K J * (A ω + G ω/L) := by
    filter_upwards [hy,hcard] with ω hω hc
    rw [Real.norm_eq_abs,abs_of_nonneg hω.1]
    exact hω.2.trans (mul_le_mul_of_nonneg_left (add_le_add hc le_rfl) hk.le)
  have hi' := hi.mono' hm he
  refine ⟨hi',(integral_mono_ae hi' hi ?_).trans ?_⟩
  · filter_upwards [he] with ω hω
    exact (le_abs_self _).trans hω
  rw [integral_const_mul,integral_add ha (hg.div_const L),integral_div]
  exact mul_le_mul_of_nonneg_left (add_le_add hA (div_le_div_of_nonneg_right hG hl.le)) hk.le

/-- A common integrable envelope for both costs, simultaneously for
every valid partition satisfying the merge test. This also applies
when the partition itself is only defined on a good event. -/
theorem envelope {X : Ω → Fin n → ℝ}
    (hJ : 1 ≤ J) (hL : 100 ≤ L) (ht : 0 ≤ T) (ht' : T ≤ 101/100*L)
    (hv : v ≤ u) (ha : Integrable A μ) (hg : Integrable G μ)
    (hcard : ∀ᵐ ω ∂μ, ((S ω).card : ℝ) ≤ A ω)
    (hA : (∫ ω, A ω ∂μ) ≤ a) (hG : (∫ ω, G ω ∂μ) ≤ g)
    (hp : ∀ᵐ ω ∂μ, Packing Q w u T (X ω) (G ω))
    (hs : ∀ᵐ ω ∂μ, (S ω : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i)))
    (hu : ∀ᵐ ω ∂μ, ∀ i ∈ S ω, q i - p i ≤ u) :
    ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∫ ω, Z ω ∂μ) ≤ K J * (a + g/L) ∧
      ∀ᵐ ω ∂μ, 0 ≤ Z ω ∧ ∀ D, Valid w D → TileBound Q (X ω) D (S ω) p q J L →
        (((complete D (S ω) p q).card : ℝ) +
          L⁻¹ * (∑ e ∈ complete D (S ω) p q, square Q (X ω) e) ≤ Z ω) ∧
        (((meeting D (S ω) p q).card : ℝ) +
          L⁻¹ * (∑ e ∈ shorts (meeting D (S ω) p q) v, square Q (X ω) e) ≤ Z ω) := by
  have hk := K_pos hJ
  have hl : 0 < L := by linarith
  refine ⟨fun ω => K J * (A ω + G ω/L),(ha.add (hg.div_const L)).const_mul _,?_,?_⟩
  · rw [integral_const_mul,integral_add ha (hg.div_const L),integral_div]
    exact mul_le_mul_of_nonneg_left (add_le_add hA (div_le_div_of_nonneg_right hG hl.le)) hk.le
  filter_upwards [hcard,hp,hs,hu] with ω hc hpack hsep hwidth
  have h₁ := (Nat.cast_nonneg _).trans hc
  have h₂ := remainder_nonneg hpack
  have hx := mul_le_mul_of_nonneg_left (add_le_add hc (le_refl (G ω/L))) hk.le
  refine ⟨by positivity,fun D hD htile => ?_⟩
  exact ⟨(complete_bound hD hJ hL ht ht' hpack hsep hwidth htile).trans hx,
    (meeting_bound hD hJ hL ht ht' hpack hsep hwidth hv htile).trans hx⟩


/-- Charge a data-dependent choice to marginal tile exceptions. Enlarging
each by its measurable hull preserves the outer probability, so even the
exception sets do not need a joint measurability assumption. -/
theorem card_envelope [IsFiniteMeasure μ] (s : Finset ι) (F : ι → Set Ω)
    (hs : ∀ᵐ ω ∂μ, S ω ⊆ s ∧ ∀ i ∈ S ω, ω ∈ F i) :
    ∃ A : Ω → ℝ, Integrable A μ ∧ (∀ᵐ ω ∂μ, ((S ω).card : ℝ) ≤ A ω) ∧
      (∫ ω, A ω ∂μ) = ∑ i ∈ s, μ.real (F i) := by
  classical
  let c := fun i => (toMeasurable μ (F i)).indicator (1 : Ω → ℝ)
  have hi (i : ι) (_ : i ∈ s) : Integrable (c i) μ :=
    (integrable_const (1:ℝ)).indicator (measurableSet_toMeasurable ..)
  refine ⟨fun ω => ∑ i ∈ s, c i ω,integrable_finsetSum s hi,?_,?_⟩
  · filter_upwards [hs] with ω hω
    calc
      ((S ω).card : ℝ) = ∑ i ∈ S ω, c i ω := by
        rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun i h =>
          Set.indicator_of_mem (subset_toMeasurable μ _ (hω.2 i h)) (1 : Ω → ℝ))]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hω.1
        (fun i _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [integral_finsetSum s hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold c
  rw [integral_indicator_one (measurableSet_toMeasurable ..),measureReal_def,measure_toMeasurable]
  rfl

/-- A convenient expectation bound for selected exceptional tiles. The
probability margin and the global integrated excess are charged once. -/
theorem expected_exceptions [IsFiniteMeasure μ] (hJ : 1 ≤ J) (hL : 100 ≤ L)
    (s : Finset ι) (F : ι → Set Ω) (hs : ∀ᵐ ω ∂μ, S ω ⊆ s ∧ ∀ i ∈ S ω, ω ∈ F i)
    (hg : Integrable G μ) (hG : (∫ ω, G ω ∂μ) ≤ g) (hm : AEStronglyMeasurable Y μ)
    (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ K J * ((S ω).card + G ω/L)) :
    Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ K J * ((∑ i ∈ s, μ.real (F i)) + g/L) := by
  obtain ⟨_,ha,hc,he⟩ := card_envelope s F hs
  exact expected hJ hL ha hg hc he.le hG hm hy

end Expectation

end OracleCount.Penalised.Extreme.Fast.ShapeAbsorb
