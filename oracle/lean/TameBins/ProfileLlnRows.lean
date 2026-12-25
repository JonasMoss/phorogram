module

public import TameBins.ProfileLlnZone
public import TameBins.ProfileLlnSum
import Mathlib.Tactic

/-!
# The law of large numbers: the events of a sample

What the stretches of a sample look like, off an event with a small probability. The part inside of
the stretches is compared with independent stretches, the rest is a union bound.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open OracleCount
open Greedy (gapLaw points time)
open TameBins.Sparse (num)
open TameBins.Sparse.Prob (Spread pts)

variable {n : ℕ} {ν : Measure ℝ} {Y : ℝ}

/-- Events of the stretches are at most `C` times as likely as for independent stretches. -/
theorem to_rows : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (Y : ℝ)
    (m L : ℕ), Spread ν n Y → 0 < m → 0 < L → ((m * L : ℕ) : ℝ) < Y → ((m * L : ℕ) : ℝ) ≤ n / 2 →
    ∀ Q : (Fin m → Set ℝ) → Prop,
    (sampleLaw n ν).real {Z | Q fun i => seen (pts Y Z) ((i * L : ℕ) : ℝ) L} ≤
      C * (rows m).real {v | Q fun i => part L (v i)} := by
  obtain ⟨C, hC, H⟩ := Sparse.Prob.sample_le
  refine ⟨C.toReal + 1, by positivity, fun n ν _ Y m L h hm hL h1 h2 Q => ?_⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hr : (((m * L : ℕ) : ℝ≥0) : ℝ) = ((m * L : ℕ) : ℝ) := NNReal.coe_natCast _
  let p (Ξ : Set ℝ) : Prop := Q fun i => (· - (i : ℕ) * (L : ℝ)) ''
    (Ξ ∩ Ioc ((i : ℕ) * L : ℝ) (((i : ℕ) + 1) * L))
  have h3 := H n ν Y ((m * L : ℕ) : ℝ≥0) h (by exact_mod_cast Nat.mul_pos hm hL)
    (by rw [hr]; exact h1) (by rw [hr]; exact h2) p
  have hsub : ∀ i : Fin m, Ioc ((i : ℕ) * L : ℝ) (((i : ℕ) + 1) * L) ⊆ Ioc 0 ((m * L : ℕ) : ℝ) :=
    fun i x hx => by
      have h4 : ((((i : ℕ) + 1) * L : ℕ) : ℝ) ≤ ((m * L : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right L i.2
      push_cast at h4 ⊢
      exact ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans h4⟩
  have e1 : ∀ Ξ : Set ℝ, (fun i : Fin m => (· - (i : ℕ) * (L : ℝ)) '' (Ξ ∩ Ioc 0 ((m * L : ℕ) : ℝ) ∩
      Ioc ((i : ℕ) * L : ℝ) (((i : ℕ) + 1) * L))) = fun i : Fin m => (· - (i : ℕ) * (L : ℝ)) ''
        (Ξ ∩ Ioc ((i : ℕ) * L : ℝ) (((i : ℕ) + 1) * L)) := fun Ξ => by
    funext i
    rw [inter_assoc, inter_eq_right.2 (hsub i)]
  have e2 : ∀ Ξ : Set ℝ, (fun i : Fin m => seen Ξ (((i : ℕ) * L : ℕ) : ℝ) L) =
      fun i : Fin m => (· - (i : ℕ) * (L : ℝ)) ''
        (Ξ ∩ Ioc ((i : ℕ) * L : ℝ) (((i : ℕ) + 1) * L)) := fun Ξ => by
    funext i
    rw [seen, show (((i : ℕ) * L : ℕ) : ℝ) = (i : ℕ) * (L : ℝ) by push_cast; ring,
      show (i : ℕ) * (L : ℝ) + L = ((i : ℕ) + 1) * L by ring]
  simp only [hr, p, e1] at h3
  have h5 := stretch_goal L hL' m Q
  have h6 : sampleLaw n ν {Z | Q fun i => seen (pts Y Z) ((i * L : ℕ) : ℝ) L} ≤
      C * rows m {v | Q fun i => part L (v i)} := by
    simp only [e2]
    exact h3.trans (mul_le_mul_right h5 C)
  have h7 := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (measure_ne_top _ _)) h6
  rw [ENNReal.toReal_mul] at h7
  refine h7.trans (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg)

/-! ### The part inside of the stretches -/

variable {G H K W q k i₀ i₁ : ℕ} {κ K₂ θ η δ : ℝ} {lam : ℕ → ℝ}

/-- The numbers of the stretches as elements of `Fin i₁`. -/
def late (i₀ i₁ : ℕ) : Finset (Fin i₁) := Finset.univ.filter fun i => i₀ ≤ (i : ℕ)

theorem late_map (i₀ i₁ : ℕ) : (late i₀ i₁).map Fin.valEmbedding = Finset.Ico i₀ i₁ := by
  ext j
  simp only [late, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
  exact ⟨fun ⟨i, h, e⟩ => e ▸ ⟨h, i.2⟩, fun h => ⟨⟨j, h.2⟩, h.1, rfl⟩⟩

theorem ncard_seen {Ξ : Set ℝ} (L i : ℕ) :
    (seen Ξ ((i * L : ℕ) : ℝ) L).ncard = num Ξ (stretch L i) :=
  ncard_image_of_injective _ (sub_left_injective)

open Classical in
/-- What the points in the stretches look like. -/
structure Inside (G H K W q k i₀ i₁ : ℕ) (κ K₂ θ η : ℝ) (lam : ℕ → ℝ) (x : ℕ → Set ℝ) : Prop where
  squares : ∑ i ∈ Finset.Ico i₀ i₁, ((x i).ncard : ℝ) ^ 2 ≤
    K₂ * (2 * ((q * q * W : ℕ) : ℝ) ^ 2 * (Finset.Ico i₀ i₁).card)
  few : (((Finset.Ico i₀ i₁).filter fun i => BadRow G H K W q κ (lam i) (x i)).card : ℝ) ≤
    θ * (Finset.Ico i₀ i₁).card
  mean : |∑ i ∈ Finset.Ico i₀ i₁, (Z G (q * W) (q * q * W) k (lam i) (x i) : ℝ) -
    ∑ i ∈ Finset.Ico i₀ i₁, (q * q * W : ℕ) * rate G (q * W) (q * q * W) k (lam i)| ≤
      η * ((q * q * W : ℕ) * (Finset.Ico i₀ i₁).card)

/-- Off a rare event, for independent stretches. -/
theorem inside_rows (hL : 0 < q * q * W) (hi : i₀ < i₁) (hK : 0 < K₂) (hθ : 0 < θ) (hη : 0 < η)
    (hδ : 0 ≤ δ) (hl : ∀ i, 0 < lam i)
    (hb : ∀ i, gapLaw {w | BadRow G H K W q κ (lam i) (part (q * q * W) w)} ≤ ENNReal.ofReal δ) :
    (rows i₁).real {v | ¬∀ x : ℕ → Set ℝ, (∀ i : Fin i₁, x i = part (q * q * W) (v i)) →
      Inside G H K W q k i₀ i₁ κ K₂ θ η lam x} ≤
      1 / K₂ + δ / θ + 2 / (η ^ 2 * (Finset.Ico i₀ i₁).card) := by
  classical
  have hc : (late i₀ i₁).card = (Finset.Ico i₀ i₁).card := by rw [← late_map, Finset.card_map]
  have hA : 0 < (late i₀ i₁).card := by rw [hc, Nat.card_Ico]; omega
  have hA' : (0 : ℝ) < (Finset.Ico i₀ i₁).card := by rw [← hc]; exact_mod_cast hA
  have s1 := rows_sq (late i₀ i₁) hA hL hK
  have s2 := few_events (μ := rows i₁) (late i₀ i₁) hA hδ hθ
    (E := fun i => {v | BadRow G H K W q κ (lam i) (part (q * q * W) (v i))})
    fun i _ => (row_le i {w | BadRow G H K W q κ (lam i) (part (q * q * W) w)}).trans (hb i)
  have s3 := rows_Z (G := G) (s := q * W) (k := k) hL (late i₀ i₁) hA
    (lam := fun i => lam i) (fun i => hl i) hη
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity)]
  rw [hc] at s1 s2 s3
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add s1 s2)) s3))
  intro v hv
  by_contra hno
  simp only [mem_union, not_or, mem_ofPred_eq, not_le] at hno
  obtain ⟨⟨n1, n2⟩, n3⟩ := hno
  refine hv fun x hx => ⟨?_, ?_, ?_⟩
  · rw [← late_map, Finset.sum_map]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (n1.le.trans_eq ?_)
    · rw [Fin.valEmbedding_apply, hx, ncard_part]
    · rw [Finset.card_map, hc]
  · rw [← late_map, Finset.filter_map, Finset.card_map, late_map]
    refine le_trans (le_of_eq ?_) n2.le
    congr 2
    refine Finset.filter_congr fun i _ => ?_
    simp only [Function.comp, Fin.valEmbedding_apply, hx]
  · rw [← late_map, Finset.sum_map, Finset.sum_map, Finset.card_map, hc]
    refine le_trans (le_of_eq ?_) n3.le
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.valEmbedding_apply, hx]

/-! ### The part outside of the stretches -/

/-- The guards for the stretch that starts at `a`: from the distance `q W` on for all places, and
from the distance `H` on for the windows near the ends. -/
def Watch (G H K W q : ℕ) (Ξ : Set ℝ) (a : ℕ) : Prop :=
  (∀ b ∈ Finset.Icc a (a + q * q * W), GuardsAt Ξ G (q * W) b) ∧
    ∀ b ∈ (nearLeft K q ∪ nearRight K q).image fun t => a + (t * W + H), GuardsAt Ξ G H b

variable [IsProbabilityMeasure ν]

theorem watch_fail (h : Spread ν n Y) (G H K W q a : ℕ) :
    (sampleLaw n ν).real {Z | ¬Watch G H K W q (pts Y Z) a} ≤
      (q * q * W + 1 : ℕ) * (9 / 10) ^ (q * W) + 2 * K * (9 / 10) ^ H := by
  have h1 := guard_fail h (Finset.Icc a (a + q * q * W)) G (q * W)
  have h2 := guard_fail h ((nearLeft K q ∪ nearRight K q).image fun t => a + (t * W + H)) G H
  have c1 : (Finset.Icc a (a + q * q * W)).card = q * q * W + 1 := by rw [Nat.card_Icc]; omega
  have c2 : ((nearLeft K q ∪ nearRight K q).image fun t => a + (t * W + H)).card ≤ 2 * K := by
    refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
    simp only [nearLeft, nearRight, Nat.card_Ico]; omega
  rw [c1] at h1
  refine le_trans (measureReal_mono (s₂ := _ ∪ _) ?_ (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans (add_le_add h1 (h2.trans ?_)))
  · intro Z hZ
    by_contra hno
    simp only [mem_union, not_or, mem_ofPred_eq] at hno
    push Not at hno
    exact hZ hno
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast c2

open Classical in
/-- What the points near the ends of the stretches look like, and far away from single sites. -/
structure Outside (G H K W q i₀ i₁ : ℕ) (θ l α β : ℝ) (Ξ : Set ℝ) : Prop where
  few : (((Finset.Ico i₀ i₁).filter fun i => ¬Watch G H K W q Ξ (i * (q * q * W))).card : ℝ) ≤
    θ * (Finset.Ico i₀ i₁).card
  ends : (num Ξ (ends α β (q * q * W) i₀ i₁) : ℝ) ≤ 3 * l
  left : (num Ξ (⋃ i ∈ Finset.Ico i₀ i₁, Ioc ((i * (q * q * W) : ℕ) : ℝ)
    (((i * (q * q * W) : ℕ) : ℝ) + ((q + K) * W : ℕ))) : ℝ) ≤ 3 * l
  right : (num Ξ (⋃ i ∈ Finset.Ico i₀ i₁, Ioc (((i * (q * q * W) : ℕ) : ℝ) + (q * q * W : ℕ) -
    ((q + K) * W : ℕ)) (((i * (q * q * W) : ℕ) : ℝ) + (q * q * W : ℕ))) : ℝ) ≤ 3 * l
  integer : ∀ ξ ∈ Ξ, ∀ j : ℕ, ξ ≠ j

theorem union_volume (A : Finset ℕ) (c : ℕ → ℝ) (z₀ : ℕ) (Y : ℝ) :
    volume.real ((⋃ i ∈ A, Ioc (c i) (c i + z₀)) ∩ Ioo 0 Y) ≤ A.card * z₀ := by
  have h1 : volume.real (⋃ i ∈ A, Ioc (c i) (c i + z₀)) ≤ A.card * z₀ := by
    refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
    simp only [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right z₀.cast_nonneg),
      add_sub_cancel_left, Finset.sum_const, nsmul_eq_mul]
  refine le_trans (measureReal_mono inter_subset_left ?_) h1
  exact ((measure_biUnion_finset_le _ _).trans_lt
    (ENNReal.sum_lt_top.2 fun i _ => measure_Ioc_lt_top)).ne

theorem outside_fail (hn : 0 < n) (h : Spread ν n Y) (hi : i₀ < i₁) {l α β : ℝ} (hδ : 0 ≤ δ)
    (hθ : 0 < θ) (hw : (q * q * W + 1 : ℕ) * (9 / 10 : ℝ) ^ (q * W) + 2 * K * (9 / 10) ^ H ≤ δ)
    (h0 : α ≤ ((i₀ * (q * q * W) : ℕ) : ℝ)) (h1 : ((i₁ * (q * q * W) : ℕ) : ℝ) < β)
    (hl : (((i₀ * (q * q * W) : ℕ) : ℝ) - α) + (β - ((i₁ * (q * q * W) : ℕ) : ℝ)) ≤ l)
    (hl' : (Finset.Ico i₀ i₁).card * (((q + K) * W : ℕ) : ℝ) ≤ l) :
    (sampleLaw n ν).real {Z | ¬Outside G H K W q i₀ i₁ θ l α β (pts Y Z)} ≤
      δ / θ + 3 * Real.exp (-l) := by
  classical
  have hA : 0 < (Finset.Ico i₀ i₁).card := by rw [Nat.card_Ico]; omega
  have s1 : (sampleLaw n ν).real _ ≤ δ / θ := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (few_events (μ := sampleLaw n ν) (Finset.Ico i₀ i₁) hA hδ hθ
      (E := fun i => {Z | ¬Watch G H K W q (pts Y Z) (i * (q * q * W))}) fun i _ => by
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal ((watch_fail h G H K W q _).trans hw))
  have fin : ∀ I : Set ℝ, MeasurableSet I → (volume.real (I ∩ Ioo 0 Y) ≤ l) →
    (sampleLaw n ν).real {Z | 3 * l ≤ num (pts Y Z) I} ≤ Real.exp (-l) := fun I h1 h2 =>
      edge_fail h h1 h2
  have s2 := fin (ends α β (q * q * W) i₀ i₁) (measurableSet_Ioc.union measurableSet_Ioo) (by
    refine le_trans (measureReal_mono inter_subset_left ?_) (((measureReal_union_le _ _).trans_eq
      ?_).trans hl)
    · exact ((measure_union_le _ _).trans_lt
        (ENNReal.add_lt_top.2 ⟨measure_Ioc_lt_top, measure_Ioo_lt_top⟩)).ne
    · rw [Real.volume_real_Ioc_of_le h0, Real.volume_real_Ioo_of_le h1.le])
  have s3 := fin (⋃ i ∈ Finset.Ico i₀ i₁, Ioc ((i * (q * q * W) : ℕ) : ℝ)
    (((i * (q * q * W) : ℕ) : ℝ) + ((q + K) * W : ℕ)))
    (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc)
    ((union_volume _ _ _ Y).trans hl')
  have s4 := fin (⋃ i ∈ Finset.Ico i₀ i₁, Ioc (((i * (q * q * W) : ℕ) : ℝ) + (q * q * W : ℕ) -
    ((q + K) * W : ℕ)) (((i * (q * q * W) : ℕ) : ℝ) + (q * q * W : ℕ)))
    (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc) (by
      have := (union_volume (Finset.Ico i₀ i₁) (fun i => ((i * (q * q * W) : ℕ) : ℝ) +
        (q * q * W : ℕ) - ((q + K) * W : ℕ)) ((q + K) * W) Y).trans hl'
      simpa only [sub_add_cancel] using this)
  have s5 := integer_fail hn h
  refine le_trans (measureReal_mono (s₂ := _ ∪ (_ ∪ (_ ∪ (_ ∪ _)))) ?_ (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans ((add_le_add s1 ((measureReal_union_le _ _).trans
      (add_le_add s2 ((measureReal_union_le _ _).trans (add_le_add s3
        ((measureReal_union_le _ _).trans (add_le_add s4 s5.le))))))).trans_eq (by ring)))
  intro Z hZ
  by_contra hno
  simp only [mem_union, not_or, mem_ofPred_eq, not_le, not_not] at hno
  obtain ⟨n1, n2, n3, n4, n5⟩ := hno
  exact hZ ⟨n1.le, n2.le, n3.le, n4.le, n5⟩

end TameBins.Profile.Lln
