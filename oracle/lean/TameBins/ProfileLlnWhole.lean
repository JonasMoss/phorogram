module

public import TameBins.ProfileLlnRows
import Mathlib.Tactic

/-!
# The law of large numbers: all stretches of one sample

For a sample with the properties `Inside` and `Outside`, the counts of all near fits are close to
the sum of the rates.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open OracleCount (Bins sampleMass)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place marks Frame num)

variable {f S : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {M z r₀ Y κ h l α β : ℝ} {r₁ : EReal} {X : Fin n → ℝ}
  {P : Bins} {G H K W q k i₀ i₁ : ℕ} {K₂ θ η b : ℝ} {lam : ℕ → ℝ}

theorem whole (hF : Frame f D n M z r₀ r₁ Y) (hM : 0 < M) (hP : OracleCount.LineFit X P)
    (hW : Shape' G H K W q) (hL : 0 < q * q * W) (hi : i₀ ≤ i₁)
    (h0 : α ≤ ((i₀ * (q * q * W) : ℕ) : ℝ)) (h1 : ((i₁ * (q * q * W) : ℕ) : ℝ) < β)
    (hY : β + h ≤ Y) (hK : Known f S r₀ r₁ X P G h Y α) (hl : ∀ i, 0 < lam i) (hκ : 0 < κ)
    (hS : ∀ i ∈ Finset.Ico i₀ i₁, Close κ (Ioc 0 ((q * q * W : ℕ) : ℝ)) (model (lam i))
      fun y => S (((i * (q * q * W) : ℕ) : ℝ) + y)) (hb : 0 < b)
    (hin : Inside G H K W q k i₀ i₁ κ K₂ θ η lam
      fun i => seen (marks f r₀ r₁ X) ((i * (q * q * W) : ℕ) : ℝ) (q * q * W : ℕ))
    (hout : Outside G H K W q i₀ i₁ θ l α β (marks f r₀ r₁ X)) :
    |(tallyAt f r₀ r₁ (Ioo α β) X P k : ℝ) - ∑ i ∈ Finset.Ico i₀ i₁,
      (q * q * W : ℕ) * rate G (q * W) (q * q * W) k (lam i)| ≤
        9 * l + (2 * b * K₂ + θ / (2 * b) + η) *
          ((q * q * W : ℕ) * (Finset.Ico i₀ i₁).card) ∧
      (1 - 2 * θ) * (Finset.Ico i₀ i₁).card ≤ tallyAt f r₀ r₁ (Ioo α β) X P 0 := by
  classical
  set L := q * q * W
  set Ξ := marks f r₀ r₁ X
  set A := Finset.Ico i₀ i₁
  have hΞ : Ξ.Finite := marks_finite f r₀ r₁ X
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  let bad (i : ℕ) : Prop := BadRow G H K W q κ (lam i) (seen Ξ ((i * L : ℕ) : ℝ) L) ∨
    ¬Watch G H K W q Ξ (i * L)
  have hbad : ((A.filter bad).card : ℝ) ≤ 2 * θ * A.card := by
    have : (A.filter bad).card ≤ (A.filter fun i => BadRow G H K W q κ (lam i)
        (seen Ξ ((i * L : ℕ) : ℝ) L)).card + (A.filter fun i => ¬Watch G H K W q Ξ (i * L)).card := by
      rw [show A.filter bad = _ from Finset.filter_or _ _ _]
      exact Finset.card_union_le _ _
    have : ((A.filter bad).card : ℝ) ≤ _ := Nat.cast_le.2 this
    rw [Nat.cast_add] at this
    linarith [hin.few, hout.few]
  have hgood : ∀ i ∈ A, ¬bad i → ∀ k,
      1 ≤ tallyAt f r₀ r₁ (stretch L i) X P 0 ∧
      |(tallyAt f r₀ r₁ (stretch L i) X P k : ℝ) -
        Z G (q * W) L k (lam i) (seen Ξ ((i * L : ℕ) : ℝ) L)| ≤
        num Ξ (Ioc ((i * L : ℕ) : ℝ) (((i * L : ℕ) : ℝ) + ((q + K) * W : ℕ))) +
          num Ξ (Ioc (((i * L : ℕ) : ℝ) + L - ((q + K) * W : ℕ)) (((i * L : ℕ) : ℝ) + L)) := by
    intro i hiA hbi k
    simp only [bad, not_or, not_not] at hbi
    obtain ⟨g1, g2, g3⟩ := hbi
    obtain ⟨g4, t, t', g5, g6, g7, g8, g9⟩ := near_locs (Ξ := Ξ) (a := i * L) hW g1
      fun t ht => g3 _ (Finset.mem_image_of_mem _ ht)
    have hiA' := Finset.mem_Ico.1 hiA
    have a1 : α ≤ ((i * L : ℕ) : ℝ) :=
      h0.trans (by exact_mod_cast Nat.mul_le_mul_right L hiA'.1)
    have a2 : ((i * L : ℕ) : ℝ) + L < β := by
      refine lt_of_le_of_lt ?_ h1
      have : (((i + 1) * L : ℕ) : ℝ) ≤ ((i₁ * L : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right L hiA'.2
      push_cast at this ⊢; linarith
    refine stretch_good (z₀ := (q + K) * W) hF hM hP hK a1 (by linarith) hout.integer
      (fun b hb1 hb2 m hm => ?_) g5 g6 g7 g8 g9 (hl i) hκ g4 (hS i hiA) k
    exact g2 b (Finset.mem_Icc.2 ⟨hb1, hb2⟩) m hm
  have hsplit := fun k => tally_window (f := f) (r₀ := r₀) (r₁ := r₁) (X := X) (P := P) hi h0 h1 k
  have hz : ((q + K) * W : ℕ) ≤ L := Nat.mul_le_mul_right W hW.sizes.2.1
  have hz' : (((q + K) * W : ℕ) : ℝ) ≤ L := by exact_mod_cast hz
  constructor
  · have hc := sum_compare A bad (T := fun i => (tallyAt f r₀ r₁ (stretch L i) X P k : ℝ))
      (Z := fun i => (Z G (q * W) L k (lam i) (seen Ξ ((i * L : ℕ) : ℝ) L) : ℝ))
      (N := fun i => ((seen Ξ ((i * L : ℕ) : ℝ) L).ncard : ℝ))
      (fun i _ => ⟨Nat.cast_nonneg _, by
        rw [ncard_seen]; exact Nat.cast_le.2 (tally_le hF hM hP)⟩)
      (fun i _ => ⟨Nat.cast_nonneg _, Nat.cast_le.2 (Z_le ((hΞ.inter_of_left _).image _) k)⟩)
      (fun i _ => by positivity) (fun i hi hb => (hgood i hi hb k).2) hb hL'
    have he : ∑ i ∈ A, ((num Ξ (Ioc ((i * L : ℕ) : ℝ) (((i * L : ℕ) : ℝ) + ((q + K) * W : ℕ))) : ℝ) +
        num Ξ (Ioc (((i * L : ℕ) : ℝ) + L - ((q + K) * W : ℕ)) (((i * L : ℕ) : ℝ) + L))) ≤ 6 * l := by
      rw [Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
        num_parts (L := L) hΞ (fun i => Ioc ((i * L : ℕ) : ℝ) (((i * L : ℕ) : ℝ) + ((q + K) * W : ℕ)))
          (fun i => Ioc_subset_Ioc_right (by linarith)),
        num_parts (L := L) hΞ (fun i => Ioc (((i * L : ℕ) : ℝ) + L - ((q + K) * W : ℕ))
          (((i * L : ℕ) : ℝ) + L)) (fun i => Ioc_subset_Ioc_left (by linarith))]
      linarith [hout.left, hout.right]
    have hends : (tallyAt f r₀ r₁ (ends α β L i₀ i₁) X P k : ℝ) ≤ 3 * l :=
      (Nat.cast_le.2 (tally_le hF hM hP)).trans hout.ends
    have h2 : b / L * ∑ i ∈ A, ((seen Ξ ((i * L : ℕ) : ℝ) L).ncard : ℝ) ^ 2 ≤
        2 * b * K₂ * (L * A.card) := by
      refine (mul_le_mul_of_nonneg_left hin.squares (by positivity)).trans_eq ?_
      change b / (L : ℝ) * (K₂ * (2 * (L : ℝ) ^ 2 * A.card)) = _
      field_simp
    have h3 : ((A.filter bad).card : ℝ) * (L / (4 * b)) ≤ θ / (2 * b) * (L * A.card) := by
      refine (mul_le_mul_of_nonneg_right hbad (by positivity)).trans_eq ?_
      field_simp; ring
    have h4 := hin.mean
    rw [hsplit k]
    push_cast [Nat.cast_add, Nat.cast_sum]
    have h5 : (0 : ℝ) ≤ tallyAt f r₀ r₁ (ends α β L i₀ i₁) X P k := Nat.cast_nonneg _
    rw [abs_le] at hc h4 ⊢
    constructor <;> linarith [hc.1, hc.2, h4.1, h4.2]
  · rw [hsplit 0]
    have h2 : ((A.filter fun i => ¬bad i).card : ℝ) ≤
        ((∑ i ∈ A, tallyAt f r₀ r₁ (stretch L i) X P 0 : ℕ) : ℝ) := by
      refine Nat.cast_le.2 ?_
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun i hi => ?_
      split_ifs with h
      · exact Nat.zero_le _
      · exact (hgood i hi h 0).1
    have h3 : ((A.filter bad).card : ℝ) + (A.filter fun i => ¬bad i).card = A.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) bad
    push_cast [Nat.cast_add] at h2 ⊢
    have h5 : (0 : ℝ) ≤ tallyAt f r₀ r₁ (ends α β L i₀ i₁) X P 0 := Nat.cast_nonneg _
    linarith

end TameBins.Profile.Lln
