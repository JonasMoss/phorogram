module

public import TameBins.CountInterface
import Mathlib.Tactic

/-!
# The bins of several windows

An occupied bin that lies in no window crosses an end of a window, or it has an observation in a
flat interval or in a short piece. So the number of bins is the sum over the windows up to these few
bins, and the same holds for the bins with `k` observations.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Finite
open OracleCount (Bins LineFit sampleMass occupied sizeCount insideBins meets meetBins borelMass)
open OracleCount.LineCount (number occupied_number size_number)
open OracleCount.SharpCount (countC)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {B : Bins} {W F : Finset (ℝ × ℝ)}
  {S : ℕ → ℝ × ℝ} {A : Finset ℕ}

/-- The bins that lie in the window `q`. -/
abbrev inner (B : Bins) (q : ℝ × ℝ) : Bins := insideBins B q.1 (q.1 + q.2)

theorem mem_inner {e q : ℝ × ℝ} : e ∈ inner B q ↔ e ∈ B ∧ q.1 ≤ e.1 ∧ e.2 ≤ q.1 + q.2 :=
  Finset.mem_filter

/-- At most one bin has the point `x` in its interior. -/
theorem straddle (hB : LineFit X B) (x : ℝ) : (B.filter fun e => e.1 < x ∧ x < e.2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun e he g hg => ?_
  obtain ⟨he, h1, h2⟩ := Finset.mem_filter.1 he
  obtain ⟨hg, h3, h4⟩ := Finset.mem_filter.1 hg
  rcases hB.sep e he g hg with h | h | h
  · exact h
  · linarith
  · linarith

/-- All bins and the bins in the windows. -/
theorem split_count (hB : LineFit X B)
    (hd : ∀ p ∈ W, ∀ q ∈ W, p = q ∨ p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1)
    (hc : ∀ i, (∃ p ∈ W, X i ∈ Ico p.1 (p.1 + p.2)) ∨ (∃ p ∈ F, X i ∈ Ioo p.1 p.2) ∨
      ∃ k ∈ A, X i ∈ Ioo (S k).1 (S k).2) :
    ∃ E : ℕ, E ≤ 2 * W.card + ∑ p ∈ F, meets X B (Ioo p.1 p.2) +
        ∑ k ∈ A, meets X B (Ioo (S k).1 (S k).2) ∧
      ∀ p : ℝ × ℝ → Prop, (∀ e, p e → 0 < sampleMass X e.1 e.2) →
        ∑ q ∈ W, number p (inner B q) ≤ number p B ∧
          number p B ≤ ∑ q ∈ W, number p (inner B q) + E := by
  classical
  refine ⟨(B.filter fun e => 0 < sampleMass X e.1 e.2 ∧ ¬∃ q ∈ W, e ∈ inner B q).card, ?_,
    fun p hp => ?_⟩
  · have hsub : (B.filter fun e => 0 < sampleMass X e.1 e.2 ∧ ¬∃ q ∈ W, e ∈ inner B q) ⊆
        ((W.biUnion fun q => B.filter fun e => e.1 < q.1 ∧ q.1 < e.2) ∪
          (W.biUnion fun q => B.filter fun e => e.1 < q.1 + q.2 ∧ q.1 + q.2 < e.2)) ∪
          (F.biUnion fun p => meetBins X B (Ioo p.1 p.2)) ∪
          (A.biUnion fun k => meetBins X B (Ioo (S k).1 (S k).2)) := by
      intro e he
      obtain ⟨heB, hm, hn⟩ := Finset.mem_filter.1 he
      obtain ⟨i, hi⟩ := OracleCount.sampleMass_pos.1 hm
      simp only [Finset.mem_union, Finset.mem_biUnion]
      rcases hc i with ⟨q, hq, h⟩ | ⟨q, hq, h⟩ | ⟨k, hk, h⟩
      · refine .inl (.inl ?_)
        by_cases h1 : q.1 ≤ e.1
        · refine .inr ⟨q, hq, Finset.mem_filter.2 ⟨heB, hi.1.trans_lt h.2, not_le.1 fun h2 => ?_⟩⟩
          exact hn ⟨q, hq, mem_inner.2 ⟨heB, h1, h2⟩⟩
        · exact .inl ⟨q, hq, Finset.mem_filter.2 ⟨heB, not_le.1 h1, h.1.trans_lt hi.2⟩⟩
      · exact .inl (.inr ⟨q, hq, OracleCount.mem_meetBins.2 ⟨heB, i, hi, h⟩⟩)
      · exact .inr ⟨k, hk, OracleCount.mem_meetBins.2 ⟨heB, i, hi, h⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ Finset.card_biUnion_le)
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ Finset.card_biUnion_le)
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_biUnion_le_card_mul W (fun q => B.filter fun e => e.1 < q.1 ∧ q.1 < e.2)
      1 fun q _ => straddle hB q.1
    have h2 := Finset.card_biUnion_le_card_mul W
      (fun q => B.filter fun e => e.1 < q.1 + q.2 ∧ q.1 + q.2 < e.2) 1
        fun q _ => straddle hB (q.1 + q.2)
    omega
  · have hsum : ∑ q ∈ W, number p (inner B q) =
        ((B.filter p).filter fun e => ∃ q ∈ W, e ∈ inner B q).card := by
      unfold number
      rw [← Finset.card_biUnion]
      · congr 1
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨q, hq, h1, h2⟩
          exact ⟨⟨(mem_inner.1 h1).1, h2⟩, q, hq, h1⟩
        · rintro ⟨⟨h1, h2⟩, q, hq, h3⟩
          exact ⟨q, hq, h3, h2⟩
      · intro q hq q' hq' hne
        refine Finset.disjoint_left.2 fun e he he' => ?_
        obtain ⟨h0, h1, h2⟩ := mem_inner.1 (Finset.mem_filter.1 he).1
        obtain ⟨-, h3, h4⟩ := mem_inner.1 (Finset.mem_filter.1 he').1
        have h5 := hB.proper e h0
        rcases (hd q hq q' hq').resolve_left hne with h | h <;> linarith
    have htot := Finset.card_filter_add_card_filter_not (s := B.filter p)
      fun e => ∃ q ∈ W, e ∈ inner B q
    have hrest : ((B.filter p).filter fun e => ¬∃ q ∈ W, e ∈ inner B q).card ≤
        (B.filter fun e => 0 < sampleMass X e.1 e.2 ∧ ¬∃ q ∈ W, e ∈ inner B q).card :=
      Finset.card_le_card fun e he => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
        exact Finset.mem_filter.2 ⟨h3, hp e h4, h2⟩
    rw [hsum]
    unfold number
    omega

/-- The sum of the window laws. `I` is the integral of the rate, `θ` the error. -/
theorem sum_laws {θ I : ℝ} {K E : ℕ} (hθ : 0 ≤ θ)
    (hE : ∀ p : ℝ × ℝ → Prop, (∀ e, p e → 0 < sampleMass X e.1 e.2) →
        ∑ q ∈ W, number p (inner B q) ≤ number p B ∧
          number p B ≤ ∑ q ∈ W, number p (inner B q) + E)
    (hEθ : (E : ℝ) ≤ 3 * θ * (n : ℝ) ^ (2 / 3 : ℝ))
    (hW : ∀ q ∈ W, InsideLaw f q.1 q.2 (θ / (W.card + 1)) K X B)
    (h1 : countC * I - θ ≤ countC * ∑ q ∈ W, ∫ x in q.1..q.1 + q.2, rate f x)
    (h2 : countC * ∑ q ∈ W, ∫ x in q.1..q.1 + q.2, rate f x ≤ countC * I) :
    |(occupied X B : ℝ) - countC * I * (n : ℝ) ^ (2 / 3 : ℝ)| ≤ 5 * θ * (n : ℝ) ^ (2 / 3 : ℝ) ∧
      ∀ k < K, |(sizeCount X B (k + 1) : ℝ) - borelMass (k + 1) * occupied X B| ≤
        9 * θ * (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hR : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
  set R := (n : ℝ) ^ (2 / 3 : ℝ)
  set J := ∑ q ∈ W, ∫ x in q.1..q.1 + q.2, rate f x with hJ
  have hθR : 0 ≤ θ * R := mul_nonneg hθ hR
  have hcard : ∑ _q ∈ W, θ / (W.card + 1) * R ≤ θ * R := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (W.card : ℝ) * (θ / (W.card + 1)) ≤ θ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc _ = (W.card : ℝ) * (θ / (W.card + 1)) * R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hR
  have key (a : ℝ × ℝ → ℝ) (b : ℝ)
      (h : ∀ q ∈ W, |a q - b * (countC * (∫ x in q.1..q.1 + q.2, rate f x) * R)| ≤
        θ / (W.card + 1) * R) : |∑ q ∈ W, a q - b * (countC * J * R)| ≤ θ * R := by
    have e : ∑ q ∈ W, a q - b * (countC * J * R) =
        ∑ q ∈ W, (a q - b * (countC * (∫ x in q.1..q.1 + q.2, rate f x) * R)) := by
      rw [Finset.sum_sub_distrib, hJ, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [e]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans hcard)
  have r1 := mul_le_mul_of_nonneg_right h1 hR
  have r2 := mul_le_mul_of_nonneg_right h2 hR
  have o1 := key (fun q => occupied X (inner B q)) 1 fun q hq => by
    simpa only [one_mul] using (hW q hq).1
  obtain ⟨o2, o3⟩ := hE (fun e => 0 < sampleMass X e.1 e.2) fun _ h => h
  simp only [← occupied_number] at o2 o3
  have o2' : ∑ q ∈ W, (occupied X (inner B q) : ℝ) ≤ occupied X B := by exact_mod_cast o2
  have o3' : (occupied X B : ℝ) ≤ ∑ q ∈ W, (occupied X (inner B q) : ℝ) + E := by
    exact_mod_cast o3
  rw [one_mul, abs_le] at o1
  have o4 : |(occupied X B : ℝ) - countC * J * R| ≤ 4 * θ * R := by
    rw [abs_le]; constructor <;> linarith [o1.1, o1.2]
  refine ⟨?_, fun k hk => ?_⟩
  · rw [abs_le] at o4 ⊢; constructor <;> linarith [o4.1, o4.2]
  have s1 := key (fun q => sizeCount X (inner B q) (k + 1)) (borelMass (k + 1)) fun q hq =>
    (hW q hq).2 k hk
  obtain ⟨s2, s3⟩ := hE (fun e => (n : ℝ) * sampleMass X e.1 e.2 = (k + 1 : ℕ)) fun e he => by
    have h1 : (0 : ℝ) < n * sampleMass X e.1 e.2 := by rw [he]; positivity
    exact pos_of_mul_pos_right h1 (Nat.cast_nonneg n)
  simp only [← size_number] at s2 s3
  have s2' : ∑ q ∈ W, (sizeCount X (inner B q) (k + 1) : ℝ) ≤ sizeCount X B (k + 1) := by
    exact_mod_cast s2
  have s3' : (sizeCount X B (k + 1) : ℝ) ≤ ∑ q ∈ W, (sizeCount X (inner B q) (k + 1) : ℝ) + E := by
    exact_mod_cast s3
  have s4 : |borelMass (k + 1) * (countC * J * R) - borelMass (k + 1) * occupied X B| ≤
      4 * θ * R := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (OracleCount.borelMass_nonneg _), abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (OracleCount.SharpCount.borelMass_le_one (by omega))).trans o4
  rw [abs_le] at s1 s4 ⊢
  constructor <;> linarith [s1.1, s1.2, s4.1, s4.2]

end TameBins.Finite
