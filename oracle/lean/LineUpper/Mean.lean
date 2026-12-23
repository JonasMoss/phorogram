module

public import LineUpper.Greatest
public import TailCounts.Chains
public import TailCounts.Hits

/-! Upper bounds for expected counts. Measurability of the counts is not known on the line. A bound
b for the expectation means here: there is an integrable U, at least the count for almost every
sample, with integral at most b. This bounds the upper integral, and in particular the lower
integral used for the lower bounds. `upperMean` is the smallest such b. -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount
open TailCounts (hits)
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {S S' : Set ℝ} {a b v v' : ℝ}

theorem tally_hits (X : Fin n → ℝ) (S : Set ℝ) : (tally X S:ℝ) = hits X S := by
  unfold tally hits inside
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by by_cases h : X i ∈ S <;> simp [h]

theorem tally_moments {ν : Measure ℝ} [IsProbabilityMeasure ν] (hS : MeasurableSet S) :
    Integrable (fun X => (tally X S:ℝ)) (sampleLaw n ν) ∧
    (∫ X, (tally X S:ℝ) ∂sampleLaw n ν) = n*ν.real S ∧
    Integrable (fun X => ((tally X S:ℝ) - n*ν.real S)^2) (sampleLaw n ν) ∧
    (∫ X, ((tally X S:ℝ) - n*ν.real S)^2 ∂sampleLaw n ν) ≤ 2*(n*ν.real S) := by
  simp_rw [tally_hits]
  have hLp : MemLp (fun X => hits X S) 2 (sampleLaw n ν) :=
    MemLp.of_bound (measurable_hits hS).aestronglyMeasurable n
      (ae_of_all _ fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hits_nonneg X S)]; exact hits_le X S)
  refine ⟨hLp.integrable (by norm_num), integral_hits ν hS, ?_, ?_⟩
  · exact (hLp.sub (memLp_const _)).integrable_sq
  · have h := variance_hits_le (n := n) ν hS
    rw [variance_eq_integral hLp.aemeasurable, integral_hits ν hS] at h
    exact h

/-- Every bound that holds for all near minimizers with some positive tolerance. -/
def Dominates (f : ℝ → ℝ) (X : Fin n → ℝ) (S : Set ℝ) (v : ℝ) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∀ B, LineNear f X τ B → (meets X B S:ℝ) ≤ v

theorem dominates_tally (f : ℝ → ℝ) (X : Fin n → ℝ) (S : Set ℝ) : Dominates f X S (tally X S) :=
  ⟨1, one_pos, fun _ h => Nat.cast_le.mpr (meets_le_tally h.1 S)⟩

theorem Dominates.mono (h : Dominates f X S v) (hS : S' ⊆ S) (hv : v ≤ v') : Dominates f X S' v' := by
  obtain ⟨τ, hτ, h⟩ := h
  exact ⟨τ, hτ, fun B hB => (Nat.cast_le.mpr (meets_mono hS)).trans ((h B hB).trans hv)⟩

theorem LineNear.weaken {B : Bins} {τ σ : ℝ} (h : LineNear f X τ B) (hτ : τ ≤ σ) : LineNear f X σ B :=
  ⟨h.1, fun C hC => (h.2 C hC).trans (by gcongr)⟩

theorem Dominates.union (h : Dominates f X S v) (h' : Dominates f X S' v') :
    Dominates f X (S ∪ S') (v+v') := by
  obtain ⟨τ, hτ, h⟩ := h
  obtain ⟨σ, hσ, h'⟩ := h'
  refine ⟨min τ σ, lt_min hτ hσ, fun B hB => ?_⟩
  have h1 := h B (hB.weaken (min_le_left _ _))
  have h2 := h' B (hB.weaken (min_le_right _ _))
  have h3 : (meets X B (S ∪ S'):ℝ) ≤ meets X B S + meets X B S' := by exact_mod_cast meets_union X B S S'
  linarith

theorem Dominates.greatest (h : Dominates f X univ v) : (greatestCount f X:ℝ) ≤ v := by
  obtain ⟨τ, hτ, h⟩ := h
  obtain ⟨B, hB, he⟩ := (lineCounts_range f X).2.1 τ hτ
  rw [← he, occupied_eq_meets]
  exact h B hB

/-- For almost every sample all near minimizers have at most U X bins with observations in S, and
U has expectation at most b. -/
def CountBound (f : ℝ → ℝ) (n : ℕ) (S : Set ℝ) (b : ℝ) : Prop :=
  ∃ U : (Fin n → ℝ) → ℝ, Integrable U (sampleLaw n (tailLaw f)) ∧
    (∫ X, U X ∂sampleLaw n (tailLaw f)) ≤ b ∧
    ∀ᵐ X ∂sampleLaw n (tailLaw f), Dominates f X S (U X)

theorem CountBound.mono (h : CountBound f n S a) (hS : S' ⊆ S) (hab : a ≤ b) : CountBound f n S' b := by
  obtain ⟨U, h1, h2, h3⟩ := h
  exact ⟨U, h1, h2.trans hab, h3.mono fun X hX => hX.mono hS le_rfl⟩

theorem CountBound.union (h : CountBound f n S a) (h' : CountBound f n S' b) :
    CountBound f n (S ∪ S') (a+b) := by
  obtain ⟨U, h1, h2, h3⟩ := h
  obtain ⟨V, g1, g2, g3⟩ := h'
  refine ⟨fun X => U X + V X, h1.add g1, ?_, ?_⟩
  · rw [integral_add h1 g1]; exact add_le_add h2 g2
  · filter_upwards [h3, g3] with X h g using h.union g

theorem CountBound.tally (hf : SquareDensity f) (n : ℕ) (hS : MeasurableSet S) :
    CountBound f n S (n * ∫ x in S, f x) := by
  have := hf.prob
  obtain ⟨h1, h2, -, -⟩ := tally_moments (n := n) (ν := tailLaw f) hS
  exact ⟨_, h1, by rw [h2, hf.law_real hS], ae_of_all _ fun X => dominates_tally f X S⟩

theorem CountBound.zero (hf : SquareDensity f) (hS : MeasurableSet S) : CountBound f 0 S 0 := by
  simpa using CountBound.tally hf 0 hS

theorem CountBound.sum {ι : Type*} (s : Finset ι) {S : ι → Set ℝ} {b : ι → ℝ}
    (hf : SquareDensity f) (h : ∀ i ∈ s, CountBound f n (S i) (b i)) :
    CountBound f n (⋃ i ∈ s, S i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty =>
    have := CountBound.tally hf n MeasurableSet.empty
    simpa using this
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### The upper integral of a count -/

/-- Least integral of an integrable function that is at least m almost surely. -/
def upperMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (m : Ω → ℕ) : ℝ :=
  sInf {c | ∃ U : Ω → ℝ, Integrable U P ∧ (∀ᵐ x ∂P, (m x:ℝ) ≤ U x) ∧ ∫ x, U x ∂P = c}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m m' : Ω → ℕ}

theorem upperMean_le {U : Ω → ℝ} (hU : Integrable U P) (h : ∀ᵐ x ∂P, (m x:ℝ) ≤ U x) :
    upperMean P m ≤ ∫ x, U x ∂P := by
  refine csInf_le ⟨0, ?_⟩ ⟨U, hU, h, rfl⟩
  rintro _ ⟨V, _, h, rfl⟩
  exact integral_nonneg_of_ae (h.mono fun x hx => (Nat.cast_nonneg _).trans hx)

theorem upperMean_nonneg (P : Measure Ω) (m : Ω → ℕ) : 0 ≤ upperMean P m := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨V, _, h, rfl⟩
  exact integral_nonneg_of_ae (h.mono fun x hx => (Nat.cast_nonneg _).trans hx)

theorem upperMean_mono [IsFiniteMeasure P] {N : ℕ} (hN : ∀ x, m' x ≤ N) (h : ∀ x, m x ≤ m' x) :
    upperMean P m ≤ upperMean P m' := by
  refine le_csInf ⟨_, fun _ => N, integrable_const _, ae_of_all _ fun x => Nat.cast_le.mpr (hN x), rfl⟩ ?_
  rintro _ ⟨V, hV, hm, rfl⟩
  exact upperMean_le hV (hm.mono fun x hx => (Nat.cast_le.mpr (h x)).trans hx)

/-- The lower integral of a bounded count is at most its upper mean. -/
theorem lintegral_le_upperMean [IsFiniteMeasure P] {N : ℕ} (hN : ∀ x, m x ≤ N) :
    ∫⁻ x, (m x : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (upperMean P m) := by
  refine ENNReal.le_ofReal_iff_toReal_le (ne_of_lt ?_) (upperMean_nonneg P m) |>.mpr ?_
  · refine lt_of_le_of_lt (lintegral_mono fun x => (Nat.cast_le.mpr (hN x) : (m x:ℝ≥0∞) ≤ N)) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (measure_lt_top _ _)
  · refine le_csInf ⟨_, fun _ => N, integrable_const _, ae_of_all _ fun x => Nat.cast_le.mpr (hN x), rfl⟩ ?_
    rintro _ ⟨V, hV, hm, rfl⟩
    have h0 : 0 ≤ᵐ[P] V := hm.mono fun x hx => (Nat.cast_nonneg _).trans hx
    refine ENNReal.toReal_le_of_le_ofReal (integral_nonneg_of_ae h0) ?_
    rw [ofReal_integral_eq_lintegral_ofReal hV h0]
    refine lintegral_mono_ae (hm.mono fun x hx => ?_)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hx

/-- Upper mean of the greatest count for a sample of size n. -/
theorem CountBound.greatest (h : CountBound f n univ b) :
    upperMean (sampleLaw n (tailLaw f)) (greatestCount f) ≤ b := by
  obtain ⟨U, h1, h2, h3⟩ := h
  exact (upperMean_le h1 (h3.mono fun X hX => hX.greatest)).trans h2

/-- Occupied bins whose left end point is in [u,v): at most one more than the bins with an
observation there. -/
theorem starts_le {B : Bins} (hB : LineFit X B) (u v : ℝ) :
    (B.filter fun e => 0 < sampleMass X e.1 e.2 ∧ e.1 ∈ Ico u v).card ≤ meets X B (Ico u v) + 1 := by
  let W := B.filter fun e => 0 < sampleMass X e.1 e.2 ∧ e.1 ∈ Ico u v
  have h1 : (W \ meetBins X B (Ico u v)).card ≤ 1 := by
    have key : ∀ e ∈ W \ meetBins X B (Ico u v), e ∈ B ∧ e.1 < v ∧ v ≤ e.2 := by
      intro e he
      obtain ⟨h2, h3⟩ := Finset.mem_sdiff.mp he
      obtain ⟨h4, h5, h6⟩ := Finset.mem_filter.mp h2
      obtain ⟨i, hi⟩ := sampleMass_pos.mp h5
      refine ⟨h4, h6.2, not_lt.mp fun h7 => h3 (mem_meetBins.mpr ⟨h4, i, hi, h6.1.trans hi.1, hi.2.trans h7⟩)⟩
    refine Finset.card_le_one.mpr fun e he d hd => ?_
    obtain ⟨a1, a2, a3⟩ := key e he
    obtain ⟨b1, b2, b3⟩ := key d hd
    rcases hB.sep e a1 d b1 with h | h | h
    · exact h
    · linarith
    · linarith
  have h2 := Finset.card_le_card_sdiff_add_card (t := meetBins X B (Ico u v)) (s := W)
  change W.card ≤ (meetBins X B (Ico u v)).card + 1
  omega

end OracleCount
