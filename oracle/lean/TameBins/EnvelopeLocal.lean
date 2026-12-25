module

public import TameBins.EnvelopeMain
public import CountClt.IntervalMeas
import Mathlib.Tactic

/-!
# An envelope that depends on the data in the window only

`envelopeNear` gives a variable that depends on all data, and a bound for almost every sample. If
the ends of the problems lie in a countable set E, then the greatest number of bins of near-best
partitions with rational knots is a function of the data in the window, it has the same moments, and
it is a bound for every sample (`envelopeLocal`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Envelope
open OracleCount OracleCount.CLT OracleCount.GeneralPilot OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n m : ℕ} {w : Batch} {x z a c : ℝ} {P : Bins} {E : Set ℝ}

/-- `m` is the number of occupied bins of a partition with rational knots that is within 2 of the
least cost, between two ends in E. -/
def Reach (f : ℝ → ℝ) (n : ℕ) (x z : ℝ) (E : Set ℝ) (m : ℕ) : Set Batch :=
  ⋃ a ∈ E, ⋃ c ∈ E, ⋃ P ∈ ratBins a c, ⋂ Q ∈ ratBins a c,
    {w | (x ≤ a ∧ a < c ∧ c ≤ z ∧ PartOn a c P) ∧ (occ w P).card = m ∧
      (PartOn a c Q → winCost f n w P ≤ winCost f n w Q + 2)}

theorem mem_reach : w ∈ Reach f n x z E m ↔ ∃ a ∈ E, ∃ c ∈ E, ∃ P ∈ ratBins a c,
    ∀ Q ∈ ratBins a c, (x ≤ a ∧ a < c ∧ c ≤ z ∧ PartOn a c P) ∧ (occ w P).card = m ∧
      (PartOn a c Q → winCost f n w P ≤ winCost f n w Q + 2) := by
  simp only [Reach, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]

theorem reach_measurable (hE : E.Countable) (m : ℕ) :
    MeasurableSet[countField (Ico x z)] (Reach f n x z E m) := by
  let _ : MeasurableSpace Batch := countField (Ico x z)
  refine .biUnion hE fun a _ => .biUnion hE fun c _ => .biUnion (ratBins_countable a c) fun P _ =>
    .biInter (ratBins_countable a c) fun Q _ => ?_
  by_cases h : x ≤ a ∧ a < c ∧ c ≤ z ∧ PartOn a c P
  · have hs := countField_mono (Ico_subset_Ico h.1 h.2.2.1)
    have h1 := (occ_card_measurable h.2.2.2).mono hs le_rfl (measurableSet_singleton m)
    have h2 := (winCost_measurable (f := f) (n := n) h.2.2.2).mono hs le_rfl
    simp only [h, true_and]
    by_cases hQ : PartOn a c Q
    · have h3 := (winCost_measurable (f := f) (n := n) hQ).mono hs le_rfl
      simp only [hQ, true_implies]
      exact h1.inter (measurableSet_le h2 (h3.add_const 2))
    · simp only [hQ, false_implies, and_true]; exact h1
  · simp [h]

/-- Rational knots are enough. -/
theorem NearBest.reach (hf : Continuous f) (hn : 0 < n) (h : NearBest f n w a c 1 P) (ha : a ∈ E)
    (hc : c ∈ E) (hxa : x ≤ a) (hac : a < c) (hcz : c ≤ z) :
    w ∈ Reach f n x z E (occ w P).card := by
  obtain ⟨P', h1, h2, h3, h4⟩ := exists_ratBins hf hn hac h.part (lt_add_one (winCost f n w P))
  exact mem_reach.mpr ⟨a, ha, c, hc, P', h1, fun Q _ => ⟨⟨hxa, hac, hcz, h2⟩, h3, fun hQ => by
    linarith [h.best Q hQ]⟩⟩

theorem reach_near (hf : Continuous f) (hn : 0 < n) (h : w ∈ Reach f n x z E m) :
    ∃ a c P, x ≤ a ∧ a < c ∧ c ≤ z ∧ NearBest f n w a c 3 P ∧ (occ w P).card = m := by
  obtain ⟨a, -, c, -, P, hP, h⟩ := mem_reach.mp h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, -⟩ := h P hP
  refine ⟨a, c, P, h1, h2, h3, ⟨h4, fun Q hQ => ?_⟩, h5⟩
  obtain ⟨Q', k1, k2, -, k3⟩ := exists_ratBins hf hn h2 hQ (lt_add_one (winCost f n w Q))
  linarith [(h Q' k1).2.2 k2]

/-- **An envelope that depends on the data in the window only**, for every sample. -/
theorem envelopeLocal {lo : ℝ} (hi Λ : ℝ) (hlo : 0 < lo) : ∃ M : ℕ → ℝ, ∀ (f : ℝ → ℝ),
    Bounds f lo hi Λ → Continuous f → H1Density f → ∀ (n : ℕ) (T : ℝ), 1 ≤ T → (n:ℝ) = T^3 →
      ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ 1 → ∀ E : Set ℝ, E.Countable → ∃ Y : Batch → ℝ,
        Measurable[countField (Ico x z)] Y ∧
        Moments (poissonSample (densLaw f) n) Y (fun q => M q * (n*(z-x) + size T (z-x) ^ q)) ∧
        ∀ w, ∀ a ∈ E, ∀ c ∈ E, x ≤ a → a < c → c ≤ z →
          ∀ P, NearBest f n w a c 1 P → ((occ w P).card : ℝ) ≤ Y w := by
  classical
  obtain ⟨M, h⟩ := envelopeNear lo hi Λ 3 hlo (by norm_num)
  refine ⟨M, fun f hb hf hd n T hT hn x z hx hxz hz E hE => ?_⟩
  obtain ⟨Y₀, hY, hw⟩ := h f hb hf hd n T hT hn x z hx hxz hz
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := by rw [hn]; positivity
    exact_mod_cast this
  let V (w : Batch) : ℝ≥0∞ := ⨆ m : ℕ, (Reach f n x z E m).indicator (fun _ => (m:ℝ≥0∞)) w
  have hle {w} {b : ℝ≥0∞} (hb : ∀ m, w ∈ Reach f n x z E m → (m:ℝ≥0∞) ≤ b) : V w ≤ b :=
    iSup_le fun m => by
      by_cases hm : w ∈ Reach f n x z E m
      · rw [indicator_of_mem hm]; exact hb m hm
      · rw [indicator_of_notMem hm]; exact bot_le
  have hfin (w) : V w ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top (countIn (Icc x z) w)) (hle fun m hm => ?_)
    obtain ⟨a, c, P, h1, -, h2, h3, rfl⟩ := reach_near hf hn0 hm
    exact_mod_cast card_window h3.part h1 h2 Ico_subset_Icc_self w
  have hV : Measurable[countField (Ico x z)] V := by
    have := reach_measurable (f := f) (n := n) (x := x) (z := z) hE
    let _ : MeasurableSpace Batch := countField (Ico x z)
    exact .iSup fun m => measurable_const.indicator (this m)
  have hYV : ∀ᵐ w ∂poissonSample (densLaw f) n, (V w).toReal ≤ Y₀ w := by
    filter_upwards [hw] with w hw
    refine ENNReal.toReal_le_of_le_ofReal (hY.nonneg w) (hle fun m hm => ?_)
    obtain ⟨a, c, P, h1, h2, h3, h4, rfl⟩ := reach_near hf hn0 hm
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hw a c h1 h2 h3 P h4)
  have hm : Measurable[countField (Ico x z)] fun w => (V w).toReal := by
    let _ : MeasurableSpace Batch := countField (Ico x z)
    exact hV.ennreal_toReal
  have hm' := hm.mono (countField_le _) le_rfl
  have hpow (k : ℕ) : ∀ᵐ w ∂poissonSample (densLaw f) n, (V w).toReal ^ k ≤ Y₀ w ^ k := by
    filter_upwards [hYV] with w hw using pow_le_pow_left₀ ENNReal.toReal_nonneg hw k
  have hint (k : ℕ) : Integrable (fun w => (V w).toReal ^ k) (poissonSample (densLaw f) n) :=
    (hY.int k).mono' (hm'.pow_const k).aestronglyMeasurable <| by
      filter_upwards [hpow k] with w hw
      rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨fun w => (V w).toReal, hm, ⟨hm', fun w => ENNReal.toReal_nonneg, hint, fun k =>
    (integral_mono_ae (hint k) (hY.int k) (hpow k)).trans (hY.le k)⟩, ?_⟩
  intro w a ha c hc h1 h2 h3 P hP
  have h4 := hP.reach hf hn0 ha hc h1 h2 h3
  rw [← ENNReal.toReal_natCast]
  refine ENNReal.toReal_mono (hfin w) ?_
  refine le_trans (le_of_eq ?_) (le_iSup _ (occ w P).card)
  rw [indicator_of_mem h4]

end TameBins.Envelope
