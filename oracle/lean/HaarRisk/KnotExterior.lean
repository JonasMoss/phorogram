module

public import HaarRisk.KnotMerge
public import HaarRisk.KnotRefit
import Mathlib.Tactic

/-! # Strict exterior risk inequalities for the unrestricted fit

See oracle/notes/gap-analytic.md, "A pathwise bound from adjacent merges".
Keep the width penalty when applying the count inequality. The same
Brownian event improves both exterior bounds, including at equality. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free
open MeasureTheory ProbabilityTheory Set Refit Finset
open scoped NNReal ENNReal
universe u
variable {Y : ℝ → ℝ} {d δ L p : ℝ} {B : Bins}

theorem excess_nonneg (hd : 0 < d) (hB : Valid δ L B) : 0 ≤ excess d B := by
  refine sum_nonneg fun _ he => ?_
  have := sub_pos.mpr (hB.1.proper _ he).2.1
  unfold cost
  positivity

/-- Retain the width cost and at least seven ninths of the actual noise. -/
theorem exterior_path (hd : 0 < d) (hδ : 0 < δ) (hp : 0 ≤ p) (hc : Continuous Y)
    (hB : Valid δ L B) (hL : 0 < L) (h : d ≤ δ ∨ d^3/2 ≤ p) :
    d^2/12*L + excess d B/3 + 7/9*noise Y B ≤
      loss Y B + 2/9*deficit Y δ L p B + d^3/18 := by
  have hN := noise_nonneg hB Y
  have he := deficit_nonneg hδ hL.le hp hc hB
  have hw := excess_nonneg hd hB
  have h3 : 0 ≤ d^3 := by positivity
  unfold loss
  rcases h with h|h
  · have ht : (∑ e ∈ B, (e.2-e.1)) = L := by simpa using telescope hB.1 hL.le id
    have hm := Finset.sum_le_sum (s := B) fun e hh => h.trans (hB.2 e hh)
    rw [sum_const,nsmul_eq_mul,ht] at hm
    linarith only [excess_eq hB hL.le d,hw,hN,he,h3,mul_le_mul_of_nonneg_right hm (sq_nonneg d)]
  · obtain ⟨e,hh,_⟩ := hB.1.covers 0 ⟨le_rfl,hL⟩
    have hm : 1 ≤ (B.card:ℝ) := by exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨e,hh⟩)
    have hmerge := (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hm)).trans (Merge.bound hδ hp hc hB hL)
    linarith only [excess_eq hB hL.le d,hmerge]

/-- A strict improvement over the elementary floor and merge bounds.
The same event works for all tunings and all reference widths in K. -/
theorem exterior {K : Set ℝ} (hk : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (W : ℝ≥0 → Ω → ℝ), IsPreBrownianReal W P → (∀ ω, Continuous (W · ω)) →
        (∀ t, Measurable (W t)) → ∀ L : ℝ, A ≤ L →
        ∃ E : Set Ω, MeasurableSet E ∧ 1-A/L ≤ P.real E ∧
        ∀ ω ∈ E, ∀ d ∈ K, ∀ (δ p : ℝ) (B : Bins), 0 < δ → 0 ≤ p → Valid δ L B →
          d ≤ δ ∨ d^3/2 ≤ p →
          (d^2/12+c)*L + 7/9*noise (path W ω) B ≤
            loss (path W ω) B + 5/9*deficit (path W ω) δ L p B + d^3/18 := by
  obtain ⟨c,A,hc,ha,H⟩ := Refit.compact.{u} hk hpos
  refine ⟨c/3,A,by positivity,ha,?_⟩
  intro Ω m P hP W hw hct hm L hL
  let S := {ω | ¬ Holds K L c (path W ω)}
  have hM := measurableSet_toMeasurable P S
  refine ⟨(toMeasurable P S)ᶜ,hM.compl,?_,?_⟩
  · rw [probReal_compl_eq_one_sub hM,Measure.real_def,measure_toMeasurable]
    exact sub_le_sub_left (H W hw hct hm L hL) _
  intro ω hω d hd δ p B hδ hp hB h
  have hg : Holds K L c (path W ω) := by
    by_contra hn
    exact hω (subset_toMeasurable P S hn)
  have he := (hg δ p B hδ hp hB).1 d hd
  linarith only [exterior_path (hpos hd) hδ hp (ListGap.path_continuous hct ω) hB
    (ha.trans_le hL) h,he]

/-- Finite-horizon lower mean bound for the original fit, including when
the tuning and cuts are chosen on the same path. -/
theorem exterior_mean (hd : 0 < d) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (W : ℝ≥0 → Ω → ℝ), IsPreBrownianReal W P → (∀ ω, Continuous (W · ω)) →
        (∀ t, Measurable (W t)) → ∀ L : ℝ, A ≤ L →
        ∀ (δ p : Ω → ℝ) (B : Ω → Bins), (∀ ω, 0 < δ ω) → (∀ ω, 0 ≤ p ω) →
        (∀ ω, Valid (δ ω) L (B ω)) → (∀ ω, d ≤ δ ω ∨ d^3/2 ≤ p ω) →
        Integrable (fun ω => loss (path W ω) (B ω)) P →
        Integrable (fun ω => deficit (path W ω) (δ ω) L (p ω) (B ω)) P →
        (d^2/12+c)*(L-A) ≤ (∫ ω, loss (path W ω) (B ω) ∂P) +
          5/9*(∫ ω, deficit (path W ω) (δ ω) L (p ω) (B ω) ∂P) + d^3/18 := by
  obtain ⟨c,A,hc,ha,H⟩ := exterior.{u} (isCompact_singleton (x := d)) (singleton_subset_iff.mpr hd)
  refine ⟨c,A,hc,ha,?_⟩
  intro Ω m P hP W hw hct hm L hL δ p B hδ hp hB ht hi hj
  obtain ⟨E,hE,hprob,he⟩ := H W hw hct hm L hL
  let r := d^2/12+c
  have hr : 0 < r := by unfold r; positivity
  have hl := ha.trans_le hL
  have hle : r*(L-A) ≤ P.real E * (r*L) := by
    rw [show r*(L-A) = (1-A/L)*(r*L) by field_simp]
    exact mul_le_mul_of_nonneg_right hprob (by positivity)
  have hi' := ((integrable_const (μ := P) (r*L)).indicator hE)
  have hj' := (hi.fun_add (hj.const_mul (5/9))).fun_add (integrable_const (d^3/18))
  have h := integral_mono hi' hj' (by
    intro ω
    have hn := noise_nonneg (hB ω) (path W ω)
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      exact le_trans (le_add_of_nonneg_right (by positivity))
        (he ω hω d rfl _ _ _ (hδ ω) (hp ω) (hB ω) (ht ω))
    rw [indicator_of_notMem hω]
    have hb : 0 ≤ bias (B ω) :=
      sum_nonneg fun _ hv => div_nonneg (pow_nonneg (sub_nonneg.mpr
        ((hB ω).1.proper _ hv).2.1.le) _) (by norm_num)
    have hg := deficit_nonneg (hδ ω) hl.le (hp ω) (ListGap.path_continuous hct ω) (hB ω)
    unfold loss
    positivity)
  rw [integral_indicator hE,setIntegral_const,smul_eq_mul,
    integral_add (hi.fun_add (hj.const_mul (5/9))) (integrable_const _),
    integral_add hi (hj.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul] at h
  exact hle.trans h

end OracleCount.Knot.Free
