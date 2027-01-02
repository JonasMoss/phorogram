module

public import HaarRisk.KnotMerge
public import HaarRisk.KnotRefit
import Mathlib.Tactic

/-! # Expected loss on a fresh Brownian path

See oracle/notes/knot-noise.md, "A uniform gap for independent refitting".
The training path determines all the cuts. Integrate the loss first on a
separate probability space for the new heights, then on the training space. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free.Refit
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
universe u v
variable {Ξ : Type v} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {V : ℝ≥0 → Ξ → ℝ}

omit [IsProbabilityMeasure Q] in
private theorem bin_noise (hv : IsPreBrownianReal V Q) {l r : ℝ} (hl : 0 ≤ l) (hr : l < r) :
    (∫ ξ, energy (fun x => path V ξ x - x^2/2) l r ∂Q) = 1 := by
  let a := nnDist (r.toNNReal:ℝ) (l.toNNReal:ℝ)
  have ha : (a:ℝ) = r-l := by
    unfold a
    rw [← dist_nnDist, Real.dist_eq,
      Real.coe_toNNReal _ (hl.trans hr.le), Real.coe_toNNReal _ hl, abs_of_pos (sub_pos.mpr hr)]
  have h : (∫ z : ℝ, z^2 ∂gaussianReal 0 a) = (a:ℝ) := by
    have h' := variance_fun_id_gaussianReal (μ := 0) (v := a)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h'
    simpa using h'
  have hx := (hv.hasLaw_sub r.toNNReal l.toNNReal).integral_comp
    (f := fun x => x^2) (by fun_prop)
  simp only [energy,path,add_sub_cancel_right,integral_div]
  exact (congrArg (· / (r-l)) (hx.trans (h.trans ha))).trans (div_self (sub_pos.mpr hr).ne')

/-- With the bins frozen, evaluation on a fresh path has exactly the
conditional cost used by the width bound. -/
theorem fresh (hv : IsPreBrownianReal V Q) {δ L : ℝ} {B : Bins} (hB : Valid δ L B) :
    (∫ ξ, loss (path V ξ) B ∂Q) = refit B := by
  let f (e : ℝ × ℝ) (ξ : Ξ) := energy (fun x => path V ξ x - x^2/2) e.1 e.2
  have h (e) (he : e ∈ B) : (∫ ξ, f e ξ ∂Q) = 1 :=
    bin_noise hv (hB.1.proper e he).1 (hB.1.proper e he).2.1
  have hi (e) (he : e ∈ B) := integrable_of_integral_eq_one (h e he)
  change (∫ ξ, bias B + ∑ e ∈ B, f e ξ ∂Q) = bias B + B.card
  rw [integral_add (integrable_const _) (integrable_finsetSum B hi),
    integral_const,probReal_univ,one_smul,integral_finsetSum B hi,
    sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one]

/-- The strict gap with both probability spaces explicit. The new Brownian
motion requires only the increment laws, no path regularity. -/
theorem fresh_mean {d : ℝ} (hd : 0 < d) (hd3 : d^3 = 6) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (W : ℝ≥0 → Ω → ℝ), IsPreBrownianReal W P → (∀ ω, Continuous (W · ω)) →
        (∀ t, Measurable (W t)) → ∀ L : ℝ, A ≤ L →
        ∀ (δ p : Ω → ℝ) (B : Ω → Bins), (∀ ω, 0 < δ ω) → (∀ ω, 0 ≤ p ω) →
        (∀ ω, Valid (δ ω) L (B ω)) → Measurable (fun ω => refit (B ω)) →
        ∀ {Ξ : Type v} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
          (V : ℝ≥0 → Ξ → ℝ), IsPreBrownianReal V Q →
        ENNReal.ofReal ((3/(2*d)+c)*(L-A)) ≤
          (∫⁻ ω, ENNReal.ofReal (∫ ξ, loss (path V ξ) (B ω) ∂Q) ∂P) +
          ∫⁻ ω, ENNReal.ofReal (deficit (path W ω) (δ ω) L (p ω) (B ω)) ∂P := by
  obtain ⟨c,A,hc,ha,H⟩ := independent_mean.{u} hd hd3
  refine ⟨c,A,hc,ha,?_⟩
  intro Ω m P hP W hw hct hm L hL δ p B hδ hp hB hb Ξ m' Q hQ V hv
  simp_rw [fun ω => fresh hv (hB ω)]
  exact H W hw hct hm L hL δ p B hδ hp hB hb

/-- For the original fit any failure of a strict gap would require
a negative mean noise excess of order L. No sign assumption is made. -/
theorem reuse_mean {d : ℝ} (hd : 0 < d) (hd3 : d^3 = 6) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (W : ℝ≥0 → Ω → ℝ), IsPreBrownianReal W P → (∀ ω, Continuous (W · ω)) →
        (∀ t, Measurable (W t)) → ∀ L : ℝ, A ≤ L →
        ∀ (δ p : Ω → ℝ) (B : Ω → Bins), (∀ ω, 0 < δ ω) → (∀ ω, 0 ≤ p ω) →
        (∀ ω, Valid (δ ω) L (B ω)) →
        Integrable (fun ω => loss (path W ω) (B ω)) P →
        Integrable (fun ω => noise (path W ω) (B ω) - (B ω).card) P →
        Integrable (fun ω => deficit (path W ω) (δ ω) L (p ω) (B ω)) P →
        (3/(2*d)+c)*(L-A) + (∫ ω, noise (path W ω) (B ω) - (B ω).card ∂P) ≤
          (∫ ω, loss (path W ω) (B ω) ∂P) +
          ∫ ω, deficit (path W ω) (δ ω) L (p ω) (B ω) ∂P := by
  obtain ⟨c,A,hc,ha,H⟩ := independent.{u} hd hd3
  refine ⟨c,A,hc,ha,?_⟩
  intro Ω m P hP W hw hct hm L hL δ p B hδ hp hB hi hn hj
  obtain ⟨E,hE,hprob,he⟩ := H W hw hct hm L hL
  let r := 3/(2*d)+c
  have hr : 0 < r := by unfold r; positivity
  have hl := ha.trans_le hL
  have hle : r*(L-A) ≤ P.real E * (r*L) := by
    rw [show r*(L-A) = (1-A/L)*(r*L) by field_simp]
    exact mul_le_mul_of_nonneg_right hprob (by positivity)
  have hs := (integrable_const (μ := P) (r*L)).indicator hE
  have h := integral_mono (hs.fun_add hn) (hi.fun_add hj) (by
    intro ω
    dsimp only
    have hb : 0 ≤ bias (B ω) :=
      sum_nonneg fun _ hv => div_nonneg (pow_nonneg (sub_nonneg.mpr
        ((hB ω).1.proper _ hv).2.1.le) _) (by norm_num)
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have hfit := he ω hω _ _ _ (hδ ω) (hp ω) (hB ω)
      unfold refit at hfit
      unfold loss r
      linarith only [hfit]
    rw [Set.indicator_of_notMem hω]
    have hg := deficit_nonneg (hδ ω) hl.le (hp ω) (ListGap.path_continuous hct ω) (hB ω)
    unfold loss
    linarith only [hg,hb, Nat.cast_nonneg (α := ℝ) (B ω).card])
  rw [integral_add hs hn,integral_add hi hj,integral_indicator hE,setIntegral_const,
    smul_eq_mul] at h
  exact (add_le_add_left hle _).trans h

end OracleCount.Knot.Free.Refit
