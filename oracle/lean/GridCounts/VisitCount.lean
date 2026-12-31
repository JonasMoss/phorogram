module
public import GridCounts.VisitBudget
public import GridCounts.VisitCountMaxMoment
import Mathlib.Tactic

/-! # Maximal knot counts on bounded intervals

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The square of
the maximal count has expectation O((G/T)^(2/5)) uniformly over
intervals of bounded natural length with lattice endpoints.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Asymptotics

theorem sample_count_second {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {T G : ℕ → ℝ} (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    {m M D E β₀ R : ℝ} (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hu : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hβ : 0 ≤ β₀) (hR : 1 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ {a : ℝ} {N : ℕ}, 1 ≤ N →
      0 ≤ a → a+N/G n ≤ 1 → T n*((a+N/G n)-a) ≤ R →
      (densLaw f).real (Ioc a (a+N/G n)) ≤ 1/2 → BoundedSlope a (a+N/G n) E f →
      Integrable (fun z => visitMax n (T n) (G n) a a (a+N/G n) D β₀ z ^ 2)
        (iidLaw (densLaw f) n) ∧
      (∫ z, visitMax n (T n) (G n) a a (a+N/G n) D β₀ z ^ 2 ∂iidLaw (densLaw f) n) ≤
        (B*(G n/T n)^((1:ℝ)/5))^2 := by
  have hM := (hl 0 (left_mem_Icc.mpr zero_le_one)).trans (hu 0 (left_mem_Icc.mpr zero_le_one))
  obtain ⟨A,c,hA,hc,_,hmax⟩ := sample_max_moment (f := f) h.fine h.root hsmall hm hD hE hβ
  obtain ⟨H,hH,hbud⟩ := visit_budget (D := D) (E := E) hm hM hR hβ
  obtain ⟨B,hB,hrate⟩ := visit_rate hR hc hA hH
  refine ⟨B,hB,?_⟩
  filter_upwards [hmax,h.root,h.size,h.cube,h.fine.eventually_ge_atTop 1,
    h.visit_thresholds hm hc M R] with n hmax ht hg hn hgrid hscale
  intro a N hN ha hb hsize hmass hs
  have hdata : VisitData f n (T n) (G n) a (a+N/G n) m M E R :=
    ⟨hf,hm,hl,hu,hs,ha,hb,le_add_of_nonneg_right (by positivity),ht,hg,hn,hgrid,hsize⟩
  obtain ⟨K,V,hK,hv,h0,hi,hb',ha'⟩ := hbud (a := a) (w := c*(G n/T n)^(-(2:ℝ)/5))
    hdata hscale.1 (by positivity) hscale.2
  have he (r : ℕ) : c*(2:ℝ)^r*(G n/T n)^(-(2:ℝ)/5) =
      (2:ℝ)^r*(c*(G n/T n)^(-(2:ℝ)/5)) := by ring
  obtain ⟨hint,hmom⟩ := hmax (a := a) (K := K) hN ⟨hf,hm,hl,ha,hb,ht,hg,hn⟩ hmass hs
    (by rw [he]; exact hK) hv h0 hi hb' (by simp_rw [he]; exact ha')
  refine ⟨hint,hmom.trans (hrate _ hgrid N hN ?_)⟩
  calc
    (N:ℝ)/(G n/T n) = T n*((a+N/G n)-a) := by field_simp; ring
    _ ≤ R := hsize

end OracleCount.GridCone
