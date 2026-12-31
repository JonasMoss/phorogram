module
public import GridCounts.VisitCountMax
public import GridCounts.VisitCountMoment
public import GridCounts.WindowCountTail
import Mathlib.Tactic

/-! # Controlling the maximal local knot count by visits

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The visit bound
can hold almost surely. It must apply simultaneously to all fits for
the same sample, as does the exceptional event in the count tail.
-/

open MeasureTheory Real Filter Asymptotics Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem sample_max_moment {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {G T : ℕ → ℝ} (hL : Tendsto (fun n => G n/T n) atTop atTop)
    (hT : ∀ᶠ n in atTop, 0 < T n)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    {m D E β₀ : ℝ} (hm : 0 < m) (hD : 0 ≤ D) (hE : 0 ≤ E) (hβ : 0 ≤ β₀) :
    ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n in atTop,
      ∀ {a : ℝ} {N : ℕ}, 1 ≤ N → SampleChainGrid f n N a (T n) (G n) m →
        (densLaw f).real (Ioc a (a+N/G n)) ≤ 1/2 → BoundedSlope a (a+N/G n) E f →
        ∀ {K : ℕ}, T n*((a+N/G n)-a) ≤ c*(2:ℝ)^K*(G n/T n)^(-(2:ℝ)/5) →
        ∀ {V : (Fin n → ℝ) → ℝ} {H : ℝ}, Measurable V → (∀ z, 0 ≤ V z) →
          Integrable (fun z => V z ^ 2) (iidLaw (densLaw f) n) →
          (∫ z, V z ^ 2 ∂iidLaw (densLaw f) n) ≤ H →
          (∀ᵐ z ∂iidLaw (densLaw f) n, ∀ x j,
            VisitFit z (T n) (G n) a a (a+N/G n) D β₀ x j →
            ((∑ r ∈ Finset.range K, knotVisits x j a (a+N/G n) (T n)
              (c*(2:ℝ)^r*(G n/T n)^(-(2:ℝ)/5)) : ℕ) : ℝ) ≤ V z) →
          Integrable (fun z => visitMax n (T n) (G n) a a (a+N/G n) D β₀ z ^ 2)
            (iidLaw (densLaw f) n) ∧
          (∫ z, visitMax n (T n) (G n) a a (a+N/G n) D β₀ z ^ 2 ∂iidLaw (densLaw f) n) ≤
            A*(1+H+(log N)^2) := by
  obtain ⟨C,c,hC,hc,hc1,ht⟩ := sample_count_tail (f := f) hL hT hsmall hm hD hE hβ
  obtain ⟨A,hA,hbound⟩ := visit_count_moment hC
  refine ⟨A,c,hA,hc,hc1,?_⟩
  filter_upwards [ht] with n hn
  intro a N hN hgrid hmass hslope K hK V H hV hV0 hVi hH hbudget
  refine hbound (N := N) (by exact_mod_cast hN) (visitMax_meas hgrid.hG)
    visitMax_nonneg hV hV0 hVi hH ?_
  intro s d
  obtain ⟨bad,_,hb,hgood⟩ := hn hgrid hmass hslope s d
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hb
  filter_upwards [hbudget] with z hz
  rintro ⟨hmax,hsmall⟩
  by_contra hbad
  apply hmax.not_ge
  refine visitMax_le hgrid.hG (by positivity) ?_
  rintro x j hfit
  have hv := Nat.cast_le.mp ((hz x j hfit).trans hsmall)
  obtain ⟨q,β,hq,hβ',hx⟩ := hfit
  exact_mod_cast hgood z hbad hq hβ' hx hK hv

end OracleCount.GridCone
