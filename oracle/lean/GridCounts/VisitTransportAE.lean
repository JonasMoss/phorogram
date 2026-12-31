module
public import GridCounts.VisitTransport
import Mathlib.Tactic

/-! # Pulling simultaneous events back to the observed sample

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Even if a
simultaneous assertion on a linear sample has no known measurability,
it pulls back together with the three count hypotheses used in the
curve contact argument.
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visitTransport_ae {n : ℕ} {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {m : ℝ} (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ u ∈ Icc (0:ℝ) 1, m ≤ f u)
    {P : (Fin n → ℝ) → Prop} (hP : ∀ᵐ X ∂iidLaw linearLaw n, P X) :
    ∀ᵐ z ∂iidLaw (densLaw f) n, let X := visitTransport f z
      (∀ t ∈ Icc (0:ℝ) 1, countIn (Ioc 0 (visitClock f t)) (sampleTimes n X) =
        countIn (Ioc 0 t) (draw n z)) ∧
      Function.Injective (sampleTimes n X).2 ∧
      (∀ i, 0 < (sampleTimes n X).2 i) ∧ P X := by
  have h : ∀ᵐ X ∂iidLaw linearLaw n, Function.Injective (sampleTimes n X).2 ∧
      (∀ i, 0 < (sampleTimes n X).2 i) ∧ P X := by
    filter_upwards [hP,sampleTimes_injective n,linearLaw_pi_interior n] with X hx hi hp
    refine ⟨hi,fun i => ?_,hx⟩
    change 0 < cdf (X i)
    have hxi := (hp i).1
    unfold cdf
    positivity
  exact (visitTransport_counts hf hm hl n).and ((visitTransport_law f n).quasiMeasurePreserving.ae h)

end OracleCount.GridCone
