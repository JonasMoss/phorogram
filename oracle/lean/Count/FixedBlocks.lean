module

public import Count.Blocks
public import Count.Success
public import Count.FixedSample
public import Count.LocalCrossing

/-! A lower tail on disjoint windows. Independence is used only under
the Poisson law. Conditioning then transfers the single failure event. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

/-- Simultaneous success on a positive fraction of disjoint windows. -/
theorem fixed_sample_windows :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, ∀ a b : Fin m → ℝ,
      (∀ i, 0 < b i) →
      Pairwise (fun i j => Disjoint (Ioc (a i) (a i + b i)) (Ioc (a j) (a j + b j))) →
      ∀ p : ℝ, 0 < p → ∀ G : Fin m → Set Batch,
      (∀ i, MeasurableSet[windowField (a i) (b i)] (G i)) →
      (∀ i, p ≤ (poissonSample uniformTime n).real (G i)) →
      ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
        (iidLaw linearLaw n).real Eᶜ ≤ C * √n * exp (-(p/4) * m) ∧
        ∀ x ∈ E, ∃ s : Finset (Fin m), p/4 * m ≤ (s.card : ℝ) ∧
          ∀ i ∈ s, sampleTimes n x ∈ G i := by
  obtain ⟨C,hC,h⟩ := fixed_sample_failure
  refine ⟨C,hC,?_⟩
  intro n hn m a b hb hd p hp G hg hprob
  let Z (w : Batch) := Finset.univ.filter fun i => w ∈ G i
  let B := {w | ((Z w).card:ℝ) < p/4 * m}
  have hm (i) : MeasurableSet (G i) := windowField_le (hb i) _ (hg i)
  have hz : Measurable (fun w => ((Z w).card:ℝ)) := by
    have he : (fun w => ((Z w).card:ℝ)) =
        (fun w => ∑ i, (G i).indicator (fun _ => (1:ℝ)) w) := by
      funext w
      simp [Z, Set.indicator]
    rw [he]
    exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator (hm i))
  have hB : MeasurableSet B := measurableSet_lt hz measurable_const
  have hf : (poissonSample uniformTime n).real B ≤ exp (-(p/4) * m) := by
    simpa only [Fintype.card_fin] using
      few_successes hp hm hprob (window_events_independent n hb hd hg)
  refine ⟨(sampleTimes n ⁻¹' B)ᶜ, ((measurable_sampleTimes n) hB).compl,?_,?_⟩
  · rw [compl_compl]
    exact (h n hn B hB).trans (mul_le_mul_of_nonneg_left hf (by positivity))
  · intro x hx
    exact ⟨Z (sampleTimes n x),le_of_not_gt hx, fun i hi => (Finset.mem_filter.mp hi).2⟩

/-- Fixed-sample robust crossings for all small curves on each successful window.
The constants do not depend on the number or positions of the windows. -/
theorem fixed_sample_crossings :
    ∃ C η β ε₀ : ℝ, 1 ≤ C ∧ 0 < η ∧ 0 < β ∧ 0 < ε₀ ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, ∀ a b ε : Fin m → ℝ,
      (∀ i, 0 ≤ a i) → (∀ i, 0 < b i) → (∀ i, a i + b i ≤ 1) →
      Pairwise (fun i j => Disjoint (Ioc (a i) (a i + b i)) (Ioc (a j) (a j + b j))) →
      (∀ i, 0 < ε i) → (∀ i, ε i ≤ 1) → (∀ i, (n:ℝ)*b i = 1/(ε i)^2) →
      (∀ i, ε i < ε₀) →
      ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
        (iidLaw linearLaw n).real Eᶜ ≤ C * √n * exp (-(m:ℝ)/2048) ∧
        ∀ x ∈ E, ∃ s : Finset (Fin m), (m:ℝ)/2048 ≤ (s.card : ℝ) ∧
          ∀ i ∈ s, GoodCrossings η β (ε i) (windowJumps (a i) (b i) (sampleTimes n x)) := by
  obtain ⟨η,β,ε₀,hη,hβ,hε,h⟩ := window_crossings
  obtain ⟨C,hC,hw⟩ := fixed_sample_windows
  refine ⟨C,η,β,ε₀,hC,hη,hβ,hε,?_⟩
  intro n hn m a b ε ha hb hab hd he he' hr hs
  choose G hg hp hG using fun i => h n (a i) (b i) (ε i) (ha i) (hb i) (hab i)
    (he i) (he' i) (by simpa using hr i) (hs i)
  obtain ⟨E,hE,hfail,hsucc⟩ :=
    hw n hn m a b hb hd (1/512) (by norm_num) G hg hp
  refine ⟨E,hE,?_,?_⟩
  · rwa [show -(1/512/4:ℝ) * m = -(m:ℝ)/2048 by ring] at hfail
  · intro x hx
    obtain ⟨s,hcard,hgood⟩ := hsucc x hx
    exact ⟨s,by linarith only [hcard],fun i hi => hG i _ (hgood i hi)⟩

end OracleCount
