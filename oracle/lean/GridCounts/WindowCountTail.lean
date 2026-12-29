module
public import GridCounts.WindowVisits
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic

/-! # From visited cells to the sample knot count

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Outside a
single event of exponentially small probability when d dominates s
and log N, a knot count above d+1 requires more than s visits summed
over the indicated scales. The fit may extend past both endpoints.
-/

open MeasureTheory ProbabilityTheory Real Filter Asymptotics Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem BestPath.run_of_count {x : ℕ → ℝ} {j d : ℕ} {a b : ℝ}
    {Z : Set ℝ} {F : ℝ → ℝ → ℝ} (hx : BestPath Z F x j)
    (h : d+1 < (x '' Iic j ∩ Icc a b).ncard) :
    ∃ i, i+d+1 ≤ j ∧ a ≤ x i ∧ x (i+d+1) ≤ b := by
  let I := Iic j ∩ x ⁻¹' Icc a b
  have hf : I.Finite := (finite_Iic j).inter_of_left _
  have he : I.Nonempty := by
    obtain ⟨_,⟨k,hk,rfl⟩,hu⟩ := (ncard_pos (((finite_Iic j).image x).inter_of_left _)).mp
      ((Nat.succ_pos _).trans h)
    exact ⟨k,hk,hu⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image I id hf he
  have hu : ∃ k ∈ I, i+d+1 ≤ k := by
    by_contra! hn
    have hs : x '' Iic j ∩ Icc a b ⊆ x '' Icc i (i+d) := by
      rintro _ ⟨⟨k,hk,rfl⟩,hxk⟩
      have hki : k ∈ I := ⟨hk,hxk⟩
      exact ⟨k,⟨hmin k hki,Nat.le_of_lt_succ (hn k hki)⟩,rfl⟩
    have hle := (ncard_le_ncard hs ((finite_Icc _ _).image _)).trans
      (ncard_image_le (finite_Icc _ _))
    rw [ncard_Icc_nat] at hle
    omega
  obtain ⟨k,hk,hle⟩ := hu
  exact ⟨i,hle.trans hk.1,hi.2.1,(hx.ordered hle hk.1).trans hk.2.2⟩

/-- Uniform in the target, the price, the fitted interval, all ties
and the choice of the last scale K. -/
theorem sample_count_tail {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {G T : ℕ → ℝ} (hL : Tendsto (fun n => G n/T n) atTop atTop)
    (hT : ∀ᶠ n in atTop, 0 < T n)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    {m D E β₀ : ℝ} (hm : 0 < m) (hD : 0 ≤ D) (hE : 0 ≤ E) (hβ : 0 ≤ β₀) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n in atTop,
      ∀ {a : ℝ} {N : ℕ}, SampleChainGrid f n N a (T n) (G n) m →
        (densLaw f).real (Ioc a (a+N/G n)) ≤ 1/2 → BoundedSlope a (a+N/G n) E f →
        ∀ s d : ℕ, ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧
          (iidLaw (densLaw f) n).real bad ≤
            C * (N:ℝ)^2 * (√N * exp (log 16 * ((2*s:ℕ):ℝ) - 2*d)) ∧
          ∀ z ∉ bad, ∀ {q : ℝ → ℝ} {β : ℝ} {x : ℕ → ℝ} {j K : ℕ},
            BoundedSlope a (a+N/G n) D q → |β| ≤ β₀ →
            BestPath (latticeSites a (1/G n))
              (histogramFee (observedMass n (draw n z)) q (samplePrice n (T n) (G n) β)) x j →
            let width := fun r : ℕ => c*(2:ℝ)^r*(G n/T n)^(-(2:ℝ)/5)
            T n*((a+N/G n)-a) ≤ width K →
            (∑ r ∈ Finset.range K, knotVisits x j a (a+N/G n) (T n) (width r)) ≤ s →
            (x '' Iic j ∩ Icc a (a+N/G n)).ncard ≤ d+1 := by
  obtain ⟨C,c,hC,hc,hc1,hr⟩ := sample_run_tail (f := f) hL hT hsmall hm hD hE hβ
  refine ⟨C,c,hC,hc,hc1,?_⟩
  filter_upwards [hr] with n hn
  intro a N h hp hf s d
  obtain ⟨bad,hbad,he,hall⟩ := hn h hp hf (2*s) d
  refine ⟨bad,hbad,he,?_⟩
  intro z hz q β x j K hq hβ' hx width hK hv
  by_contra! hh
  obtain ⟨i,hi,hl,hu⟩ := hx.run_of_count hh
  obtain ⟨k,hcut,hk⟩ := hx.run_levels hi hl hu h.hT h.hG hc hK
  exact (hall z hz hq hβ' hx hi hl hu k hcut).not_ge
    (hk.trans (Nat.mul_le_mul_left 2 hv))

end OracleCount.GridCone
