module
public import GridCounts.GaussBracket
public import GridCounts.GMomentGrid
public import GridCounts.GaussReflected
import Mathlib.Tactic

/-! # Uniform mean comparisons subject to two count moments

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). The constant
B is chosen before the tolerance and sample size. GMomentDrift and GMomentLattice supply
uniform bounds at the two negative prices.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem WindowGrid.read {k : ℕ} {l r T Λ x R : ℝ} {t : Fin (k+1) → Icc l r}
    (ht : WindowGrid T Λ x R t) (z : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    readGrid Λ z (T*((t i).val-l)) = z i := by
  rw [ht.coord,readGrid_knot ht.mesh]

theorem GridComparison.means {f : ℝ → ℝ} {T Λ x R δ s ε B M p : ℝ}
    {k : ℕ} {l r : ℝ} {t : Fin (k+1) → Icc l r} {P : Measure (WindowPath l r)}
    [hP : IsProbabilityMeasure P] (h : GridComparison f T Λ x R δ s ε)
    (hδ : 0 < δ) (hσ : δ ≤ |deriv f x|) (hk : 0 < k) (hp : 0 ≤ p)
    (hpath : WindowGaussian f l r T P) (ht : WindowGrid T Λ x R t) (hM : 0 < M) :
    let U := P.map (driftPath f T x s t)
    let Q := latticeLaw k f x Λ
    binMoment U Λ s (-p) 2 ≤ B → binMoment Q Λ (deriv f x) (-2*p) 2 ≤ B →
      MeanBracket U Q Λ s (deriv f x) p (M*ε+B/M) := by
  intro U Q hU hQ
  have hme := measurable_driftPath f T x s t
  have : IsProbabilityMeasure U :=
    (Measure.isProbabilityMeasure_map_iff hme.aemeasurable).mpr hP
  obtain ⟨hclose,hgrid⟩ := (h hP hpath ht).2 hσ
  refine mean_bracket hk ht.mesh hp (abs_pos.mp (hδ.trans_le hσ)) hclose ?_ hU hQ hM
  intro E hE
  have hme' : Measurable (fun z : Fin (k+1) → ℝ => |deriv f x/s| • z) := by fun_prop
  unfold U
  rw [map_measureReal_apply hme (hme' hE)]
  exact hgrid E hE

/-- A fixed bound at the two subsidy prices suffices, uniformly over
every positive window size and every price meeting those bounds. -/
theorem ReflectedGridTV.means {f : ℝ → ℝ} {G b : ℕ → ℝ} {ζ R δ B η : ℝ}
    (h : ReflectedGridTV f b G ζ R δ) (hδ : 0 < δ) (hb : 0 < B) (hη : 0 < η) :
    ∀ᶠ n in atTop,
      ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ 8/(n:ℝ) ∧
        ∀ X ∉ bad, ∀ {x : ℝ} {χ : ℝ → ℝ}, x ∈ Icc ζ (1-ζ) → LocalCutoff ζ x χ →
          δ ≤ |deriv f x| →
          let T := cubeTime n
          let Λ := G n/T
          let s := cutSlope χ (b n) x X
          ∀ {k : ℕ} {l r p : ℝ} {t : Fin (k+1) → Icc l r} {P : Measure (WindowPath l r)},
            0 < k → 0 ≤ p → IsProbabilityMeasure P → WindowGaussian f l r T P →
            WindowGrid T Λ x R t →
            let U := P.map (driftPath f T x s t)
            let Q := latticeLaw k f x Λ
            binMoment U Λ s (-p) 2 ≤ B → binMoment Q Λ (deriv f x) (-2*p) 2 ≤ B →
            MeanBracket U Q Λ s (deriv f x) p η := by
  let M := 2*B/η
  have hM : 0 < M := by unfold M; positivity
  let ε := η/(2*M)
  have he : 0 < ε := by unfold ε; positivity
  have hval : M*ε+B/M = η := by unfold ε M; field_simp; ring
  filter_upwards [h ε he] with n hn
  obtain ⟨bad,hm,hw,hs⟩ := hn
  refine ⟨bad,hm,hw,?_⟩
  intro X hX x χ hx hc hσ T Λ s k l r p t P hk hp hP hpath ht U Q hU hQ
  rw [← hval]
  exact GridComparison.means (hs X hX hx hc) hδ hσ hk hp hpath ht hM hU hQ

end OracleCount.GridCone
