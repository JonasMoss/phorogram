module
public import GridCounts.GMomentLattice
public import GridCounts.GaussMeans
import Mathlib.Tactic

/-! # Gaussian count means at a given slope

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). The constants
for both count moments are fixed before choosing a tolerance for the
law comparison. One choice works for all centers and admissible prices.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

/-- All three comparisons on every nonempty grid. The parameter h
is in units of the natural price Λ^(-6/5). -/
def WindowMeans (f : ℝ → ℝ) (T Λ x R s β₀ η : ℝ) : Prop :=
  ∀ {k : ℕ} {l r h : ℝ} {t : Fin (k+1) → Icc l r} {P : Measure (WindowPath l r)},
    0 < k → 0 ≤ h → 2*h ≤ β₀ → IsProbabilityMeasure P →
    WindowGaussian f l r T P → WindowGrid T Λ x R t →
    MeanBracket (P.map (driftPath f T x s t)) (latticeLaw k f x Λ) Λ s (deriv f x)
      (h*Λ^(-(6:ℝ)/5)) η

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G : ℕ → ℝ}
  {a R δ β₀ η : ℝ} {L : ℝ≥0}

theorem tv_to_means (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hg : SampleRegime cubeTime G) (ha : a < 7/11)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a)
    (hR : 0 ≤ R) (hδ : 0 < δ) (hb : 0 ≤ β₀) (hη : 0 < η) :
    ∃ ε > (0:ℝ), ∀ᶠ n in atTop,
      let T := cubeTime n
      let Λ := G n/T
      ∀ {x s : ℝ}, x ∈ Ioo (0:ℝ) 1 → δ ≤ |deriv f x| →
        GridComparison f T Λ x R δ s ε → WindowMeans f T Λ x R s β₀ η := by
  obtain ⟨D,hD⟩ := visit_density_slope hf
  obtain ⟨B,hB,hdrift⟩ := drift_second hf hp hg ha hG hR
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hD.nonneg) hb
  obtain ⟨A,hA,hlattice⟩ := lattice_second hf hp hl hg ha hG hR hb
  let H := B+A
  let M := 2*H/η
  have hH : 0 < H := add_pos hB hA
  have hM : 0 < M := by unfold M; positivity
  let ε := η/(2*M)
  have he : 0 < ε := by unfold ε; positivity
  have hval : M*ε+H/M = η := by unfold ε M; field_simp; ring
  have hf' := smooth_h1_density hf fun u hu => (hp u hu).le
  refine ⟨ε,he,?_⟩
  filter_upwards [hdrift,hlattice] with n hU hQ
  intro T Λ x s hx hσ hc k l r h t P hk hh hβ hP hpath ht
  have hs : |s| ≤ 2*D := by
    have hclose := ((hc hP hpath ht).2 hσ).1
    have hr : |s/deriv f x| ≤ 2 := by
      rw [abs_le] at hclose ⊢
      constructor <;> linarith
    rw [abs_div,div_le_iff₀ (hδ.trans_le hσ)] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left (hD.bound x hx) (by norm_num))
  have hΛ := ht.mesh
  rw [← hval]
  refine hc.means hδ hσ hk (by positivity) hpath ht hM ?_ ?_
  · rw [hpath.drift_law hf' ht,← neg_mul]
    have hprice : |-h| ≤ β₀ := by rw [abs_neg,abs_of_nonneg hh]; linarith
    exact (hU ht hk hs hprice).trans (le_add_of_nonneg_right hA.le)
  · rw [← mul_assoc]
    have hprice : |-2*h| ≤ β₀ := by rw [neg_mul,abs_neg,abs_of_nonneg (by positivity)]; exact hβ
    exact (hQ ht hk hx hprice).trans (le_add_of_nonneg_left hB.le)

end OracleCount.GridCone
