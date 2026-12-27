module
public import GridCounts.ConeSample
public import GridCounts.ConeLinear
public import GridCounts.ConeGaussian
public import GridCounts.ConeReplace
public import GridCounts.ConeSplit

/-!
# Near ties at the minimum and exact replacement

The two local estimates in oracle/notes/ratio-one-general.md, §3, Lemma 1.
* `empirical_poisson_cone`, `empirical_fixed_cone`, `gaussian_cone`: no nearby
  competitor at an interior minimum, up to an explicit probability bound.
* `complete_cone`: intersect with a tube event that controls distant sites.
* `exact_replacement`: a deterministic implication once the two outer
  neighbours meet the hypotheses in `Flank`.

The tube probability and the preliminary comparisons forcing the two
neighbours are separate paper arguments.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {N M : ℕ} {A : ℝ}

/-- Gaussian increments in standard step units. -/
theorem gaussian_cone (hm : ∀ j, Measurable (step X j)) (hi : iIndepFun (step X) μ)
    (hw : ∀ a b, a < b → b ≤ N →
      HasLaw (X b - X a) (gaussianReal 0 ((b-a : ℕ) : ℝ≥0)) μ)
    (hM : 0 < M) (hN : 128*M ≤ N) (hA : 0 ≤ A) :
    μ.real (badTip X N M A) ≤ 800*(96*(2:ℝ)^2)^5*(A*√M) := by
  have w := (gaussian_walk_inputs hm hi hw).coneInputs (by omega)
  simpa only [add_zero] using w.cone_bound hM hN hA

/-- No independence is assumed between the coarse tube event E and the
path inside the omitted radius. The same minimum works for all sites. -/
theorem complete_cone {E : Set Ω} {p ε : ℝ}
    (hp : p ≤ μ.real E) (herr : μ.real (badTip X N M A) ≤ ε)
    (he : ∀ ω ∈ E, ∃ i : ℕ, N ≤ 4*i ∧ 4*i ≤ 3*N ∧
      (∀ k ≤ N, X i ω ≤ X k ω) ∧
      ∀ j ≤ N, M < Nat.dist i j → X i ω + A * (Nat.dist i j : ℝ) < X j ω) :
    p - ε ≤ μ.real {ω | ω ∈ E ∧ ∃ i : ℕ, N ≤ 4*i ∧ 4*i ≤ 3*N ∧
      ∀ j ≤ N, i ≠ j → X i ω + A * (Nat.dist i j : ℝ) < X j ω} := by
  rw [sub_le_iff_le_add]
  refine hp.trans (le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans (add_le_add le_rfl herr)))
  intro ω hω
  obtain ⟨i,hl,hr,hmin,hfar⟩ := he ω hω
  by_cases hb : ω ∈ badTip X N M A
  · exact Or.inr hb
  refine Or.inl ⟨hω,i,hl,hr,?_⟩
  intro j hj hne
  rcases lt_or_ge M (Nat.dist i j) with h|h
  · exact hfar j hj h
  exact lt_of_not_ge fun hn => hb ⟨i,j,hl,hr,hj,hne,h,hmin,hn⟩

/-- Amplify local successes. The truncated failures F are independent.
Failures of the distant guards G need no independence whatsoever. -/
theorem repeat_windows {r : ℕ} {F G : Fin r → Set Ω} {p q : ℝ}
    (hi : iIndepSet F μ) (hf : ∀ j, μ.real (F j) ≤ 1-p)
    (hg : ∀ j, μ.real (G j) ≤ q) {miss : Set Ω}
    (h : ∀ ω ∈ miss, ∀ j, ω ∈ F j ∨ ω ∈ G j) :
    μ.real miss ≤ exp (-(r:ℝ)*p) + r*q := by
  have sub : miss ⊆ (⋂ j ∈ (Finset.univ : Finset (Fin r)), F j) ∪ (⋃ j, G j) := by
    intro ω hω
    by_cases he : ω ∈ ⋃ j, G j
    · exact Or.inr he
    refine Or.inl (mem_iInter₂.mpr fun j _ => (h ω hω j).resolve_right ?_)
    exact fun hj => he (mem_iUnion.mpr ⟨j,hj⟩)
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [measureReal_def, hi.meas_biInter, ENNReal.toReal_prod, neg_mul, ← mul_neg, exp_natCast_mul]
    calc
      _ ≤ ∏ _j : Fin r, exp (-p) := by
        refine Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun j _ => ?_)
        exact (hf j).trans (by linarith [add_one_le_exp (-p)])
      _ = _ := by simp
  · refine (measureReal_iUnion_fintype_le _).trans ?_
    exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hg j)).trans (by simp)

end OracleCount.GridCone
