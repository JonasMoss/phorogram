module
public import GridCounts.ConeSample
public import GridCounts.ConeLinear
public import GridCounts.ConeGaussian
public import GridCounts.ConeReplace
public import GridCounts.ConeSplit
public import GridCounts.ConeTrial
public import GridCounts.ConeMesh
public import GridCounts.ConeRegions
public import GridCounts.ConeTracks
public import GridCounts.ConeLocal

/-!
# Exact common knots on a grid

Lemma 1 of oracle/notes/ratio-one-general.md, §3.
* The cone estimates control near ties at an interior minimum.
* A successful trial gives one path event for every choice of target and
  price. ReferenceSpike.common_knot applies it to integrated histogram loss.
* Trial.miss_bound amplifies independent local trials and allows dependent
  distant guards. The positive probability of a coarse trial is an input.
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

namespace Trial
variable {r : ℕ} {T : Fin r → Trial Ω} {p ε q : ℝ}

/-- From a coarse event of probability at least p and a near-tie error ε
to the actual joint failure event. Only the truncated failures must be
independent. -/
theorem miss_bound (hi : iIndepSet (fun j => (T j).localFail) μ)
    (hc : ∀ j, μ.real (T j).coarseᶜ ≤ 1-p)
    (he : ∀ j, μ.real (badTip (T j).walk (T j).N (T j).M (T j).slope) ≤ ε)
    (hg : ∀ j, μ.real (T j).guardFail ≤ q) :
    μ.real (miss T) ≤ exp (-(r:ℝ)*(p-ε)) + r*q := by
  refine repeat_windows hi (fun j => ?_) hg (fun _ h => miss_subset h)
  exact (measureReal_union_le _ _).trans (by linarith only [hc j, he j])

/-- For Gaussian trials the error has no lattice term. -/
theorem gaussian_miss (hi : iIndepSet (fun j => (T j).localFail) μ)
    (hc : ∀ j, μ.real (T j).coarseᶜ ≤ 1-p) (hg : ∀ j, μ.real (T j).guardFail ≤ q)
    (hm : ∀ j k, Measurable (step (T j).walk k))
    (hind : ∀ j, iIndepFun (step (T j).walk) μ)
    (hw : ∀ j a b, a < b → b ≤ (T j).N →
      HasLaw ((T j).walk b - (T j).walk a) (gaussianReal 0 ((b-a : ℕ) : ℝ≥0)) μ)
    (hM : ∀ j, 0 < (T j).M) (hN : ∀ j, 128*(T j).M ≤ (T j).N)
    (he : ∀ j, 800*(96*(2:ℝ)^2)^5*((T j).slope*√(T j).M) ≤ ε) :
    μ.real (miss T) ≤ exp (-(r:ℝ)*(p-ε)) + r*q := by
  refine miss_bound hi hc (fun j => ?_) hg
  exact (gaussian_cone (hm j) (hind j) (hw j) (hM j) (hN j)
    (T j).slope_nonneg).trans (he j)

/-- Pay for conditioning once, on the whole failure event. The recorded
window can contain every trial, its guards and intermediate grid points. -/
theorem fixed_miss (P : Measure ℝ) [IsProbabilityMeasure P] (B : ℝ) (hB : 1 ≤ B) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 ≤ D ∧
    ∀ {n L r : ℕ} {grid : ℕ → ℝ} {T : Fin r → Trial Batch}
      {g : Fin r → ℕ → ℝ} {c : Fin r → ℝ} {p ε q : ℝ},
    0 < n → Monotone grid → P.real (Ioc (grid 0) (grid L)) ≤ 1/2 →
    (∀ a b : Batch, (∀ k ≤ L, countIn (Ioc (grid 0) (grid k)) a =
      countIn (Ioc (grid 0) (grid k)) b) → ∀ j, EqOn ((T j).path a) ((T j).path b) (T j).grid) →
    iIndepSet (fun j => (T j).localFail) (poissonSample P n) →
    (∀ j, (poissonSample P n).real (T j).coarseᶜ ≤ 1-p) →
    (∀ j, (poissonSample P n).real (T j).guardFail ≤ q) →
    (∀ j, (T j).walk = empirical P n (g j) (c j)) →
    (∀ j, Monotone (g j)) → (∀ j, 0 < c j) → (∀ j, c j ≤ 1) →
    (∀ j, ComparableMass P n (T j).N (g j) (c j) B) →
    (∀ j, 0 < (T j).M) → (∀ j, 128*(T j).M ≤ (T j).N) →
    (∀ j, D*((T j).slope*√(T j).M + c j) ≤ ε) →
    (iidLaw P n).real (draw n ⁻¹' miss T) ≤ C * (exp (-(r:ℝ)*(p-ε)) + r*q) := by
  obtain ⟨C,hC,htrans⟩ := local_sample_transfer P
  obtain ⟨D,hD,hcone⟩ := empirical_poisson_cone B hB
  refine ⟨C,D,hC,hD,?_⟩
  intro n L r grid T g c p ε q hn hgrid hhalf hrec hi hc hg hw hm hpos hone hv hM hN he
  refine (htrans hn hgrid hhalf (miss T) ?_).trans
    (mul_le_mul_of_nonneg_left (miss_bound hi hc (fun j => ?_) hg) (by linarith))
  · apply miss_meas (L := L)
    intro a b h
    apply hrec a b
    intro k hk
    simpa only [min_eq_left hk] using h k hk
  · rw [hw j]
    exact (hcone (hm j) (hpos j) (hone j) (hv j) (hM j) (hN j)
      (T j).slope_nonneg).trans (he j)

/-- Absorb the number of guards in a smaller exponent. The trial count
and guard radius both grow on the scale of the square root of d. C is the
conditioning constant, or one before conditioning. -/
theorem sqrt_rate {d R t a b c C m p : ℝ} {r : ℕ}
    (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p) (ht : 0 < t)
    (hlo : a * √d ≤ r) (hhi : (r:ℝ) ≤ b * R) (hR : c * √d ≤ R)
    (hm : m ≤ C * (exp (-(r:ℝ)*p) + r * (4 * exp (-t*(31+R/2))))) :
    0 < min (a*p) (t*c/4) ∧
    m ≤ C * (1+16*b/t) * exp (-min (a*p) (t*c/4) * √d) := by
  refine ⟨lt_min (by positivity) (by positivity), hm.trans ?_⟩
  let k := min (a*p) (t*c/4)
  have h₁ : exp (-(r:ℝ)*p) ≤ exp (-k*√d) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hlo hp.le,
      mul_le_mul_of_nonneg_right (show k ≤ a*p from min_le_left _ _) (sqrt_nonneg d)]
  have h₂ : exp (-t*(31+R/2)) ≤ exp (-(t*R/4)) * exp (-k*√d) := by
    rw [← exp_add, exp_le_exp]
    linarith only [ht, mul_le_mul_of_nonneg_left hR ht.le,
      mul_le_mul_of_nonneg_right (show k ≤ t*c/4 from min_le_right _ _) (sqrt_nonneg d)]
  have h₃ : 4*(r:ℝ) * exp (-(t*R/4)) ≤ 16*b/t := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) ht]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (t*R/4)) hb.le,
      mul_le_mul_of_nonneg_left hhi ht.le, hb]
  rw [mul_assoc C, add_mul, one_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add h₁ ?_) hC
  rw [← mul_assoc, mul_comm (r:ℝ)]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₃ (exp_pos _).le)

end Trial
end OracleCount.GridCone
