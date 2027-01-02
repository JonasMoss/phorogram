module

public import PseudoRegular.SkeletonCov
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! # All bad levels in a block of Brownian skeletons -/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

open Real
variable {n : ℕ} {C D : ℝ}

theorem skIncr_tail (h : IsPreBrownianReal W P) {a b : Fin n → ℝ}
    (hc : 0 ≤ C) (ha : ∀ i, |a i - b i| ≤ C * skeletonScale n i.val ^ 2) (D : ℝ) :
    P.real {ω | ∀ i : Fin n, D ≤ skIncr W n i.val (a i) (b i) ω} ≤
      exp (2*C-D)^n := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let X := fun ω => ∑ i : Fin n, skIncr W n i.val (a i) (b i) ω
  have hg : HasGaussianLaw X P := (skIncr_isGaussian h n a b).hasGaussianLaw_fun_sum
  have he : ∫ ω, X ω ∂P = 0 := by
    unfold X
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro i _
      unfold skIncr
      rw [integral_const_mul, integral_sub,
        h.integral_eval, h.integral_eval, sub_self, mul_zero]
      all_goals exact (h.isGaussianProcess.hasGaussianLaw_eval _).integrable
    · exact fun i _ => ((skIncr_isGaussian h n a b).hasGaussianLaw_eval i).integrable
  have hl : HasLaw X (gaussianReal 0 (Var[X; P]).toNNReal) P :=
    ⟨hg.aemeasurable, by simpa only [he] using hg.map_eq_gaussianReal⟩
  have hi : 0 < mgf X P 1 := by rw [mgf_gaussianReal hl]; positivity
  have hv : Var[X; P] ≤ n * (4*C) := skIncr_variance h hc ha
  refine (measureReal_mono (μ := P) (s₂ := {ω | n*D ≤ X ω}) ?_).trans
    ((measure_ge_le_exp_mul_mgf _ zero_le_one (mgf_pos_iff.mp hi)).trans ?_)
  · intro ω hω
    simpa [X] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hω i)
  rw [mgf_gaussianReal hl, ← exp_add, ← exp_natCast_mul, exp_le_exp,
    Real.coe_toNNReal _ (variance_nonneg X P)]
  linarith

/-- At each bad level at least one of the candidates has a large increment.
Orient each selected increment towards its larger Brownian value. -/
theorem skeleton_bad {κ : Type*} [Fintype κ] (h : IsPreBrownianReal W P)
    {a b : Fin n → κ → ℝ} (hc : 0 ≤ C)
    (ha : ∀ i j, |a i j - b i j| ≤ C * skeletonScale n i.val ^ 2) (D : ℝ) :
    P.real {ω | ∀ i : Fin n, ∃ j, D * skeletonScale n i.val ≤
      |W (a i j).toNNReal ω - W (b i j).toNNReal ω|} ≤
        (2 * Fintype.card κ * exp (2*C-D))^n := by
  classical
  have := h.isGaussianProcess.isProbabilityMeasure
  let l := fun (i : Fin n) (j : Bool × κ) => if j.1 then a i j.2 else b i j.2
  let r := fun (i : Fin n) (j : Bool × κ) => if j.1 then b i j.2 else a i j.2
  have hs (i : Fin n) (j : Bool × κ) :
      |l i j - r i j| ≤ C * skeletonScale n i.val ^ 2 := by
    rcases j with ⟨_|_, j⟩
    · simpa [l,r,abs_sub_comm] using ha i j
    · simpa [l,r] using ha i j
  let S (f : Fin n → Bool × κ) := {ω | ∀ i, D ≤ skIncr W n i.val (l i (f i)) (r i (f i)) ω}
  refine (measureReal_mono (μ := P) (s₂ := ⋃ f, S f) ?_).trans
    ((measureReal_iUnion_fintype_le S).trans ?_)
  · intro ω hω
    apply mem_iUnion.mpr
    have h1 (i : Fin n) : ∃ j, D ≤ skIncr W n i.val (l i j) (r i j) ω := by
      obtain ⟨j,hj⟩ := hω i
      rw [le_abs] at hj
      rcases hj with hj | hj
      · exact ⟨(true,j),by
          simp only [skIncr, l, r, ite_true, le_inv_mul_iff₀ (skeletonScale_pos n i.val)]
          linarith⟩
      · exact ⟨(false,j),by
          simp [skIncr, l, r, le_inv_mul_iff₀ (skeletonScale_pos n i.val)]
          linarith⟩
    choose f hf using h1
    exact ⟨f,hf⟩
  refine (Finset.sum_le_sum fun f _ => skIncr_tail h hc (a := fun i => l i (f i))
    (b := fun i => r i (f i)) (fun i => hs i (f i)) D).trans_eq ?_
  simp [mul_pow]

/-- Uniform good scales for exponentially many deterministic tuples. No
assumption on where the intervals at different levels are located. -/
theorem skeleton_levels {κ : Type*} [Fintype κ] {T : ℕ → Type*} [∀ n, Fintype (T n)]
    (h : IsPreBrownianReal W P) {R : ℝ} (hr : 0 ≤ R) (hc : 0 ≤ C)
    (hcard : ∀ n, (Fintype.card (T n):ℝ) ≤ R^n)
    (a b : ∀ n : ℕ, T n → Fin n → κ → ℝ)
    (ha : ∀ n q i j, |a n q i j - b n q i j| ≤ C * skeletonScale n i.val ^ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ q : T n, ∃ i : Fin n,
      ∀ j, |W (a n q i j).toNNReal ω - W (b n q i j).toNNReal ω| <
        D * skeletonScale n i.val := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hlim : Tendsto (fun D => R * (2 * Fintype.card κ * exp (2*C-D))) atTop (nhds 0) := by
    simp only [sub_eq_add_neg]
    simpa using ((Real.tendsto_exp_atBot.comp ((tendsto_const_nhds (x := 2*C)).add_atBot
      tendsto_neg_atTop_atBot)).const_mul (2 * Fintype.card κ:ℝ)).const_mul R
  obtain ⟨D,h1,hd⟩ := ((hlim.eventually_lt_const zero_lt_one).and (eventually_gt_atTop 0)).exists
  let r := R * (2 * Fintype.card κ * exp (2*C-D))
  have hs := summable_geometric_of_lt_one (show 0 ≤ r by unfold r; positivity) h1
  let E := fun n (q : T n) => {ω | ∀ i : Fin n, ∃ j, D * skeletonScale n i.val ≤
    |W (a n q i j).toNNReal ω - W (b n q i j).toNNReal ω|}
  have hb (n : ℕ) : P.real (⋃ q, E n q) ≤ r^n := by
    refine (measureReal_iUnion_fintype_le (E n)).trans ?_
    refine (Finset.sum_le_sum fun q _ => skeleton_bad h hc (ha n q) D).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold r
    rw [mul_pow R]
    exact mul_le_mul_of_nonneg_right (hcard n) (by positivity)
  have hv : (∑' n, P (⋃ q, E n q)) ≠ ⊤ := by
    have hne : ∀ n, 0 ≤ P.real (⋃ q, E n q) := fun _ => measureReal_nonneg
    have hh := ENNReal.ofReal_tsum_of_nonneg hne (hs.of_nonneg_of_le hne hb)
    simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at hh
    rw [← hh]
    exact ENNReal.ofReal_ne_top
  refine ⟨D,hd,?_⟩
  filter_upwards [ae_eventually_notMem hv] with ω hω
  filter_upwards [hω] with n hn q
  by_contra! he
  exact hn (mem_iUnion.mpr ⟨q,he⟩)

end OracleCount.PseudoRegular
