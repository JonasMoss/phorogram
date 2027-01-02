module

public import BrownianRange.GaussMix
import Mathlib.Tactic

/-! # Slepian's inequality for the positive orthant

Two centred Gaussian vectors with equal variances: the one with the larger covariances is more likely
to be positive in every coordinate. The proof moves the covariance in finitely many steps. In each
step one pair of coordinates trades separate noise for common noise. -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : Matrix ι ι ℝ}

/-- The symmetric move for the pair (i,j). -/
def pair (i j : ι) (a : ℝ) : Matrix ι ι ℝ := Matrix.single i j a + Matrix.single j i a

/-- The quadratic form of S is at least c|x|². -/
def Big (c : ℝ) (S : Matrix ι ι ℝ) : Prop :=
  S.IsHermitian ∧ ∀ x : ι → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x)

omit [Fintype ι] in
theorem pair_herm (i j : ι) (a : ℝ) : (pair i j a).IsHermitian := by
  simp [Matrix.IsHermitian, pair, add_comm]

private theorem dot_upd (i : ι) (c : ℝ) (x : ι → ℝ) : x ⬝ᵥ Function.update 0 i c = x i * c :=
  dotProduct_single _ _ _

theorem pair_form (i j : ι) (a : ℝ) (x : ι → ℝ) : x ⬝ᵥ (pair i j a *ᵥ x) = 2*a*(x i * x j) := by
  simp [pair, add_mulVec, single_mulVec, dotProduct_add, dot_upd]
  ring

private theorem two_le {i j : ι} (hij : i ≠ j) (x : ι → ℝ) : x i^2 + x j^2 ≤ x ⬝ᵥ x := by
  rw [dotProduct, ← Finset.sum_pair (f := fun k => x k^2) hij]
  simp only [← sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

theorem Big.pair {c ε a : ℝ} (h : Big c S) {i j : ι} (hij : i ≠ j) (ha : 0 ≤ a) (hε : a ≤ ε) :
    Big (c-ε) (S + BrownianRange.pair i j a) := by
  refine ⟨h.1.add (pair_herm i j a), fun x => ?_⟩
  rw [add_mulVec, dotProduct_add, pair_form]
  have h1 := h.2 x
  have h2 := two_le hij x
  nlinarith [mul_nonneg ha (sq_nonneg (x i + x j)), mul_le_mul_of_nonneg_left h2 ha,
    mul_le_mul_of_nonneg_right hε ((add_nonneg (sq_nonneg (x i)) (sq_nonneg (x j))).trans h2)]

theorem one_pair {c a : ℝ} (h : Big c S) {i j : ι} (hij : i ≠ j) (ha : 0 ≤ a) (hc : a ≤ c) :
    gam S (pos ι) ≤ gam (S + pair i j a) (pos ι) := by
  let D : Matrix ι ι ℝ := Matrix.single i i a + Matrix.single j j a
  have hD (x : ι → ℝ) : x ⬝ᵥ (D *ᵥ x) = a*(x i^2 + x j^2) := by
    simp [D, add_mulVec, single_mulVec, dotProduct_add, dot_upd]; ring
  have h0 : (S - D).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg (h.1.sub ?_) fun x => ?_
    · simp [Matrix.IsHermitian, D]
    · rw [star_trivial, sub_mulVec, dotProduct_sub, hD]
      have h1 := h.2 x
      have h2 := two_le hij x
      have h3 : 0 ≤ x i^2 + x j^2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_right hc (h3.trans h2)]
  have h1 := common_noise h0 hij (Real.sqrt_nonneg a)
  have hs := Real.mul_self_sqrt ha
  have e (k l : ι) : vecMulVec (Pi.single k √a) (Pi.single l √a) = Matrix.single k l a := by
    ext p q
    simp only [vecMulVec_apply, Pi.single_apply, Matrix.single_apply]
    by_cases hp : k = p <;> by_cases hq : l = q <;> simp [hp, hq, hs, @eq_comm _ p k, @eq_comm _ q l]
  rw [e, e, show S - D + (Matrix.single i i a + Matrix.single j j a) = S from sub_add_cancel _ _,
    add_vecMulVec, vecMulVec_add, vecMulVec_add, e, e, e, e] at h1
  convert h1 using 3
  simp only [D, pair]; abel

/-- Many pairs, one after the other. -/
theorem many_pairs {ε : ℝ} (hε : 0 ≤ ε) (P : Finset (ι × ι)) (hP : ∀ p ∈ P, p.1 ≠ p.2)
    {a : ι × ι → ℝ} (ha : ∀ p ∈ P, 0 ≤ a p ∧ a p ≤ ε) (h : Big (P.card*ε) S) :
    gam S (pos ι) ≤ gam (S + ∑ p ∈ P, pair p.1 p.2 (a p)) (pos ι) := by
  induction P using Finset.induction_on generalizing S with
  | empty => simp
  | insert p P hp ih =>
    rw [Finset.sum_insert hp, ← add_assoc]
    rw [Finset.card_insert_of_notMem hp] at h
    push_cast at h
    obtain ⟨h1, h2⟩ := ha p (Finset.mem_insert_self _ _)
    have hn := hP p (Finset.mem_insert_self _ _)
    refine (one_pair h hn h1 (h2.trans ?_)).trans
      (ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
        (fun q hq => ha q (Finset.mem_insert_of_mem hq)) ?_)
    · have : 0 ≤ (P.card:ℝ)*ε := by positivity
      linarith
    · have := h.pair hn h1 h2
      convert this using 1; ring

/-- Slepian's inequality for matrices bounded away from zero. -/
theorem slepian_big {c : ℝ} (hc : 0 < c) (hS : Big c S) (hT : Big c T) (hd : ∀ i, S i i = T i i)
    (hle : ∀ i j, S i j ≤ T i j) : gam S (pos ι) ≤ gam T (pos ι) := by
  let P : Finset (ι × ι) := Finset.univ.filter fun p => p.1 ≠ p.2
  let D := T - S
  have hDs (i j : ι) : D j i = D i j := by
    have := (hT.1.sub hS.1).apply i j
    simpa [D] using this
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ i j, D i j ≤ M := by
    refine ⟨∑ p : ι × ι, |D p.1 p.2|, by positivity, fun i j => (le_abs_self _).trans ?_⟩
    exact Finset.single_le_sum (f := fun p : ι × ι => |D p.1 p.2|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (i,j))
  obtain ⟨N, hN⟩ := exists_nat_gt ((P.card:ℝ)*M/c)
  have hN0 : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hsum : ∑ p ∈ P, pair p.1 p.2 (D p.1 p.2/(2*N)) = (1/(N:ℝ)) • D := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [pair, Matrix.add_apply, Matrix.single_apply, Finset.sum_add_distrib, Matrix.smul_apply,
      smul_eq_mul]
    have e1 : ∑ p ∈ P, (if p.1 = i ∧ p.2 = j then D p.1 p.2/(2*N) else 0) =
        if i ≠ j then D i j/(2*N) else 0 := by
      rw [Finset.sum_filter, Finset.sum_eq_single (i,j)]
      · simp
      · intro p _ hp
        have : ¬(p.1 = i ∧ p.2 = j) := fun h => hp (Prod.ext h.1 h.2)
        simp [this]
      · simp
    have e2 : ∑ p ∈ P, (if p.2 = i ∧ p.1 = j then D p.1 p.2/(2*N) else 0) =
        if i ≠ j then D i j/(2*N) else 0 := by
      rw [Finset.sum_filter, Finset.sum_eq_single (j,i)]
      · simp [hDs, ne_comm]
      · intro p _ hp
        have : ¬(p.2 = i ∧ p.1 = j) := fun h => hp (Prod.ext h.2 h.1)
        simp [this]
      · simp
    rw [e1, e2]
    by_cases hij : i = j
    · subst hij; simp [D, hd]
    · simp only [Ne, hij, not_false_eq_true, ite_true]; field_simp; ring
  have step (n : ℕ) (hn : n ≤ N) : gam S (pos ι) ≤ gam (S + ((n:ℝ)/N) • D) (pos ι) := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine (ih (by omega)).trans ?_
      have hn1 : (n:ℝ)/N ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast (by omega : n ≤ N))
      have hn0 : 0 ≤ (n:ℝ)/N := by positivity
      have hb : Big c (S + ((n:ℝ)/N) • D) := by
        refine ⟨hS.1.add ?_, fun x => ?_⟩
        · ext i j; simp [hDs]
        · have h1 := hS.2 x
          have h2 := hT.2 x
          simp only [D, add_mulVec, smul_mulVec, sub_mulVec, dotProduct_add, dotProduct_smul,
            dotProduct_sub, smul_eq_mul]
          nlinarith [mul_nonneg (sub_nonneg.2 hn1) (sub_nonneg.2 h1), mul_nonneg hn0 (sub_nonneg.2 h2)]
      have h3 : (P.card:ℝ)*(M/(2*N)) ≤ c := by
        rw [div_lt_iff₀ hc] at hN
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_pos hN0 hc]
      have hb' : Big (P.card*(M/(2*N))) (S + ((n:ℝ)/N) • D) := ⟨hb.1, fun x =>
        (mul_le_mul_of_nonneg_right h3 (by
          rw [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).trans (hb.2 x)⟩
      refine (many_pairs (ε := M/(2*N)) (by positivity) P (fun p hp => (Finset.mem_filter.1 hp).2)
        (a := fun p => D p.1 p.2/(2*N)) (fun p _ => ⟨div_nonneg (sub_nonneg.2 (hle _ _)) (by positivity),
          div_le_div_of_nonneg_right (hM _ _) (by positivity)⟩) hb').trans (le_of_eq ?_)
      rw [hsum, add_assoc, ← add_smul]
      congr 4
      push_cast; ring
  have := step N le_rfl
  rwa [div_self hN0.ne', one_smul, add_sub_cancel] at this

/-! ### The limit c → 0 -/

private theorem gam_scale {c : ℝ} (hc : 0 ≤ c) :
    gam (c • (1 : Matrix ι ι ℝ)) = (gam (1 : Matrix ι ι ℝ)).map fun x => √c • x := by
  refine Measure.ext_of_charFun ?_
  ext x
  rw [charFun_map_smul, charFun_multivariateGaussian (PosSemidef.one.smul hc),
    charFun_multivariateGaussian PosSemidef.one]
  congr 1
  have := Real.mul_self_sqrt hc
  have h2 : (√c:ℂ)*√c = c := by exact_mod_cast this
  simp only [inner_zero_right, smul_mulVec, one_mulVec, dotProduct_smul, smul_dotProduct,
    WithLp.ofLp_smul, smul_eq_mul]
  push_cast
  rw [← mul_assoc, h2]

private theorem big_shift {c : ℝ} (hS : S.PosSemidef) : Big c (S + c • 1) := by
  refine ⟨hS.1.add (by simp [Matrix.IsHermitian]), fun x => ?_⟩
  have := hS.dotProduct_mulVec_nonneg x
  rw [star_trivial] at this
  simp only [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

private def shift (n : ℕ) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  fun p => p.1 + √(1/((n:ℝ)+1)) • p.2

omit [DecidableEq ι] in
private theorem shift_meas (n : ℕ) : Measurable (shift (ι := ι) n) := by unfold shift; fun_prop

private theorem shift_law (hS : S.PosSemidef) (n : ℕ) :
    gam (S + (1/((n:ℝ)+1)) • 1) (pos ι) =
      ∫⁻ p, (shift n ⁻¹' pos ι).indicator 1 p ∂((gam S).prod (gam (1 : Matrix ι ι ℝ))) := by
  have hc : 0 ≤ 1/((n:ℝ)+1) := by positivity
  rw [lintegral_indicator_one (shift_meas n pos_meas), gam_add hS (PosSemidef.one.smul hc),
    gam_scale hc, ← Measure.map_id (μ := gam S), Measure.map_prod_map _ _ measurable_id (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id]
  exact Measure.map_apply (shift_meas n) pos_meas

omit [Fintype ι] [DecidableEq ι] in
private theorem shift_tendsto (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (k : ι) :
    Tendsto (fun n => shift n p k) atTop (𝓝 (p.1 k)) := by
  have h1 : Tendsto (fun n : ℕ => √(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [Function.comp_def] using this
  have := (h1.mul_const (p.2 k)).const_add (p.1 k)
  simpa [shift] using this

/-- **Slepian's inequality for the positive orthant.** -/
theorem slepian (hS : S.PosSemidef) (hT : T.PosSemidef) (hd : ∀ i, S i i = T i i)
    (hle : ∀ i j, S i j ≤ T i j) : gam S (pos ι) ≤ gam T {x | ∀ k, 0 ≤ x k} := by
  let ν (S : Matrix ι ι ℝ) := (gam S).prod (gam (1 : Matrix ι ι ℝ))
  let f (n : ℕ) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
    (shift n ⁻¹' pos ι).indicator 1
  have hf (n : ℕ) : Measurable (f n) := measurable_one.indicator (shift_meas n pos_meas)
  have hc : MeasurableSet {x : EuclideanSpace ℝ ι | ∀ k, 0 ≤ x k} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
  have h1 (n : ℕ) : ∫⁻ p, f n p ∂ν S ≤ ∫⁻ p, f n p ∂ν T := by
    rw [← shift_law hS, ← shift_law hT]
    refine slepian_big (c := 1/((n:ℝ)+1)) (by positivity) (big_shift hS) (big_shift hT)
      (fun i => by simp [hd]) fun i j => ?_
    simpa using hle i j
  have fst (S : Matrix ι ι ℝ) {A : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A) :
      gam S A = ∫⁻ p, (Prod.fst ⁻¹' A).indicator 1 p ∂ν S := by
    rw [lintegral_indicator_one (measurable_fst hA)]
    exact (measurePreserving_fst (μ := gam S) (ν := gam (1 : Matrix ι ι ℝ))).measure_preimage
      hA.nullMeasurableSet |>.symm
  calc gam S (pos ι) = ∫⁻ p, (Prod.fst ⁻¹' pos ι).indicator 1 p ∂ν S := fst S pos_meas
    _ ≤ ∫⁻ p, liminf (fun n => f n p) atTop ∂ν S := by
        refine lintegral_mono fun p => ?_
        by_cases hp : p ∈ Prod.fst ⁻¹' pos ι
        · refine le_liminf_of_le (by isBoundedDefault) ?_
          have : ∀ᶠ n in atTop, ∀ k, 0 < shift n p k :=
            eventually_all.2 fun k => (shift_tendsto p k).eventually_const_lt (hp k)
          filter_upwards [this] with n hn
          have e : f n p = 1 := indicator_of_mem (show p ∈ shift n ⁻¹' pos ι from hn) _
          rw [indicator_of_mem hp, e]; rfl
        · rw [indicator_of_notMem hp]; exact zero_le
    _ ≤ liminf (fun n => ∫⁻ p, f n p ∂ν S) atTop := lintegral_liminf_le hf
    _ ≤ limsup (fun n => ∫⁻ p, f n p ∂ν T) atTop :=
        (liminf_le_liminf (Eventually.of_forall h1)).trans liminf_le_limsup
    _ ≤ ∫⁻ p, limsup (fun n => f n p) atTop ∂ν T :=
        limsup_lintegral_le 1 hf
          (fun n => Eventually.of_forall fun p => indicator_le_self' (fun _ _ => zero_le) p)
          (by simp [ν])
    _ ≤ ∫⁻ p, (Prod.fst ⁻¹' {x : EuclideanSpace ℝ ι | ∀ k, 0 ≤ x k}).indicator 1 p ∂ν T := by
        refine lintegral_mono fun p => ?_
        by_cases hp : ∀ k, 0 ≤ p.1 k
        · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' {x : EuclideanSpace ℝ ι | ∀ k, 0 ≤ x k} from hp)]
          refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
          exact indicator_le_self' (fun _ _ => zero_le) p
        · obtain ⟨k, hk⟩ := not_forall.1 hp
          refine (limsup_le_of_le (by isBoundedDefault) ?_ : _ ≤ (0:ℝ≥0∞)).trans zero_le
          filter_upwards [(shift_tendsto p k).eventually_lt_const (not_le.1 hk)] with n hn
          exact (indicator_of_notMem (fun h : p ∈ shift n ⁻¹' pos ι => (hn.trans (h k)).false) _).le
    _ = _ := (fst T hc).symm

end OracleCount.BrownianRange
