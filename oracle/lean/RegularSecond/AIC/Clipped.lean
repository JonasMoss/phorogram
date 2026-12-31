module
public import RegularSecond.AIC.Truncate

/-! # Upper tail of a sum of clipped squares
See oracle/notes/regular-ranking.md section 15.3. -/
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem clipped_mgf {Y : Ω → ℝ} {B u : ℝ} (hy : ∀ x, 0 ≤ Y x) (hi : MemLp Y 2 P)
    (hb : 0 ≤ B) (hu : 0 ≤ u) (h : u*B ≤ 1) :
    mgf (fun x => min (Y x) B) P u ≤ exp (u*P[Y] + u^2*P[fun x => Y x^2]) := by
  have a := hi.integrable one_le_two
  have b := hi.integrable_sq
  have i : Integrable (fun x => 1 + u*Y x) P :=
    (integrable_const _).add (a.const_mul _)
  calc
    _ ≤ ∫ x, (1 + u*Y x + u^2*Y x^2) ∂P := by
      refine integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le)
        (i.add (b.const_mul _)) (.of_forall fun x => ?_)
      let z := u*min (Y x) B
      have hz : 0 ≤ z := mul_nonneg hu (le_min (hy x) hb)
      have h1 : z ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hu).trans h
      have h2 : z ≤ u*Y x := mul_le_mul_of_nonneg_left (min_le_left _ _) hu
      have h3 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
        (show |z| ≤ 1 by rwa [abs_of_nonneg hz]))).2
      change exp z ≤ 1 + u*Y x + u^2*Y x^2
      rw [← mul_pow]
      linarith [pow_le_pow_left₀ hz h2 2]
    _ = u*P[Y] + u^2*P[fun x => Y x^2] + 1 := by
      rw [integral_add i (b.const_mul _), integral_add (integrable_const _) (a.const_mul _),
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
      ring
    _ ≤ _ := add_one_le_exp _

theorem clipped_sum {Y : ι → Ω → ℝ} {s : Finset ι} {B u V t : ℝ}
    (hind : iIndepFun Y P) (hm : ∀ i, Measurable (Y i)) (hy : ∀ i x, 0 ≤ Y i x)
    (hi : ∀ i ∈ s, MemLp (Y i) 2 P)
    (hs : ∑ i ∈ s, P[fun x => Y i x ^ 2] ≤ V)
    (hb : 0 ≤ B) (hu : 0 ≤ u) (h : u*B ≤ 1) :
    P.real {x | (∑ i ∈ s, P[Y i]) + t ≤ ∑ i ∈ s, min (Y i x) B} ≤
      exp (u^2*V-u*t) := by
  let Z := fun i x => min (Y i x) B
  have hz : iIndepFun Z P := hind.comp (fun _ y => min y B) (by intro; fun_prop)
  have hm' (i) : Measurable (Z i) := (hm i).min measurable_const
  have hint : Integrable (fun x => exp (u * (∑ i ∈ s, Z i) x)) P := by
    have hmz : Measurable fun x => exp (u * (∑ i ∈ s, Z i) x) := by
      simp only [Finset.sum_apply]
      exact ((s.measurable_sum fun i _ => hm' i).const_mul _).exp
    refine Integrable.of_bound hmz.aestronglyMeasurable (exp (u*∑ _i ∈ s, B))
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_exp, exp_le_exp, Finset.sum_apply]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => min_le_right _ _) hu
  have h1 := measure_ge_le_exp_mul_mgf (X := ∑ i ∈ s, Z i) ((∑ i ∈ s, P[Y i])+t) hu hint
  simp only [Finset.sum_apply] at h1
  refine h1.trans ?_
  rw [hz.mgf_sum hm' s]
  have h2 : ∏ i ∈ s, mgf (Z i) P u ≤
      ∏ i ∈ s, exp (u*P[Y i] + u^2*P[fun x => Y i x^2]) :=
    prod_le_prod₀ (fun _ _ => mgf_nonneg) fun i j => clipped_mgf (hy i) (hi i j) hb hu h
  rw [← exp_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at h2
  refine (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg u)]

theorem clipped_tail {Y : ι → Ω → ℝ} {s : Finset ι} {B V x : ℝ}
    (hind : iIndepFun Y P) (hm : ∀ i, Measurable (Y i)) (hy : ∀ i w, 0 ≤ Y i w)
    (hi : ∀ i ∈ s, MemLp (Y i) 2 P)
    (hs : ∑ i ∈ s, P[fun w => Y i w ^ 2] ≤ V)
    (hb : 0 ≤ B) (hv : 0 < V) (hx : 0 < x) :
    P.real {w | (∑ i ∈ s, P[Y i]) + 2*(√(V*x)+x*B) ≤ ∑ i ∈ s, min (Y i w) B} ≤
      exp (-x) := by
  let d := √(V*x)+x*B
  have hd : 0 < d := by unfold d; positivity
  have h : x/d*B ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_one hd]
    exact le_add_of_nonneg_left (by positivity)
  refine (clipped_sum hind hm hy hi hs hb (by positivity) h).trans (exp_le_exp.mpr ?_)
  change (x/d)^2*V-x/d*(2*d) ≤ -x
  have a : V*x ≤ d^2 := (sq_sqrt (by positivity : 0 ≤ V*x)).symm.trans_le
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _)
  have b : (x/d)^2*V ≤ x := by
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left a hx.le]
  rw [show x/d*(2*d) = 2*x by field_simp]
  linarith

open scoped NNReal
open Upper

def clippedGrid (f : ℝ → ℝ) (n m : ℕ) (B : ℝ) (b : Batch) :=
  ∑ j ∈ range m, min (((countIn (cell (1/m) 0 (j:ℤ)) b : ℝ) - n*pr f m j)^2) B

variable {f f' : ℝ → ℝ} {m n : ℕ}

theorem grid_poisson (hf : UnitH1 f f') {F B x : ℝ} (hb : 0 ≤ B)
    (hF : 1 ≤ F) (hfF : ∀ y, f y ≤ F) (hn : 0 < n) (hm : 0 < m) (hx : 0 < x) :
    (poissonSample (dlaw f) (n:ℝ≥0)).real {b | n +
      2*(√((6*F*n^2/m+2*n)*x)+x*B) ≤ clippedGrid f n m B b} ≤ exp (-x) := by
  have : IsProbabilityMeasure (dlaw f) := hf.isProbability
  let μ := dlaw f
  let P := poissonSample μ (n:ℝ≥0)
  let J := range m
  let C := fun j : ℕ => cell (1/m) 0 (j:ℤ)
  have hC (j : ℕ) : MeasurableSet (C j) := measurableSet_cell _ _ _
  let l (j : ℕ) : ℝ≥0 := n * (μ (C j)).toNNReal
  have hl (j : ℕ) : (l j : ℝ) = n * pr f m j := by
    have e : μ.real (C j) = pr f m j := hf.law_real (hC j)
    rw [← e]; simp [l,measureReal_def,ENNReal.toReal]
  let Y (j : J) (b : Batch) := ((countIn (C j) b : ℝ) - l j)^2
  have hind : iIndepFun Y P := by
    have h1 : iIndepFun (fun j : J => countIn (C j)) P := countIn_independent μ _
      (fun j => hC j) fun i j hij => ucell_disjoint hm (fun h => hij (Subtype.ext h))
    exact h1.comp (fun j k => ((k:ℝ)-l j)^2) fun _ => measurable_of_countable _
  have hY (j : J) : Measurable (Y j) :=
    (measurable_of_countable fun k : ℕ => ((k:ℝ)-l j)^2).comp (measurable_countIn (hC j))
  have law (j : J) : MeasurePreserving (countIn (C j)) P (poissonMeasure (l j)) :=
    ⟨measurable_countIn (hC j), countIn_law μ _ (hC j)⟩
  have hL (j : J) : MemLp (Y j) 2 P := (poisson_dev (l j)).1.comp_measurePreserving (law j)
  have e1 (j : J) : P[Y j] = n*pr f m j := by
    rw [← hl, ← (poisson_centered (l j)).2.2.2, ← (law j).map_eq,
      integral_map (law j).measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have e2 (j : J) : P[fun b => Y j b ^ 2] ≤ (6*F*n^2/m+2*n)*pr f m j := by
    refine le_trans (le_of_eq ?_) ((poisson_dev (l j)).2.trans ?_)
    · rw [← (law j).map_eq, integral_map (law j).measurable.aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    · rw [hl]
      have a := mul_le_mul_of_nonneg_right (hf.pr_le hm hfF j) (hf.pr_nonneg m j)
      simp only [div_eq_mul_inv] at a ⊢; linarith [mul_le_mul_of_nonneg_left a (sq_nonneg (n:ℝ))]
  have hs : ∑ j : J, P[fun b => Y j b ^ 2] ≤ 6*F*n^2/m+2*n := by
    refine (sum_le_sum fun j _ => e2 j).trans_eq ?_
    rw [univ_eq_attach, sum_attach J fun j => (6*F*n^2/m+2*n)*pr f m j,
      ← mul_sum, hf.sum_pr hm, mul_one]
  have tail := clipped_tail hind hY (fun _ _ => sq_nonneg _) (fun j _ => hL j)
    hs hb (by positivity) hx
  have e : ∑ j : J, P[Y j] = (n:ℝ) := by
    simp only [e1,univ_eq_attach]
    rw [sum_attach J fun j => n*pr f m j, ← mul_sum, hf.sum_pr hm, mul_one]
  have q (b : Batch) : ∑ j : J, min (Y j b) B = clippedGrid f n m B b := by
    simp only [Y,hl,univ_eq_attach]
    exact sum_attach J (fun j => min (((countIn (C j) b : ℝ) - n*pr f m j)^2) B)
  simp only [e,q] at tail
  exact tail

end OracleCount.RegularSecond.AIC
