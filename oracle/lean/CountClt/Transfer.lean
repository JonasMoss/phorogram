module

public import CountClt.Field
public import Count.Condition
import Mathlib.Tactic

/-! # From the Poisson model to a fixed sample size

A global defect costs a factor of order n^{1/4} if its fourth moment is known. The mean of a
statistic of the data in a set of small probability is almost the same in both models. -/

open MeasureTheory ProbabilityTheory Real Set Stirling
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-- **A global defect with a good fourth moment.** -/
theorem defect_transfer (μ : Measure ℝ) [IsProbabilityMeasure μ] : ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    ∀ D : Batch → ℝ, Measurable D → Integrable (fun w => D w ^ 4) (poissonSample μ n) →
      (∫ X, D (draw n X) ^ 2 ∂iidLaw μ n)^2 ≤
        C * √n * ∫ w, D w ^ 4 ∂poissonSample μ n := by
  obtain ⟨C, hC, hb⟩ := poisson_atom_bounds
  refine ⟨C, fun n hn D hD hi => ?_⟩
  have hD4 : Measurable fun w => D w ^ 4 := hD.pow_const 4
  have h1 : Integrable (fun x => D (draw n x) ^ 4) (iidLaw μ n) := integrable_iid hi
  have h2 : (∫ X, D (draw n X) ^ 2 ∂iidLaw μ n)^2 ≤ ∫ X, D (draw n X) ^ 4 ∂iidLaw μ n := by
    have hm : MemLp (fun x => D (draw n x) ^ 2) 2 (iidLaw μ n) := by
      refine (memLp_two_iff_integrable_sq
        ((hD.comp (measurable_draw n)).pow_const 2).aestronglyMeasurable).mpr ?_
      refine h1.congr (ae_of_all _ fun x => ?_)
      simp only [Function.comp_apply]; ring
    have h := variance_nonneg (fun x => D (draw n x) ^ 2) (iidLaw μ n)
    rw [variance_eq_sub hm] at h
    simp only [Pi.pow_apply, ← pow_mul] at h
    linarith
  have h3 : (poissonMeasure (n:ℝ≥0)).real {n} * ∫ X, D (draw n X) ^ 4 ∂iidLaw μ n ≤
      ∫ w, D w ^ 4 ∂poissonSample μ n := by
    rw [← poissonSample_integral hD4]
    exact setIntegral_le_integral hi (ae_of_all _ fun w => by positivity)
  have h4 : 0 ≤ ∫ X, D (draw n X) ^ 4 ∂iidLaw μ n := integral_nonneg fun _ => by positivity
  calc _ ≤ _ := h2
    _ ≤ C * √n * (poissonMeasure (n:ℝ≥0)).real {n} * ∫ X, D (draw n X) ^ 4 ∂iidLaw μ n :=
        le_mul_of_one_le_left h4 (hb n hn).1
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-! ### Atoms of Poisson laws with close rates -/

private theorem atom_peak (r : ℝ≥0) {k : ℕ} (hk : 0 < k) :
    (poissonMeasure r).real {k} ≤ (poissonMeasure (k:ℝ≥0)).real {k} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, NNReal.coe_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : (r:ℝ) ≤ k * exp ((r:ℝ) / k - 1) := by
    rw [← div_le_iff₀' (by positivity : (0:ℝ) < k)]
    linarith [add_one_le_exp ((r:ℝ) / k - 1)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.coe_nonneg he k) (exp_pos _).le).trans ?_
  rw [mul_pow, ← exp_natCast_mul, mul_comm ((k:ℝ)^k), ← mul_assoc, ← exp_add]
  have heq : -(r:ℝ) + k * ((r:ℝ)/k - 1) = -(k:ℝ) := by field_simp; ring
  rw [heq]

private theorem atom_succ (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r).real {k+1} * (k+1) = (poissonMeasure r).real {k} * r := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ]
  push_cast
  have : ((k:ℝ)+1) ≠ 0 := by positivity
  field_simp
  ring

private theorem atom_mono (r : ℝ≥0) {j k : ℕ} (hkj : k ≤ j) (hj : (j:ℝ) ≤ r) :
    (poissonMeasure r).real {k} ≤ (poissonMeasure r).real {j} := by
  induction j, hkj using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    push_cast at hj
    refine (ih (by linarith)).trans ?_
    have h := atom_succ r m
    have h0 : 0 ≤ (poissonMeasure r).real {m} := measureReal_nonneg
    refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < m+1)
    rw [h]; gcongr

private theorem central_anti {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    (poissonMeasure (k:ℝ≥0)).real {k} ≤ (poissonMeasure (j:ℝ≥0)).real {j} := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ?_ ((atom_peak ((m+1 : ℕ):ℝ≥0) (hj.trans_le hm)).trans ih)
    have h := atom_succ ((m+1 : ℕ):ℝ≥0) m
    push_cast at h ⊢
    exact (mul_right_cancel₀ (by positivity : ((m:ℝ)+1) ≠ 0) h).le

private theorem central_ratio {j n : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    √j * (poissonMeasure (j:ℝ≥0)).real {j} ≤ √n * (poissonMeasure (n:ℝ≥0)).real {n} := by
  have key {m : ℕ} (hm : 0 < m) :
      √2 * stirlingSeq m * (√m * (poissonMeasure (m:ℝ≥0)).real {m}) = 1 := by
    rw [poissonMeasure_real_singleton, NNReal.coe_natCast, stirlingSeq,
      sqrt_mul (by positivity), div_pow, exp_neg, ← exp_natCast_mul, mul_one]
    field_simp
  have hs : stirlingSeq n ≤ stirlingSeq j := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hj.trans_le hn).ne'
    exact stirlingSeq'_antitone (by omega)
  have h1 := key hj
  have h2 := key (hj.trans_le hn)
  have h0 : 0 < √2 * stirlingSeq j := by
    have := (sqrt_pos.mpr pi_pos).trans_le (sqrt_pi_le_stirlingSeq hj.ne')
    positivity
  refine le_of_mul_le_mul_left ?_ h0
  rw [h1, ← h2]
  have h3 : 0 ≤ √n * (poissonMeasure (n:ℝ≥0)).real {n} := by positivity
  gcongr

/-- All atoms for the rate n(1-p) are at most the central atom for the rate n, up to a factor
close to one. -/
theorem atom_ratio {n : ℕ} (hn : 4 ≤ n) {r : ℝ≥0} {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1/2)
    (hr : (r:ℝ) = n * (1-p)) (k : ℕ) : (poissonMeasure r).real {k} ≤
      (1 + 2*(p+1/n)) * (poissonMeasure (n:ℝ≥0)).real {n} := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  set j := ⌊(r:ℝ)⌋₊ with hj
  have hj1 : (r:ℝ) - 1 < j := by linarith [Nat.lt_floor_add_one (r:ℝ)]
  have hj2 : (j:ℝ) ≤ r := Nat.floor_le r.coe_nonneg
  have hrn : (r:ℝ) ≤ n := by rw [hr]; nlinarith
  have hj3 : (n:ℝ)/4 ≤ j := by rw [hr] at hj1; nlinarith
  have hj0 : 0 < j := by
    have : (0:ℝ) < j := by linarith
    exact_mod_cast this
  have hjn : j ≤ n := by exact_mod_cast hj2.trans hrn
  have h1 : (poissonMeasure r).real {k} ≤ (poissonMeasure (j:ℝ≥0)).real {j} := by
    rcases le_total k j with h | h
    · exact (atom_mono r h hj2).trans (atom_peak r hj0)
    · exact (atom_peak r (hj0.trans_le h)).trans (central_anti hj0 h)
  have h2 := central_ratio hj0 hjn
  set x := p + 1/(n:ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 3/4 := by
    have : 1/(n:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hn'
    linarith
  have h3 : √n ≤ (1+2*x) * √j := by
    have h4 : (n:ℝ)*(1-x) ≤ j := by
      have : (n:ℝ)*(1-x) = n*(1-p) - 1 := by rw [hx]; field_simp; ring
      linarith
    have h5 : (n:ℝ) ≤ (1+2*x)^2 * j := by
      have h6 : 1 ≤ (1+2*x)^2*(1-x) := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
      nlinarith [sq_nonneg (1+2*x)]
    calc √n ≤ √((1+2*x)^2 * j) := sqrt_le_sqrt h5
      _ = _ := by rw [sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  refine h1.trans ?_
  have hsj : 0 < √(j:ℝ) := by positivity
  refine le_of_mul_le_mul_left (h2.trans ?_) hsj
  calc _ ≤ (1+2*x) * √j * (poissonMeasure (n:ℝ≥0)).real {n} := by gcongr
    _ = _ := by ring

/-! ### Local statistics -/

/-- For a statistic of the data in S, the fixed sample size is a change of the weights that depends
on the number of points in S only. -/
theorem local_density (μ : Measure ℝ) [IsProbabilityMeasure μ] {S : Set ℝ} (hS : MeasurableSet S)
    {n : ℕ} {X : Batch → ℝ} (hX : Measurable[countField S] X)
    (hi : Integrable X (poissonSample μ n)) :
    ∫ x, X (draw n x) ∂iidLaw μ n = ∫ w, X w * ((poissonMeasure (n * (μ Sᶜ).toNNReal)).real
      {l | countIn S w + l = n} / (poissonMeasure (n:ℝ≥0)).real {n}) ∂poissonSample μ n := by
  set P := poissonSample μ (n:ℝ≥0)
  set ν := poissonMeasure ((n:ℝ≥0) * (μ Sᶜ).toNNReal)
  have hXm : Measurable X := hX.mono (countField_le S) le_rfl
  have hK := measurable_countIn hS
  have hL := measurable_countIn hS.compl
  have hsize (w : Batch) : w.1 = countIn S w + countIn Sᶜ w := by
    classical
    simp only [countIn, ← Finset.sum_add_distrib, mem_compl_iff]
    rw [Finset.sum_congr rfl (g := fun _ => 1) fun i _ => by split_ifs <;> simp_all]
    simp
  have hpair : Measurable[countField S] fun w => (X w, countIn S w) :=
    hX.prodMk (countIn_field hS subset_rfl)
  have hind : IndepFun (fun w => (X w, countIn S w)) (countIn Sᶜ) P :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (field_indep μ n (disjoint_compl_right (a := S)))
      (countIn_field hS.compl subset_rfl).comap_le) hpair.comap_le
  have hpm : Measurable fun w => (X w, countIn S w) := hXm.prodMk hK
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hpm.aemeasurable hL.aemeasurable).mp hind
  rw [countIn_law μ n hS.compl] at hlaw
  have hp : (poissonMeasure (n:ℝ≥0)).real {n} ≠ 0 := by
    rw [poissonMeasure_real_singleton]
    rcases n with _ | n
    · simp
    · push_cast; positivity
  let g (q : (ℝ × ℕ) × ℕ) : ℝ := {q : (ℝ × ℕ) × ℕ | q.1.2 + q.2 = n}.indicator (fun q => q.1.1) q
  have hgs : MeasurableSet {q : (ℝ × ℕ) × ℕ | q.1.2 + q.2 = n} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hg : Measurable g := (measurable_fst.comp measurable_fst).indicator hgs
  have hgi : Integrable g ((P.map fun w => (X w, countIn S w)).prod ν) := by
    refine Integrable.indicator ?_ hgs
    refine Integrable.comp_fst (f := fun q : ℝ × ℕ => q.1) ?_ ν
    exact (integrable_map_measure measurable_fst.aestronglyMeasurable hpm.aemeasurable).mpr hi
  have h1 : ∫ w in {w | w.1 = n}, X w ∂P = ∫ w, X w * ν.real {l | countIn S w + l = n} ∂P := by
    have hN : MeasurableSet {w : Batch | w.1 = n} := measurable_size (measurableSet_singleton n)
    rw [← integral_indicator hN]
    have e : ({w : Batch | w.1 = n}.indicator X) =
        fun w => g ((X w, countIn S w), countIn Sᶜ w) := by
      funext w
      simp only [g, indicator_apply, mem_ofPred, hsize w]
    rw [e, ← integral_map (φ := fun w => ((X w, countIn S w), countIn Sᶜ w))
      (hpm.prodMk hL).aemeasurable hg.aestronglyMeasurable, hlaw, integral_prod _ hgi,
      integral_map hpm.aemeasurable hgi.integral_prod_left.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have e2 : (fun l => g ((X w, countIn S w), l)) =
        {l | countIn S w + l = n}.indicator fun _ => X w := by
      funext l; simp [g, indicator_apply]
    simp only [e2]
    rw [integral_indicator_const _ (MeasurableSet.of_discrete), smul_eq_mul, mul_comm]
  rw [poissonSample_integral hXm] at h1
  refine mul_left_cancel₀ hp (h1.trans ?_)
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  field_simp

/-- **A small region, fixed sample size.** The mean of a statistic of the data in S is almost the
mean in the Poisson model, if S has small probability. The bound has no hidden constants. -/
theorem window_tv (μ : Measure ℝ) [IsProbabilityMeasure μ] {S : Set ℝ} (hS : MeasurableSet S)
    (hp : μ.real S ≤ 1/2) {n : ℕ} (hn : 4 ≤ n) {Φ : Batch → ℝ} (hΦ : Measurable[countField S] Φ)
    (h2 : MemLp Φ 2 (poissonSample μ n)) :
    |(∫ x, Φ (draw n x) ∂iidLaw μ n) - ∫ w, Φ w ∂poissonSample μ n| ≤
      √(2 * (μ.real S + 1/n) * ∫ w, Φ w ^ 2 ∂poissonSample μ n) := by
  set P := poissonSample μ (n:ℝ≥0)
  set p := μ.real S
  have hp0 : 0 ≤ p := measureReal_nonneg
  let q (k : ℕ) : ℝ := (poissonMeasure (n * (μ Sᶜ).toNNReal)).real {l | k + l = n} /
    (poissonMeasure (n:ℝ≥0)).real {n}
  let ϱ (w : Batch) : ℝ := q (countIn S w)
  have hpos : 0 < (poissonMeasure (n:ℝ≥0)).real {n} := by
    rw [poissonMeasure_real_singleton, NNReal.coe_natCast]
    have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hr : (((n:ℝ≥0) * (μ Sᶜ).toNNReal : ℝ≥0) : ℝ) = n * (1-p) := by
    push_cast
    rw [← measureReal_def, probReal_compl_eq_one_sub hS]
  have hq0 (k) : 0 ≤ q k := by positivity
  have hq1 (k) : q k ≤ 1 + 2*(p+1/n) := by
    refine (div_le_iff₀ hpos).mpr ((measureReal_mono ?_).trans (atom_ratio hn hp0 hp hr (n-k)))
    intro l hl
    simp only [mem_ofPred, mem_singleton_iff] at hl ⊢; omega
  have hϱ : Measurable[countField S] ϱ :=
    (measurable_of_countable q).comp (countIn_field hS subset_rfl)
  have hϱm : Measurable ϱ := hϱ.mono (countField_le S) le_rfl
  have hϱb : ∀ᵐ w ∂P, ‖ϱ w‖ ≤ 1 + 2*(p+1/n) := ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg (hq0 _)]; exact hq1 _
  have hϱi : Integrable ϱ P := Integrable.of_bound hϱm.aestronglyMeasurable _ hϱb
  have hϱ2 : MemLp ϱ 2 P := MemLp.of_bound hϱm.aestronglyMeasurable _ hϱb
  have e1 : ∫ w, ϱ w ∂P = 1 := by
    have h := local_density μ hS (n := n) (X := fun _ => 1) measurable_const (integrable_const _)
    simpa [ϱ, q] using h.symm
  have e2 : ∫ w, ϱ w ^ 2 ∂P ≤ 1 + 2*(p+1/n) := by
    have h := local_density μ hS hϱ hϱi
    simp only [sq]
    refine h.symm.trans_le ?_
    refine (integral_mono (integrable_iid hϱi) (integrable_const _)
      fun x => hq1 (countIn S (draw n x))).trans_eq (by simp)
  have e3 : ∫ w, (ϱ w - 1)^2 ∂P ≤ 2*(p+1/n) := by
    have h : ∫ w, (ϱ w - 1)^2 ∂P = ∫ w, ϱ w ^ 2 ∂P - 2 * ∫ w, ϱ w ∂P + 1 := by
      have e : (fun w => (ϱ w - 1)^2) = fun w => ϱ w ^ 2 - 2 * ϱ w + 1 := by funext w; ring
      have i1 : Integrable (fun w => ϱ w ^ 2 - 2 * ϱ w) P :=
        hϱ2.integrable_sq.sub (hϱi.const_mul 2)
      rw [e, integral_add i1 (integrable_const _),
        integral_sub hϱ2.integrable_sq (hϱi.const_mul 2), integral_const_mul]
      simp
    rw [h, e1]; linarith
  have hd : MemLp (fun w => ϱ w - 1) 2 P := hϱ2.sub (memLp_const 1)
  have hΦi : Integrable Φ P := h2.integrable one_le_two
  have hmul : Integrable (fun w => Φ w * (ϱ w - 1)) P := h2.integrable_mul hd
  have e4 : (∫ x, Φ (draw n x) ∂iidLaw μ n) - ∫ w, Φ w ∂P = ∫ w, Φ w * (ϱ w - 1) ∂P := by
    have i1 : Integrable (fun w => Φ w * ϱ w) P := h2.integrable_mul hϱ2
    rw [local_density μ hS hΦ hΦi]
    refine (integral_sub i1 hΦi).symm.trans ?_
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [ϱ, q]; ring
  have cs : (∫ w, Φ w * (ϱ w - 1) ∂P)^2 ≤ (∫ w, Φ w ^ 2 ∂P) * ∫ w, (ϱ w - 1)^2 ∂P := by
    have h (t : ℝ) : 0 ≤ (∫ w, Φ w ^ 2 ∂P) * (t*t) + (2 * ∫ w, Φ w * (ϱ w - 1) ∂P) * t +
        ∫ w, (ϱ w - 1)^2 ∂P := by
      have e : ∫ w, (t * Φ w + (ϱ w - 1))^2 ∂P = (∫ w, Φ w ^ 2 ∂P) * (t*t) +
          (2 * ∫ w, Φ w * (ϱ w - 1) ∂P) * t + ∫ w, (ϱ w - 1)^2 ∂P := by
        have e' : (fun w => (t * Φ w + (ϱ w - 1))^2) = fun w =>
            (t*t) * Φ w ^ 2 + (2*t) * (Φ w * (ϱ w - 1)) + (ϱ w - 1)^2 := by funext w; ring
        have i1 : Integrable (fun w => (t*t) * Φ w ^ 2 + (2*t) * (Φ w * (ϱ w - 1))) P :=
          (h2.integrable_sq.const_mul _).add (hmul.const_mul _)
        rw [e', integral_add i1 hd.integrable_sq,
          integral_add (h2.integrable_sq.const_mul _) (hmul.const_mul _),
          integral_const_mul, integral_const_mul]
        ring
      rw [← e]; exact integral_nonneg fun w => sq_nonneg _
    have h := discrim_le_zero h
    rw [discrim] at h; linarith
  rw [e4]
  refine abs_le_sqrt (cs.trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right e3 (integral_nonneg fun w => sq_nonneg _)

/-- The same bound with the variance. -/
theorem window_tv_var (μ : Measure ℝ) [IsProbabilityMeasure μ] {S : Set ℝ} (hS : MeasurableSet S)
    (hp : μ.real S ≤ 1/2) {n : ℕ} (hn : 4 ≤ n) {Φ : Batch → ℝ} (hΦ : Measurable[countField S] Φ)
    (h2 : MemLp Φ 2 (poissonSample μ n)) :
    |(∫ x, Φ (draw n x) ∂iidLaw μ n) - ∫ w, Φ w ∂poissonSample μ n| ≤
      √(2 * (μ.real S + 1/n) * Var[Φ; poissonSample μ n]) := by
  have h := window_tv μ hS hp hn (hΦ.sub_const (∫ w, Φ w ∂poissonSample μ n))
    (h2.sub (memLp_const _))
  have hi := h2.integrable one_le_two
  rw [integral_sub (integrable_iid hi) (integrable_const _),
    integral_sub hi (integrable_const _)] at h
  rw [variance_eq_integral hi.aemeasurable]
  simpa using h

end OracleCount.CLT
