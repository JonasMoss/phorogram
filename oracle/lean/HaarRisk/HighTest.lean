module
public import HaarRisk.Test
public import GridCounts.CellAtom
import Mathlib.Tactic

/-! At high information rates a fixed partition with many cells on a
positive region needs many small standardized count errors. The central
Poisson atom bound gives a logarithmic charge per cell. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information SharpRisk

theorem small_window :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (l : ℝ≥0), 0 < l → ∀ w : ℝ, 1 ≤ w →
    (poissonMeasure l).real {k | |(k:ℝ) - l| ≤ w} ≤ 4*w*(H/√l) := by
  obtain ⟨H,hH,h⟩ := poisson_atom_sup
  refine ⟨H,hH,fun l hl w hw => ?_⟩
  let s := Finset.Icc ⌊(l:ℝ)-w⌋₊ ⌊(l:ℝ)+w⌋₊
  have hw' : 0 ≤ w := by linarith
  have hcard : (s.card:ℝ) ≤ 4*w := by
    have hle := Nat.floor_mono (show (l:ℝ)-w ≤ (l:ℝ)+w by linarith)
    rw [show s = _ from rfl, Nat.card_Icc, Nat.cast_sub (hle.trans (Nat.le_succ _)),
      Nat.cast_succ]
    linarith [Nat.lt_floor_add_one ((l:ℝ)-w), Nat.floor_le
      (show 0 ≤ (l:ℝ)+w by positivity)]
  have sub : {k : ℕ | |(k:ℝ) - l| ≤ w} ⊆ ⋃ i ∈ s, {i} := by
    intro k hk
    obtain ⟨h1,h2⟩ := abs_le.mp (show |(k:ℝ) - l| ≤ w from hk)
    refine mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
    · exact (Nat.floor_mono (show (l:ℝ)-w ≤ k by linarith)).trans_eq (Nat.floor_natCast _)
    · exact Nat.le_floor (by linarith)
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le s
    (fun i => {i})).trans ?_)
  refine (Finset.sum_le_sum (fun i (_ : i ∈ s) => h l hl i)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

private def tilt (r a : ℝ) (l : ℝ≥0) (k : ℕ) :=
  exp (log r/8 - r*a*occWeight l k)

private theorem tilt_le {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (l : ℝ≥0) (k : ℕ) :
    tilt r a l k ≤ exp (log r/8) := by
  unfold tilt occWeight
  exact exp_le_exp.mpr (sub_le_self _ (by positivity))

private theorem tilt_one {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r : ℝ in atTop, ∀ l : ℝ≥0, exp (log r/8)^4 ≤ (l:ℝ) →
      (∫ k, tilt r a l k ∂poissonMeasure l) ≤ 1 := by
  obtain ⟨H,hH,hwin⟩ := small_window
  have hxlim : Tendsto (fun r => exp (log r/8)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_log_atTop.atTop_div_const (by norm_num : (0:ℝ)<8))
  filter_upwards [eventually_gt_atTop 0, hxlim.eventually (eventually_ge_atTop (8*H)),
    hxlim.eventually (eventually_ge_atTop (2/a))] with r hr hxH hxa
  intro l hl
  let x := exp (log r/8)
  have hx : 0 < x := exp_pos _
  have hx1 : 1 ≤ x := by change 8*H ≤ x at hxH; linarith
  have hxr : x^8 = r := by
    unfold x
    rw [← Real.exp_natCast_mul,show (↑(8:ℕ):ℝ)*(log r/8) = log r by norm_num; ring,exp_log hr]
  have hl' : 0 < (l:ℝ) := lt_of_lt_of_le (by positivity) hl
  let w := √l / x^2
  have hw : 1 ≤ w := by
    rw [show w = _ from rfl,le_div_iff₀ (by positivity),one_mul,Real.le_sqrt (by positivity) hl'.le]
    exact (show (x^2)^2 = x^4 by ring).trans_le hl
  let S := {k : ℕ | |(k:ℝ) - l| ≤ w}
  have hS : MeasurableSet S := Set.to_countable S |>.measurableSet
  have hP : (poissonMeasure l).real S * x ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_right (hwin l hl' w hw) hx.le).trans ?_
    have heq : 4*w*(H/√l)*x = 4*H/x := by unfold w; field_simp
    rw [heq,div_le_iff₀ hx]
    change 8*H ≤ x at hxH
    linarith
  have hi : Integrable (tilt r a l) (poissonMeasure l) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable x
      (ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (show 0 ≤ tilt r a l k from (exp_pos _).le)]
        exact tilt_le ha hr l k)
  have h1 := (integrable_const (μ := poissonMeasure l) x).indicator hS
  have h2 := integrable_const (μ := poissonMeasure l) (1/2:ℝ)
  refine (integral_mono hi (h1.add h2) ?_).trans ?_
  · intro k
    simp only [Pi.add_apply]
    by_cases hk : k ∈ S
    · rw [indicator_of_mem hk]
      exact (tilt_le ha hr l k).trans (le_add_of_nonneg_right (by norm_num))
    rw [indicator_of_notMem hk,zero_add]
    have hk' : w ≤ |(k:ℝ) - l| := le_of_not_ge hk
    have hW : 1/x^4 ≤ occWeight l k := by
      have hh := pow_le_pow_left₀ (by linarith : 0 ≤ w) hk' 2
      rw [sq_abs,show w^2 = (l:ℝ)/x^4 by unfold w; rw [div_pow,Real.sq_sqrt hl'.le,← pow_mul]] at hh
      rw [occWeight,le_div_iff₀ hl']
      simpa [div_eq_mul_inv,mul_comm] using hh
    have hbig : 2*x ≤ r*a*occWeight l k := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ r*a))
      rw [← hxr,show x^8*a*(1/x^4) = x^3*a*x by field_simp]
      have h3 := le_self_pow₀ hx1 (by decide : (3:ℕ) ≠ 0)
      exact mul_le_mul_of_nonneg_right (le_trans ((div_le_iff₀ ha).mp hxa)
        (mul_le_mul_of_nonneg_right h3 ha.le)) hx.le
    rw [tilt,Real.exp_sub,div_le_iff₀ (exp_pos _)]
    change x ≤ _
    linarith [add_one_le_exp (r*a*occWeight l k)]
  · simp only [Pi.add_apply]
    rw [integral_add h1 h2,integral_indicator_const _ hS,integral_const,probReal_univ,
      one_smul,smul_eq_mul]
    linarith

private def jointTest {ι : Type} [Fintype ι] (r a b : ℝ) (l : ι → ℝ≥0) (k : ι → ℕ) :=
  exp (b * Fintype.card ι - r*a * ∑ i, occWeight (l i) (k i))

private theorem joint_bound {ι : Type} [Fintype ι] {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (b : ℝ) (l : ι → ℝ≥0) (k : ι → ℕ) : jointTest r a b l k ≤ exp (b * Fintype.card ι) := by
  unfold jointTest
  apply exp_le_exp.mpr
  exact sub_le_self _ (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => by unfold occWeight; positivity))

private theorem joint_mean {ι : Type} [Fintype ι] {a r b : ℝ} (l : ι → ℝ≥0)
    (h : ∀ i, (∫ k, exp (b - r*a*occWeight (l i) k) ∂poissonMeasure (l i)) ≤ 1) :
    (∫ k, jointTest r a b l k ∂Measure.pi (fun i => poissonMeasure (l i))) ≤ 1 := by
  have he (k : ι → ℕ) : jointTest r a b l k = ∏ i, exp (b - r*a*occWeight (l i) (k i)) := by
    unfold jointTest
    rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [mul_comm]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (fun i (k : ℕ) => exp (b - r*a*occWeight (l i) k))]
  exact Finset.prod_le_one₀ (fun i _ => integral_nonneg fun _ => (exp_pos _).le)
    (fun i _ => h i)

variable {f : ℝ → ℝ} {d C : ℝ}

private theorem rate_lower (hf : H1Density f) {n : ℕ} {e : ℝ × ℝ}
    (h0 : 0 ≤ e.1) (hw : e.1 < e.2) (h1 : e.2 ≤ 1)
    (hd : 0 < d) (hfd : ∀ x ∈ Icc e.1 e.2, d ≤ f x)
    {τ : ℝ} (ht : τ ≤ widthScale n*(e.2-e.1)) :
    d*τ*widthScale n^2 ≤ (cellRate f n e : ℝ) := by
  have eq : (cellRate f n e : ℝ) = n * (prim (ext f) e.2 - prim (ext f) e.1) := by
    rw [cellRate,NNReal.coe_mul,NNReal.coe_natCast,← hf.law_ext]
    exact congrArg ((n:ℝ) * ·) (densLaw_Ico hf.dens h0 hw.le h1)
  rw [eq]
  have hp : d*(e.2-e.1) ≤ prim (ext f) e.2 - prim (ext f) e.1 := by
    rw [prim_sub hf.dens.cont]
    have h := intervalIntegral.integral_mono_on hw.le (μ := volume)
      (intervalIntegrable_const (c := d)) (hf.dens.cont.intervalIntegrable _ _) (fun x hx => by
        rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨h0.trans hx.1,hx.2.trans h1⟩)]
        exact hfd x hx)
    simpa [mul_comm] using h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n))
  rw [← scale_cube]
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ d * widthScale n^2)]

private theorem charge_subset (hf : H1Density f) (hd : 0 < d) {n : ℕ} (hn : 0 < n)
    (X : Fin n → ℝ) {B L : Bins} (hb : FreePartition B) (hs : L ⊆ B)
    (hfd : ∀ e ∈ L, ∀ x ∈ Icc e.1 e.2, d ≤ f x) :
    d * ∑ e : ↥L, occWeight (cellRate f n e.val) (obs X e.val) ≤ n * lossOf f X L := by
  rw [← Finset.sum_subtype L (fun _ => Iff.rfl)
    (fun e => occWeight (cellRate f n e) (obs X e)), lossOf, Finset.mul_sum, Finset.mul_sum]
  · apply Finset.sum_le_sum
    intro e he
    obtain ⟨h0,hw,h1⟩ := hb.proper e (hs he)
    exact cell_charge hf hd (hfd e he) hn X e h0 hw h1 le_rfl le_rfl


/-- Exponential charge per eligible cell, even if loss is measured
only over the chosen subfamily. -/
theorem local_test_of_tilt (hf : H1Density f) (hd : 0 < d) (hC : 0 ≤ C)
    {r b N : ℝ} (hr : 0 < r)
    (htilt : ∀ l : ℝ≥0, N ≤ (l:ℝ) →
      (∫ k, exp (b - r*(d/(C+1))*occWeight l k) ∂poissonMeasure l) ≤ 1) :
    ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop, ∀ B : Bins,
    FreePartition B → ∀ L : Bins, L ⊆ B →
    (∀ e ∈ L, τ ≤ widthScale n*(e.2-e.1) ∧ ∀ x ∈ Set.Icc e.1 e.2, d ≤ f x) →
    (sampleLaw f n).real {X | widthScale n^2 * lossOf f X L ≤ C+1} ≤
      Real.exp ((r+1)*widthScale n - b * L.card) := by
  have := hf.prob
  obtain ⟨M,hM,htrans⟩ := iid_count_transfer (densLaw f)
  let a := d/(C+1)
  have ha : 0 < a := by unfold a; positivity
  intro τ hτ
  have hrate : Tendsto (fun n => d*τ*widthScale n^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp scale_top).const_mul_atTop (by positivity)
  filter_upwards [hrate.eventually (eventually_ge_atTop (N)), sqrt_absorb M,
    eventually_gt_atTop 0,scale_top.eventually (eventually_gt_atTop 0)]
    with n hnlarge hM' hn hm
  intro B hb L hs hL
  let S := fun e : ↥L => Ico e.val.1 e.val.2
  let l := fun e : ↥L => cellRate f n e.val
  let K := fun X : Fin n → ℝ => fun e : ↥L => obs X e.val
  have hdj : Pairwise (fun i j => Disjoint (S i) (S j)) :=
    fun i j hij => hb.disjoint (hs i.property) (hs j.property) (fun eq => hij (Subtype.ext eq))
  have hrate' (e : ↥L) : N ≤ (l e:ℝ) := by
    obtain ⟨h0,hw,h1⟩ := hb.proper e.val (hs e.property)
    exact hnlarge.trans (rate_lower hf h0 hw h1 hd (hL e.val e.property).2 (hL e.val e.property).1)
  let F := jointTest r a b l
  have hmean : (∫ X, F (K X) ∂sampleLaw f n) ≤ exp (widthScale n) := by
    refine (htrans n hn (fun _ => measurableSet_Ico) hdj F
      (fun _ => (exp_pos _).le) ⟨_,joint_bound ha hr b l⟩).trans ?_
    exact (mul_le_of_le_one_right (mul_nonneg (zero_le_one.trans hM) (sqrt_nonneg _))
      (joint_mean (r := r) (a := a) (b := b) l (fun e => htilt _ (hrate' e)))).trans hM'
  have := sampleLaw_prob hf n
  have hk : Measurable K := Measurable.of_eval fun e =>
    (measurable_countIn measurableSet_Ico).comp (measurable_draw n)
  have hi : Integrable (fun X => F (K X)) (sampleLaw f n) := by
    refine Integrable.of_bound ((measurable_of_countable F).comp hk).aestronglyMeasurable
      (exp (b * Fintype.card ↥L)) (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ F (K X) from (exp_pos _).le)]
    exact joint_bound ha hr b l _
  let z := exp (b * L.card - r*widthScale n)
  have sub : {X | widthScale n^2 * lossOf f X L ≤ C+1} ⊆ {X | z ≤ F (K X)} := by
    intro X hx
    change widthScale n^2 * lossOf f X L ≤ C+1 at hx
    change exp _ ≤ jointTest _ _ _ _ _
    rw [jointTest,Fintype.card_coe]
    apply exp_le_exp.mpr
    have hsum := charge_subset hf hd hn X hb hs (fun e he => (hL e he).2)
    rw [← scale_cube] at hsum
    have hnoise : r*a*(∑ e : ↥L, occWeight (l e) (K X e)) ≤ r*widthScale n := by
      change r*(d/(C+1))*(∑ e : ↥L, occWeight (cellRate f n e.val) (obs X e.val)) ≤ _
      rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      have hh := mul_le_mul_of_nonneg_left hx hm.le
      linarith only [mul_le_mul_of_nonneg_left hsum hr.le,mul_le_mul_of_nonneg_left hh hr.le]
    exact sub_le_sub_left hnoise _
  refine (measureReal_mono sub).trans ?_
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => (exp_pos _).le) hi z
  apply le_of_mul_le_mul_left _ (show 0 < z from exp_pos _)
  refine (h.trans hmean).trans_eq ?_
  unfold z
  rw [← Real.exp_add]
  congr 1
  ring

/-- Exponential charge per eligible cell, even if loss is measured
only over the chosen subfamily. -/
theorem local_test (hf : H1Density f) (hd : 0 < d) (hC : 0 ≤ C) :
    ∀ᶠ r : ℝ in atTop, ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop, ∀ B : Bins,
    FreePartition B → ∀ L : Bins, L ⊆ B →
    (∀ e ∈ L, τ ≤ widthScale n*(e.2-e.1) ∧ ∀ x ∈ Set.Icc e.1 e.2, d ≤ f x) →
    (sampleLaw f n).real {X | widthScale n^2 * lossOf f X L ≤ C+1} ≤
      Real.exp ((r+1)*widthScale n - log r/8 * L.card) := by
  have ha : 0 < d/(C+1) := by positivity
  filter_upwards [tilt_one ha,eventually_gt_atTop 0] with r htilt hr
  exact local_test_of_tilt hf hd hC hr (N := exp (log r/8)^4) htilt

/-- Uniformly over fixed partitions with enough long positive-density cells,
the probability of bounded loss is exponentially small at the required rate. -/
theorem high_test (hf : H1Density f) (hd : 0 < d) (hC : 0 ≤ C) :
    ∀ᶠ r : ℝ in atTop, ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop, ∀ B : Bins,
    FreePartition B → ∀ L : Bins, L ⊆ B →
    (∀ e ∈ L, τ ≤ widthScale n*(e.2-e.1) ∧ ∀ x ∈ Set.Icc e.1 e.2, d ≤ f x) →
    64*r / Real.log r * widthScale n ≤ (L.card:ℝ) →
    (sampleLaw f n).real {X | widthScale n^2 * lossOf f X B ≤ C+1} ≤
      Real.exp (-(4*(r+1)*widthScale n)) := by
  filter_upwards [local_test hf hd hC,eventually_gt_atTop 2] with r hr hr2
  have hlog := Real.log_pos (by linarith : 1 < r)
  intro τ hτ
  filter_upwards [hr τ hτ,scale_top.eventually (eventually_gt_atTop 0)] with n hn hm
  intro B hb L hs hL hcard
  have := sampleLaw_prob hf n
  have sub : {X : Fin n → ℝ | widthScale n^2 * lossOf f X B ≤ C+1} ⊆
      {X | widthScale n^2 * lossOf f X L ≤ C+1} := by
    intro X hx
    have hl : lossOf f X L ≤ lossOf f X B :=
      Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun e he _ => OracleCount.binLossOf_nonneg (hb.proper e he).2.1.le)
    exact (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans hx
  refine ((measureReal_mono sub).trans (hn B hb L hs hL)).trans (exp_le_exp.mpr ?_)
  have hcount : 8*r*widthScale n ≤ log r/8 * (L.card:ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ log r/8))
    exact le_of_eq (by field_simp; ring)
  linarith only [hcount,hm,mul_lt_mul_of_pos_right hr2 hm]

end OracleCount.HaarRisk
