module

public import RegularSecond.Counter.LineBase
public import RegularSecond.Counter.LineRegularBound
public import RegularSecond.GoalsLine

/-! # Passing from finite compact perturbations to the limiting density -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open LineValues

variable {g g' ψ : ℝ → ℝ} {N : ℕ → ℕ}

private theorem outside_unit {u : ℝ → ℝ} (h : ∀ x ∉ Icc (0:ℝ) 1, u x = 0) :
    ∀ x, 1 < |x| → u x = 0 := by
  intro x hx
  exact h x fun h' => hx.not_ge (by rw [abs_of_nonneg h'.1]; exact h'.2)

private theorem Bump.unit_supp (hb : Bump ψ) (m : ℕ) :
    ∀ x ∉ Icc (0:ℝ) 1, inc ψ m x = 0 ∧ incD ψ m x = 0 := by
  intro x hx
  exact (hb.facts m).2.2 x fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem partial_bound {q : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) (hw : Summable w) (hq : ∀ j x, ‖q j x‖ ≤ w j)
    (i : ℕ) (x : ℝ) :
    |g x + ∑ j ∈ Finset.range i, q j x| ≤ M + ∑' j, w j := by
  refine (abs_add_le _ _).trans (add_le_add (hM x) ?_)
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => hq j x)).trans ?_)
  exact hw.sum_le_tsum _ fun j _ => (norm_nonneg _).trans (hq j x)

/-- Dominated convergence for either mass or derivative energy. -/
private theorem integral_limit {q : ℕ → ℝ → ℝ} {w : ℕ → ℝ} (hg : Continuous g)
    (hs : ∀ x ∉ Icc (0:ℝ) 1, g x = 0) (hc : ∀ j, Continuous (q j))
    (hz : ∀ j, ∀ x ∉ Icc (0:ℝ) 1, q j x = 0) (hw : Summable w)
    (hq : ∀ j x, ‖q j x‖ ≤ w j) {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (h0 : Φ 0 = 0) :
    Tendsto (fun i => ∫ x, Φ (g x + ∑ j ∈ Finset.range i, q j x)) atTop
      (𝓝 (∫ x, Φ (g x + ∑' j, q j x))) := by
  obtain ⟨M, -, hM⟩ := (Ev.of_supp hg (outside_unit hs)).bound
  let B := M + ∑' j, w j
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hΦ.continuousOn
  refine tendsto_integral_of_dominated_convergence
    ((Icc (0:ℝ) 1).indicator (fun _ => L)) (fun i => ?_)
    ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp)))
    (fun i => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · exact (hΦ.comp (hg.add (continuous_finsetSum _ fun j _ => hc j))).aestronglyMeasurable
  · by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem hx]
      exact hL _ (abs_le.mp (partial_bound hM hw hq i x))
    · simp [indicator_of_notMem hx, hs x hx, fun j => hz j x hx, h0]
  · have ht : Summable (fun j => q j x) := .of_norm_bounded hw fun j => hq j x
    exact (hΦ.tendsto _).comp (tendsto_const_nhds.add ht.hasSum.tendsto_sum_nat)

/-- The compact series is a probability density with the asserted derivative on
both line domains. The finite derivative energies converge to its energy. -/
theorem Bump.limit (hb : Bump ψ) (hg : Smooth g g')
    (hs : ∀ x ∉ Icc (0:ℝ) 1, g x = 0) (hm : (∫ x, g x) = 1)
    (h16 : ∀ i, 16 ≤ N i) (hN : ∀ i, 16 * N i ≤ N (i+1))
    (hp : ∀ i : ℕ, ∀ x, 0 ≤ g x + ∑ j ∈ Finset.range i, inc ψ (N j) x) :
    (∀ Ω ∈ lineDomains, LineH1 Ω (lineF g ψ N) (lineD g' ψ N)) ∧
    HasCompactSupport (lineF g ψ N) ∧
    Tendsto (fun i => ∫ x, (g' x + ∑ j ∈ Finset.range i, incD ψ (N j) x)^2)
      atTop (𝓝 (∫ x, lineD g' ψ N x ^ 2)) := by
  obtain ⟨C, -, hC⟩ := hb.inc_bound
  have hw := (env_sum h16 hN).mul_left C
  have hq : ∀ j x, ‖inc ψ (N j) x‖ ≤ C * env (N j) :=
    fun j x => (hC _ (h16 j) x).1
  have hd : ∀ j x, ‖incD ψ (N j) x‖ ≤ C * env (N j) :=
    fun j x => (hC _ (h16 j) x).2
  have hz : ∀ j, ∀ x ∉ Icc (0:ℝ) 1, inc ψ (N j) x = 0 :=
    fun j x hx => (hb.unit_supp _ x hx).1
  have hz' : ∀ j, ∀ x ∉ Icc (0:ℝ) 1, incD ψ (N j) x = 0 :=
    fun j x hx => (hb.unit_supp _ x hx).2
  have hs' := LineValues.deriv_zero hg.deriv hs
  have hF : ∀ x ∉ Icc (0:ℝ) 1, lineF g ψ N x = 0 := fun x hx => by
    simp [lineF, hs x hx, fun j => hz j x hx]
  have hD : ∀ x ∉ Icc (0:ℝ) 1, lineD g' ψ N x = 0 := fun x hx => by
    simp [lineD, hs' x hx, fun j => hz' j x hx]
  have hsum (x : ℝ) : Summable fun j => inc ψ (N j) x :=
    .of_norm_bounded hw fun j => hq j x
  have hderiv (x : ℝ) : HasDerivAt (lineF g ψ N) (lineD g' ψ N x) x :=
    (hg.deriv x).add (hasDerivAt_tsum (g := fun j => inc ψ (N j))
      (g' := fun j => incD ψ (N j)) hw (fun j => (hb.facts _).1.deriv) hd (hsum 0) x)
  have hcF : Continuous (lineF g ψ N) :=
    continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hcD : Continuous (lineD g' ψ N) :=
    hg.cont'.add (continuous_tsum (f := fun j => incD ψ (N j))
      (fun j => (hb.facts _).1.cont') hw hd)
  refine ⟨fun Ω hΩ => ?_, HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun x hx => Classical.byContradiction fun h => hx (hF x h)), ?_⟩
  · refine ⟨fun x hx => ?_, fun x => ?_, integrable_of_supp hcF (outside_unit hF), ?_,
      memLp_of_supp hcF (outside_unit hF), memLp_of_supp hcD (outside_unit hD),
      fun x _ y _ => ?_⟩
    · have hn : x ∉ Icc (0:ℝ) 1 := by
        intro h
        apply hx
        rcases hΩ with rfl | rfl
        · exact mem_univ _
        · exact h.1
      exact ⟨hF x hn, hD x hn⟩
    · exact ge_of_tendsto (tendsto_const_nhds.add (hsum x).hasSum.tendsto_sum_nat)
        (.of_forall fun i => hp i x)
    · have ht := integral_limit (q := fun j => inc ψ (N j)) hg.cont hs
        (fun j => (hb.facts _).1.cont) hz hw hq continuous_id rfl
      refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' (.of_forall fun i => ?_))
      have hi : ∀ j ∈ Finset.range i, Integrable (inc ψ (N j)) :=
        fun j _ => integrable_of_supp (hb.facts _).1.cont (outside_unit (hz j))
      simp only [id_eq]
      rw [integral_add (integrable_of_supp hg.cont (outside_unit hs))
        (integrable_finsetSum _ hi), integral_finsetSum _ hi, hm]
      simp [fun n => (hb.facts n).2.1]
    · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv t) (hcD.intervalIntegrable _ _)).symm
  · exact integral_limit (q := fun j => incD ψ (N j)) hg.cont' hs'
      (fun j => (hb.facts _).1.cont') hz' hw hd (Φ := fun x => x^2)
      (by fun_prop) (by norm_num)

private theorem dev_zero {u : ℝ → ℝ} {h a : ℝ}
    (hs : ∀ x ∉ Icc (0:ℝ) 1, u x = 0) (hh : 0 < h) (hh' : h ≤ 1) :
    ∀ x ∉ Icc (-2:ℝ) 2, dev u h a x = 0 := by
  intro x hx
  apply dev_const (c := 0) hh
  intro y hy
  apply hs
  intro hy'
  obtain ⟨hl,hr⟩ := abs_le.mp (mem_cell_near hh hy)
  exact hx ⟨by linarith [hy'.1], by linarith [hy'.2]⟩

/-- A uniform perturbation estimate for compactly supported biases. -/
private theorem bias_sub_bound {u v : ℝ → ℝ} {B D h a : ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (hs : ∀ x ∉ Icc (0:ℝ) 1, u x = 0) (ht : ∀ x ∉ Icc (0:ℝ) 1, v x = 0)
    (hB : ∀ x, |u x| ≤ B) (hB' : ∀ x, |v x| ≤ B)
    (hD : ∀ x, |u x - v x| ≤ D) (hh : 0 < h) (hh' : h ≤ 1) :
    |bias u h a - bias v h a| ≤ 32 * B * D := by
  have du := (Ev.of_supp hu (outside_unit hs)).integrable hh a
  have dv := (Ev.of_supp hv (outside_unit ht)).integrable hh a
  let r := fun x => dev u h a x ^ 2 - dev v h a x ^ 2
  have h0 : ∀ x ∉ Icc (-2:ℝ) 2, r x = 0 := fun x hx => by
    simp [r, dev_zero (a := a) hs hh hh' x hx, dev_zero (a := a) ht hh hh' x hx]
  have hr (x : ℝ) : ‖r x‖ ≤ (4 * B) * (2 * D) := by
    have hu' := dev_le (a := a) hh hB x
    have hv' := dev_le (a := a) hh hB' x
    have ht' := dev_le (u := fun y => u y - v y) (a := a) hh hD x
    have heq : dev (fun y => u y - v y) h a x = dev u h a x - dev v h a x := by
      simp only [dev, avg, mass]
      rw [integral_sub (cont_cell hu _) (cont_cell hv _)]
      ring
    rw [heq] at ht'
    rw [Real.norm_eq_abs, show r x = _ from sq_sub_sq _ _, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) ht' (abs_nonneg _)
      (by linarith [abs_nonneg (dev u h a x)])
  have hbound := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Icc (-2:ℝ) 2) (f := r) (by simp) (fun x _ => hr x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0, volume_real_Icc_of_le (by norm_num),
    Real.norm_eq_abs] at hbound
  change |(∫ x, dev u h a x^2) - ∫ x, dev v h a x^2| ≤ _
  rw [← integral_sub du dv]
  exact hbound.trans_eq (by ring)

/-- Stopping just before frequency `N i` changes every bias at width at most
one by at most a fixed multiple of the first omitted envelope. -/
theorem Bump.bias_close (hb : Bump ψ) (hg : Smooth g g')
    (hs : ∀ x ∉ Icc (0:ℝ) 1, g x = 0) :
    ∃ C > (0:ℝ), ∀ N : ℕ → ℕ, (∀ i, 16 ≤ N i) → (∀ i, 16 * N i ≤ N (i+1)) →
      ∀ (i : ℕ) (h a : ℝ), 0 < h → h ≤ 1 →
      |bias (lineF g ψ N) h a - bias (fun x => g x + ∑ j ∈ Finset.range i,
        inc ψ (N j) x) h a| ≤ C * env (N i) := by
  obtain ⟨C,hC,hw⟩ := hb.inc_bound
  obtain ⟨M,hM,hgM⟩ := hg.ev.bound
  refine ⟨32 * (M + 8*C) * (2*C), by positivity, fun N h16 hN i h a hh hh' => ?_⟩
  have he := env_sum h16 hN
  have hsum := he.mul_left C
  have hq : ∀ j x, ‖inc ψ (N j) x‖ ≤ C * env (N j) :=
    fun j x => (hw _ (h16 j) x).1
  have hz : ∀ j, ∀ x ∉ Icc (0:ℝ) 1, inc ψ (N j) x = 0 :=
    fun j x hx => (hb.unit_supp _ x hx).1
  have ht (x : ℝ) : Summable fun j => inc ψ (N j) x :=
    .of_norm_bounded hsum fun j => hq j x
  have hB (k : ℕ) (x : ℝ) :
      |g x + ∑ j ∈ Finset.range k, inc ψ (N j) x| ≤ M + 8*C := by
    refine (partial_bound (q := fun j => inc ψ (N j)) hgM hsum hq k x).trans
      (add_le_add le_rfl ?_)
    rw [tsum_mul_left, mul_comm (8:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hC.le
    have hn : 1 ≤ (N 0:ℝ) := by exact_mod_cast (show 1 ≤ N 0 by have := h16 0; omega)
    have henv : env (N 0) ≤ 4 := by simpa [env] using env_anti le_rfl hn
    exact (env_tail h16 hN 0).trans (by linarith)
  have hB' (x : ℝ) : |lineF g ψ N x| ≤ M + 8*C :=
    le_of_tendsto (tendsto_const_nhds.add (ht x).hasSum.tendsto_sum_nat).abs
      (.of_forall fun k => hB k x)
  rw [mul_assoc (32 * _)]
  refine bias_sub_bound (hg.cont.add (continuous_tsum (f := fun j => inc ψ (N j))
      (fun j => (hb.facts _).1.cont) hsum hq))
    (hg.cont.add (continuous_finsetSum _ fun j _ => (hb.facts _).1.cont))
    (fun x hx => by simp [lineF, hs x hx, fun j => hz j x hx])
    (fun x hx => by simp [hs x hx, fun j => hz j x hx]) hB' (hB i) ?_ hh hh'
  intro x
  have ht' := (summable_nat_add_iff i).mpr (ht x)
  have hsum' := (summable_nat_add_iff i).mpr hsum
  rw [lineF, ← (ht x).sum_add_tsum_nat_add i, add_sub_add_left_eq_sub, add_sub_cancel_left,
    ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ht'.norm).trans
    ((ht'.norm.tsum_le_tsum (fun k => hq (k+i) x) hsum').trans ?_)
  rw [tsum_mul_left, mul_comm (2:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (env_tail h16 hN i) hC.le

end OracleCount.RegularSecond.Counter
