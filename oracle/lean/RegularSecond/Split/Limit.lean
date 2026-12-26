module
public import RegularSecond.Split.Packet

/-! # Compactly supported limits of smooth separating stages

The densities converge uniformly and their derivatives converge in L².
Interval integrals against the derivatives pass to the limit by continuity of
the L² inner product. The resulting density and derivative work simultaneously
on the line and on the half-line. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split

open LineValues

private theorem outside_four {u : ℝ → ℝ} (h : ∀ x ∉ Icc (0:ℝ) 4, u x = 0) :
    ∀ x, 4 < |x| → u x = 0 := by
  intro x hx
  exact h x fun h' => hx.not_ge (abs_le.mpr ⟨by linarith [h'.1], h'.2⟩)

private theorem decay {d : ℕ → ℝ} (hr : ∀ i, d (i+1) ≤ d i / 2) (i j : ℕ) :
    d (j+i) ≤ d i * (1/2)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add, pow_succ]
    exact (hr _).trans (by linarith)

private theorem geometric_limit {X : Type*} [MetricSpace X] [CompleteSpace X]
    {u : ℕ → X} {d : ℕ → ℝ} (hr : ∀ i, d (i+1) ≤ d i / 2)
    (hu : ∀ i, dist (u i) (u (i+1)) ≤ d i) :
    ∃ x, Tendsto u atTop (𝓝 x) ∧ ∀ i, dist x (u i) ≤ 2 * d i := by
  have hs (i j : ℕ) : dist (u (j+i)) (u (j+1+i)) ≤ d i * (1/2)^j := by
    rw [Nat.succ_add]
    exact (hu _).trans (decay hr i j)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric
    (1/2) (d 0) (by norm_num) (show ∀ j, dist (u j) (u (j+1)) ≤ _ by simpa using hs 0))
  refine ⟨x, hx, fun i => ?_⟩
  have h := dist_le_of_le_geometric_of_tendsto₀ (1/2) (d i) (f := fun j => u (j+i))
    (by norm_num) (hs i) (hx.comp (tendsto_add_atTop_nat i))
  rw [zero_add, dist_comm] at h
  exact h.trans_eq (by ring)

private theorem norm_sq {w : ℝ → ℝ} {W : Lp ℝ 2 (volume : Measure ℝ)} (h : W =ᵐ[volume] w) :
    ‖W‖ ^ 2 = ∫ x, w x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  simp only [Real.inner_apply, hx, sq]

/-- Convergence of the derivatives, choosing a representative that is zero
everywhere outside the support interval. -/
private theorem slope_limit (v : ℕ → ℝ → ℝ) (d : ℕ → ℝ)
    (hc : ∀ i, Continuous (v i)) (hk : ∀ i, ∀ x ∉ Icc (0:ℝ) 4, v i x = 0)
    (hd : ∀ i, 0 < d i) (hr : ∀ i, d (i+1) ≤ d i / 2)
    (hv : ∀ i, (∫ x, (v (i+1) x - v i x)^2) ≤ (d i)^2) :
    ∃ V : ℝ → ℝ, (∀ x ∉ Icc (0:ℝ) 4, V x = 0) ∧ MemLp V 2 volume ∧
      Tendsto (fun i => ∫ x, (v i x)^2) atTop (𝓝 (∫ x, (V x)^2)) ∧
      ∀ x y, Tendsto (fun i => ∫ t in x..y, v i t) atTop (𝓝 (∫ t in x..y, V t)) := by
  have hm (i) := memLp_of_supp (hc i) (outside_four (hk i))
  let w (i) := (hm i).toLp (v i)
  have hw (i) : w i =ᵐ[volume] v i := (hm i).coeFn_toLp
  have hb (i) : dist (w i) (w (i+1)) ≤ d i := by
    rw [dist_comm, dist_eq_norm]
    apply le_of_sq_le_sq _ (hd i).le
    refine (norm_sq ?_).trans_le (hv i)
    filter_upwards [Lp.coeFn_sub (w (i+1)) (w i), hw i, hw (i+1)] with x hx h1 h2
    simp only [hx, Pi.sub_apply, h1, h2]
  obtain ⟨W, ht, _⟩ := geometric_limit hr hb
  let V := (Icc (0:ℝ) 4).indicator (fun x => W x)
  have hV : W =ᵐ[volume] V := by
    obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
    have hw' : ∀ᵐ x, ∀ i, w i x = v i x := ae_all_iff.mpr hw
    filter_upwards [hφ, hw'] with x hx he
    by_cases hx' : x ∈ Icc (0:ℝ) 4
    · exact (indicator_of_mem hx' _).symm
    rw [show V x = 0 by exact indicator_of_notMem hx' _]
    exact tendsto_nhds_unique hx (tendsto_const_nhds.congr' (.of_forall fun i =>
      (he (φ i) |>.trans (hk (φ i) x hx')).symm))
  refine ⟨V, fun _ hx => indicator_of_notMem hx _, (Lp.memLp W).ae_eq hV, ?_, ?_⟩
  · rw [← norm_sq hV]
    exact (ht.norm.pow 2).congr' (.of_forall fun i => norm_sq (hw i))
  have hset (x y : ℝ) : Tendsto (fun i => ∫ t in Ioc x y, v i t) atTop
      (𝓝 (∫ t in Ioc x y, V t)) := by
    have hfin : volume (Ioc x y) ≠ ⊤ := by simp
    let e := indicatorConstLp 2 measurableSet_Ioc hfin (1:ℝ)
    have htest {U : Lp ℝ 2 (volume : Measure ℝ)} {u : ℝ → ℝ} (hu : U =ᵐ[volume] u) :
        inner ℝ e U = ∫ t in Ioc x y, u t := by
      rw [show inner ℝ e U = _ from L2.inner_indicatorConstLp_one measurableSet_Ioc hfin U]
      exact integral_congr_ae (ae_restrict_of_ae hu)
    rw [← htest hV]
    exact ((tendsto_const_nhds (x := e)).inner (𝕜 := ℝ) ht).congr'
      (.of_forall fun i => htest (hw i))
  exact fun x y => (hset x y).sub (hset y x)

private theorem dev_zero {u : ℝ → ℝ} {h a : ℝ}
    (hs : ∀ x ∉ Icc (0:ℝ) 4, u x = 0) (hh : 0 < h) (hh' : h ≤ 1) :
    ∀ x ∉ Icc (-1:ℝ) 5, dev u h a x = 0 := by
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
    (hs : ∀ x ∉ Icc (0:ℝ) 4, u x = 0) (ht : ∀ x ∉ Icc (0:ℝ) 4, v x = 0)
    (hB : ∀ x, |u x| ≤ B) (hB' : ∀ x, |v x| ≤ B)
    (hD : ∀ x, |u x - v x| ≤ D) (hh : 0 < h) (hh' : h ≤ 1) :
    |bias u h a - bias v h a| ≤ 48 * B * D := by
  have du := (Ev.of_supp hu (outside_four hs)).integrable hh a
  have dv := (Ev.of_supp hv (outside_four ht)).integrable hh a
  let r := fun x => dev u h a x ^ 2 - dev v h a x ^ 2
  have h0 : ∀ x ∉ Icc (-1:ℝ) 5, r x = 0 := fun x hx => by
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
    (s := Icc (-1:ℝ) 5) (f := r) (by simp) (fun x _ => hr x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0, volume_real_Icc_of_le (by norm_num),
    Real.norm_eq_abs] at hbound
  change |(∫ x, dev u h a x^2) - ∫ x, dev v h a x^2| ≤ _
  rw [← integral_sub du dv]
  exact hbound.trans_eq (by ring)

/-- Common compact limit of smooth stages on the two line domains. Derivative
energies converge and all widths up to one share the same bias error bound. -/
theorem compact_limit (g v : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (hs : ∀ i, Smooth (g i) (v i))
    (hk : ∀ i, ∀ x ∉ Icc (0:ℝ) 4, g i x = 0)
    (hp : ∀ i x, 0 ≤ g i x) (hm : ∀ i, (∫ x, g i x) = 1)
    (hd : ∀ i, 0 < d i) (hr : ∀ i, d (i+1) ≤ d i / 2)
    (hg : ∀ i x, |g (i+1) x - g i x| ≤ d i)
    (hv : ∀ i, (∫ x, (v (i+1) x - v i x)^2) ≤ (d i)^2) :
    ∃ F V : ℝ → ℝ, (∀ Ω ∈ lineDomains, LineH1 Ω F V) ∧ HasCompactSupport F ∧
      Tendsto (fun i => ∫ x, (v i x)^2) atTop (𝓝 (∫ x, (V x)^2)) ∧
      ∃ K > (0:ℝ), ∀ i h a, 0 < h → h ≤ 1 → |bias F h a - bias (g i) h a| ≤ K * d i := by
  obtain ⟨V,hV,hV2,henergy,hint⟩ := slope_limit v d (fun i => (hs i).cont')
    (fun i => deriv_zero (hs i).deriv (hk i)) hd hr hv
  have hgeo (x : ℝ) (i) : dist (g i x) (g (i+1) x) ≤ d i := by
    rw [dist_comm, Real.dist_eq]
    exact hg i x
  choose F hF hclose using fun x => geometric_limit hr (hgeo x)
  have hzero : Tendsto d atTop (𝓝 0) := by
    refine squeeze_zero (fun i => (hd i).le) (fun i => decay hr 0 i) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).const_mul (d 0)
  have hzero' : Tendsto (fun i => 2 * d i) atTop (𝓝 0) := by simpa using hzero.const_mul 2
  have huni : TendstoUniformly g F atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [hzero'.eventually (gt_mem_nhds hε)] with i hi x
    exact (hclose x i).trans_lt hi
  have hc : Continuous F := huni.continuous (.of_forall fun i => (hs i).cont)
  have h0 : ∀ x ∉ Icc (0:ℝ) 4, F x = 0 := fun x hx =>
    tendsto_nhds_unique (hF x) (tendsto_const_nhds.congr' (.of_forall fun i => (hk i x hx).symm))
  have hf := integrable_of_supp hc (outside_four h0)
  have hmass : (∫ x, F x) = 1 := by
    suffices |(∫ x, F x) - 1| ≤ 0 by simpa [sub_eq_zero] using this
    have ht : Tendsto (fun i => 2 * d i * 4) atTop (𝓝 0) := by simpa using hzero'.mul_const 4
    refine ge_of_tendsto ht (.of_forall fun i => ?_)
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0:ℝ) 4)
      (f := fun x => F x - g i x) (C := 2 * d i) (by simp)
      (fun x _ => by rw [← dist_eq_norm]; exact hclose x i)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [h0 x hx, hk i x hx, sub_zero]), volume_real_Icc_of_le (by norm_num), sub_zero,
        integral_sub hf (integrable_of_supp (hs i).cont (outside_four (hk i))), hm,
        Real.norm_eq_abs] at h
    exact h
  refine ⟨F, V, fun Ω hΩ => ?_, HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun x hx => Classical.byContradiction fun h => hx (h0 x h)), henergy, ?_⟩
  · refine ⟨fun x hx => ?_, fun x => ge_of_tendsto (hF x) (.of_forall fun i => hp i x),
      hf, hmass, memLp_of_supp hc (outside_four h0), hV2, fun x _ y _ => ?_⟩
    · have hn : x ∉ Icc (0:ℝ) 4 := by
        intro h
        apply hx
        rcases hΩ with rfl | rfl
        · exact mem_univ _
        · exact h.1
      exact ⟨h0 x hn, hV x hn⟩
    · refine tendsto_nhds_unique ((hF y).sub (hF x)) ((hint x y).congr' (.of_forall fun i => ?_))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hs i).deriv t) ((hs i).cont'.intervalIntegrable _ _)
  · obtain ⟨M, hM, hb⟩ := (Ev.of_supp hc (outside_four h0)).bound
    have hd0 := hd 0
    let B := M + 2 * d 0
    have hfB (x) : |F x| ≤ B := (hb x).trans (by unfold B; linarith)
    refine ⟨96 * B, by unfold B; positivity, fun i h a hh hh' => ?_⟩
    have hD (x) : |F x - g i x| ≤ 2 * d i := hclose x i
    have hi : d i ≤ d 0 := by
      have := antitone_nat_of_succ_le (f := d) (fun n => by linarith [hr n, hd n])
      exact this (Nat.zero_le i)
    have hgB (x) : |g i x| ≤ B := by
      have htri := abs_sub_abs_le_abs_sub (g i x) (F x)
      rw [abs_sub_comm] at htri
      unfold B
      linarith [hD x, hb x]
    exact (bias_sub_bound (a := a) hc (hs i).cont h0 (hk i) hfB hgB hD hh hh').trans_eq
      (by ring)

end OracleCount.RegularSecond.Split
