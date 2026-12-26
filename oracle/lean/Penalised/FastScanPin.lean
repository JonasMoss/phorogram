module
public import Penalised.FastScanBessel
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! A compact pair of radial bridges in the explicit three-coordinate
representation. The scan path is independent of the bridges. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanPin
open MeasureTheory ProbabilityTheory Set Real Filter Topology ScanBlocks ScanRadial
open ScanBessel ScanLocal OracleCount.Penalised.Local

abbrev Ends := Triple × Triple
abbrev Pair := Paths × Paths

def slope (T : ℝ) (v : Triple) (X : Paths) : Triple := T⁻¹ • (v - sample T X)

def ray (X : Paths) (u : Triple) (t : ℝ) := radius (sample t X + t • u)

theorem bridge_formula {T : ℝ} (v : Triple) (X : Paths) (t : ℝ) :
    ray X (slope T v X) t =
      radius (sample t X - (t/T) • sample T X + (t/T) • v) := by
  unfold ray slope
  rw [smul_smul,← div_eq_mul_inv,smul_sub]
  congr 1
  abel

theorem pinned {T : ℝ} (hT : 0 < T) (v : Triple) (X : Paths) :
    ray X (slope T v X) T = radius v := by
  rw [bridge_formula,div_self hT.ne',one_smul,one_smul,sub_self,zero_add]

def field (H : ℝ) (p : (Pair × ℝ × Ends) × ℝ) :=
  let X := p.1.1
  let c := p.1.2.1
  let u := p.1.2.2
  c * (ray X.1 u.1 (max (H-p.2) 0) + ray X.2 u.2 (max (p.2-H) 0))

theorem continuous_field (H : ℝ) : Continuous (field H) := by
  unfold field ray radius ScanRadial.sq sample incr
  fun_prop

def offset (H : ℝ) : C(Pair × ℝ × Ends, Local.Path) :=
  (⟨field H,continuous_field H⟩ : C((Pair × ℝ × Ends) × ℝ,ℝ)).curry

theorem base (H c : ℝ) (X : Pair) : offset H (X,c,0) = joined H c X := by
  ext t
  change field H ((X,c,0),t) = _
  simp [field,ray,joined,radial]

theorem nonneg (H : ℝ) {c : ℝ} (hc : 0 ≤ c) (u : Ends) (X : Pair) (t : ℝ) :
    0 ≤ offset H (X,c,u) t :=
  mul_nonneg hc (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))

def slopes (S T : ℝ) (v : Ends) (X : Pair) : Ends :=
  (slope S v.1 X.1,slope T v.2 X.2)

def bridges (H c S T : ℝ) (v : Ends) (X : Pair) : Local.Path :=
  offset H (X,c,slopes S T v X)

theorem meas (H c S T : ℝ) (v : Ends) : Measurable (bridges H c S T v) := by
  apply (offset H).continuous.measurable.comp
  unfold slopes slope sample incr
  fun_prop

def standardized (T : ℝ) := Prod.map (ScanBessel.eval T)
  (Prod.map (ScanBessel.eval T) (ScanBessel.eval T))

theorem reduction {T : ℝ} (hT : 0 < T) (v : Triple) (X : Paths) :
    slope T v X = T⁻¹ • v - (√T)⁻¹ • standardized T X := by
  have he : standardized T X = (√T)⁻¹ • sample T X := by
    ext <;> simp [standardized,Prod.map,ScanBessel.eval,sample,div_eq_inv_mul]
  rw [slope,smul_sub,he,smul_smul,← mul_inv,← pow_two,sq_sqrt hT.le]

variable {S T : ℕ → ℝ} {v : ℕ → Ends}

theorem slopes_limit (hS : Tendsto S atTop atTop) (hT : Tendsto T atTop atTop)
    (hl : Tendsto (fun n => (S n)⁻¹ • (v n).1) atTop (𝓝 0))
    (hr : Tendsto (fun n => (T n)⁻¹ • (v n).2) atTop (𝓝 0)) :
    TendstoInMeasure pairLaw (fun n => slopes (S n) (T n) (v n)) atTop (fun _ => 0) := by
  let F := fun (n : ℕ) (z : Ends) =>
    ((S n)⁻¹ • (v n).1 - (√(S n))⁻¹ • z.1,(T n)⁻¹ • (v n).2 - (√(T n))⁻¹ • z.2)
  have h : TendstoInMeasure (normal3.prod normal3) F atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n => (show Continuous (F n) by unfold F; fun_prop).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    have h₁ := hl.sub ((tendsto_sqrt_atTop.comp hS).inv_tendsto_atTop.smul
      (tendsto_const_nhds (x := z.1)))
    have h₂ := hr.sub ((tendsto_sqrt_atTop.comp hT).inv_tendsto_atTop.smul
      (tendsto_const_nhds (x := z.2)))
    simp only [zero_smul,sub_zero] at h₁ h₂
    exact h₁.prodMk_nhds h₂
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [hS.eventually (eventually_gt_atTop 0),
    hT.eventually (eventually_gt_atTop 0)] with n hs ht
  have hp : MeasurePreserving (Prod.map (standardized (S n)) (standardized (T n)))
      pairLaw (normal3.prod normal3) :=
    ((eval_law hs).prod ((eval_law hs).prod (eval_law hs))).prod
      ((eval_law ht).prod ((eval_law ht).prod (eval_law ht)))
  have hm : MeasurableSet {z : Ends | ε ≤ dist (F n z) 0} :=
    (isClosed_le continuous_const (by unfold F; fun_prop)).measurableSet
  rw [← hp.measure_preimage hm.nullMeasurableSet]
  congr 1
  ext X
  simp only [mem_preimage,mem_ofPred_eq,F,Prod.map,slopes,reduction hs,reduction ht]


theorem uniform_limit {H c : ℝ} (X : Pair) {C : ℕ → ℝ} (hc : Tendsto C atTop (𝓝 c))
    {u : ℕ → Ends} (hu : Tendsto u atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n => ⇑(offset H (X,C n,u n))) (joined H c X)
      atTop (Icc 0 (2*H)) := by
  have h := (offset H).continuous.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := X)).prodMk_nhds (hc.prodMk_nhds hu))
  rw [base] at h
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h _ isCompact_Icc

def probability (L x z H c S T : ℝ) (v : Ends) :=
  (pairLaw.prod wiener).real (joint L x z (2*H) (bridges H c S T v))

/-- The centre is z + H/L. The start interval extends H/L on each side.
The two bridges have scaled durations S,T and terminal vectors v. -/
theorem compact_bridge {L x z C : ℕ → ℝ} {H c : ℝ}
    (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hz : ∀ᶠ n in atTop, 0 ≤ z n) (hH : 0 < H)
    (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c))
    (hS : Tendsto S atTop atTop) (hT : Tendsto T atTop atTop)
    (hl : Tendsto (fun n => (S n)⁻¹ • (v n).1) atTop (𝓝 0))
    (hr : Tendsto (fun n => (T n)⁻¹ • (v n).2) atTop (𝓝 0)) :
    Tendsto (fun n => probability (L n) (x n) (z n) H (C n) (S n) (T n) (v n) /
      rare (x n)) atTop (𝓝 (coefficient H c)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms,hms,hms'⟩ := (slopes_limit (v := v ∘ ns) (hS.comp hns) (hT.comp hns)
    (hl.comp hns) (hr.comp hns)).exists_seq_tendsto_ae
  let k := ns ∘ ms
  have hk : Tendsto k atTop atTop := hns.comp hms.tendsto_atTop
  refine ⟨ms,random_limit (μ := pairLaw) (G := fun n =>
      bridges H (C (k n)) (S (k n)) (T (k n)) (v (k n))) (g := joined H c) (b := 0)
      (hL.comp hk) (hx.comp hk) (hs.comp hk) (hk.eventually hz) (by positivity)
      (fun _ => meas ..) ?_ ?_⟩
  · filter_upwards [(hC.comp hk).eventually (lt_mem_nhds hc)] with n hn
    exact Eventually.of_forall fun X t _ => nonneg H hn.le _ X t
  filter_upwards [hms'] with X hX
  exact uniform_limit X (hC.comp hk) hX

theorem intensity {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (h : a^2*r^3 = 6) :
    Tendsto (fun H => coefficient H (2*a*r)) atTop (𝓝 (r/(3*√(2*π)))) := by
  rw [← mark_coefficient ha hr h,both_sides (by positivity)]
  exact coefficient_limit (by positivity)


/-- x = 2 log L + s puts the scan at the proposed price. -/
theorem at_price (L s y : ℝ) :
    threshold L (2*log L+s) y = L + 11/3 * log L + s + y := by
  unfold threshold
  ring

theorem price_shift {L p : ℕ → ℝ} {s : ℝ}
    (hL : Tendsto L atTop atTop) (hp : Tendsto p atTop (𝓝 s)) :
    Tendsto (fun n => 2*log (L n)+p n) atTop atTop ∧
      Tendsto (fun n => (2*log (L n)+p n) / L n) atTop (𝓝 0) := by
  let x := fun n => 2*log (L n)+p n
  have hx : Tendsto x atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_log_atTop.comp hL)
    filter_upwards [hp.eventually (lt_mem_nhds (sub_one_lt s)),
      (tendsto_log_atTop.comp hL).eventually (eventually_gt_atTop (1-s))] with n hn hl'
    change 1-s < log (L n) at hl'
    change log (L n) ≤ 2*log (L n)+p n
    linarith
  have hs : Tendsto (fun n => x n / L n) atTop (𝓝 0) := by
    have h : Tendsto (fun n => log (L n)/L n) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
    simpa [x,add_div,mul_div_assoc] using (h.const_mul 2).add (hp.div_atTop hL)
  exact ⟨hx,hs⟩

theorem price_scale {L p P : ℕ → ℝ} {s b : ℝ}
    (hL : Tendsto L atTop atTop) (hp : Tendsto p atTop (𝓝 s))
    (h : Tendsto (fun n => P n / rare (2*log (L n)+p n)) atTop (𝓝 b)) :
    Tendsto (fun n => L n*P n) atTop (𝓝 (rare s*b)) := by
  let x := fun n => 2*log (L n)+p n
  have hm : Tendsto (fun n => rare (p n)) atTop (𝓝 (rare s)) :=
    continuous_exp.continuousAt.tendsto.comp (hp.neg.div_const _)
  refine (hm.mul h).congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  have he : rare (x n) = (L n)⁻¹ * rare (p n) := by
    unfold rare x
    rw [show -(2*log (L n)+p n)/2 = -log (L n)+ -p n/2 by ring,
      exp_add,exp_neg,exp_log hn]
  rw [he]
  have hr' : 0 < rare (p n) := exp_pos _
  field_simp

theorem price_limit {L z C p : ℕ → ℝ} {H c s : ℝ}
    (hL : Tendsto L atTop atTop) (hp : Tendsto p atTop (𝓝 s))
    (hz : Tendsto (fun n => L n*z n) atTop atTop) (hH : 0 < H)
    (hc : 0 < c) (hC : Tendsto C atTop (𝓝 c))
    (hS : Tendsto S atTop atTop) (hT : Tendsto T atTop atTop)
    (hl : Tendsto (fun n => (S n)⁻¹ • (v n).1) atTop (𝓝 0))
    (hr : Tendsto (fun n => (T n)⁻¹ • (v n).2) atTop (𝓝 0)) :
    Tendsto (fun n => L n * probability (L n) (2*log (L n)+p n)
      (z n-H/L n) H (C n) (S n) (T n) (v n)) atTop (𝓝 (rare s * coefficient H c)) := by
  obtain ⟨hx,hs⟩ := price_shift hL hp
  have hz' : ∀ᶠ n in atTop, 0 ≤ z n - H/L n := by
    filter_upwards [hL.eventually (eventually_gt_atTop 0),
      hz.eventually (eventually_ge_atTop H)] with n hn hn'
    exact sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by rwa [mul_comm]))
  exact price_scale hL hp (compact_bridge hL hx hs hz' hH hc hC hS hT hl hr)

/-- Central candidate mark on the 11/3 price scale. The starts run
from z-H/L to z+H/L. The compact radius is sent to infinity last. -/
theorem central_mark {L z C p : ℕ → ℝ} {a r s : ℝ}
    (hL : Tendsto L atTop atTop) (hp : Tendsto p atTop (𝓝 s))
    (hz : Tendsto (fun n => L n*z n) atTop atTop)
    (ha : 0 < a) (hr : 0 < r) (h : a^2*r^3 = 6)
    (hC : Tendsto C atTop (𝓝 (2*a*r)))
    (hS : Tendsto S atTop atTop) (hT : Tendsto T atTop atTop)
    (hl : Tendsto (fun n => (S n)⁻¹ • (v n).1) atTop (𝓝 0))
    (hR : Tendsto (fun n => (T n)⁻¹ • (v n).2) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H in atTop, ∀ᶠ n in atTop,
      |L n * probability (L n) (2*log (L n)+p n) (z n-H/L n) H
        (C n) (S n) (T n) (v n) - rare s * (r/(3*√(2*π)))| < ε := by
  intro ε hε
  have ht := (intensity ha hr h).const_mul (rare s)
  filter_upwards [eventually_gt_atTop 0, Metric.tendsto_nhds.mp ht _ (half_pos hε)]
    with H hH hH'
  have hn := price_limit hL hp hz hH (by positivity) hC hS hT hl hR
  filter_upwards [Metric.tendsto_nhds.mp hn _ (half_pos hε)] with n hn'
  rw [← Real.dist_eq]
  exact (dist_triangle _ (rare s * coefficient H (2*a*r)) _).trans_lt
    ((add_lt_add hn' hH').trans_eq (add_halves ε))

end OracleCount.Penalised.Extreme.Fast.ScanPin
