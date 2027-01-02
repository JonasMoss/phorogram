module
public import Penalised.FastScanSharp
public import Penalised.FastScanPickands
import Mathlib.Tactic

/-! Local one-sided scan on an endpoint square, in independent coordinates. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanSquare
open Real Set Filter Topology MeasureTheory ProbabilityTheory
open OracleCount.Penalised.Local ScanCover ScanRecords

abbrev Sample := (Path × Path) × ℝ
abbrev law : Measure Sample := (wiener.prod wiener).prod (gaussianReal 0 1)

/-- With common core r and endpoint extensions rx/u², ry/u², multiply the
increment and the threshold by u/√r to get this exact event. -/
def curved (T u : ℝ) : Set Sample :=
  {p | ∃ x ∈ Icc (0:ℝ) T, ∃ y ∈ Icc (0:ℝ) T,
    u * √(u^2 + (x+y)) < u*p.2 + p.1.1 x + p.1.2 y}

def gain (T : ℝ) (p : Sample) :=
  peak (-1/2) T p.1.1 + peak (-1/2) T p.1.2

variable {T u : ℝ}

theorem tangent (hu : 0 < u) {z : ℝ} (hz : 0 ≤ z) :
    u^2 + z/2 - z^2/(4*u^2) ≤ u * √(u^2 + z) ∧
    u * √(u^2 + z) ≤ u^2 + z/2 := by
  have hs : 0 ≤ u * √(u^2+z) := by positivity
  have he : (u^2 + z/2 - u * √(u^2 + z)) * (u^2 + z/2 + u * √(u^2 + z)) = z^2/4 := by
    rw [mul_comm, ← sq_sub_sq, mul_pow, sq_sqrt (by positivity)]
    ring
  have hb : u * √(u^2 + z) ≤ u^2 + z/2 := by
    by_contra! h
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr h)
      (by positivity : 0 < u^2+z/2+u*√(u^2+z))).not_ge (he.ge.trans' (by positivity))
  refine ⟨sub_le_comm.mp ?_, hb⟩
  rw [le_div_iff₀ (by positivity : 0 < 4*u^2)]
  nlinarith [mul_le_mul_of_nonneg_left (show u^2 ≤ u^2 + z/2 + u * √(u^2+z) by
    linarith) (sub_nonneg.mpr hb)]

theorem inner (hT : 0 ≤ T) (hu : 0 < u) :
    {p : Sample | u - gain T p / u < p.2} ⊆ curved T u := by
  intro p h
  obtain ⟨x,hx,hx'⟩ := peak_at p.1.1 (-1/2) hT
  obtain ⟨y,hy,hy'⟩ := peak_at p.1.2 (-1/2) hT
  refine ⟨x,hx,y,hy,(tangent hu (add_nonneg hx.1 hy.1)).2.trans_lt ?_⟩
  change u - gain T p / u < p.2 at h
  rw [gain,hx',hy'] at h
  field_simp at h
  linarith

theorem outer (hu : 0 < u) :
    curved T u ⊆ {p : Sample | u - (gain T p + (T/u)^2)/u < p.2} := by
  rintro p ⟨x,hx,y,hy,h⟩
  have hb := (tangent hu (add_nonneg hx.1 hy.1)).1.trans_lt h
  have he : (x+y)^2/(4*u^2) ≤ (T/u)^2 := by
    field_simp
    nlinarith [pow_le_pow_left₀ (add_nonneg hx.1 hy.1)
      (show x+y ≤ 2*T by linarith [hx.2,hy.2]) 2]
  change u - (gain T p + (T/u)^2)/u < p.2
  rw [sub_lt_comm,lt_div_iff₀ hu,gain]
  linarith [le_peak p.1.1 (-1/2) hx.1 hx.2,le_peak p.1.2 (-1/2) hy.1 hy.2]

theorem gain_meas (T : ℝ) : Measurable (gain T) :=
  ((measurable_peak ..).comp measurable_fst.fst).add
    ((measurable_peak ..).comp measurable_fst.snd)

theorem gain_moment (hT : 0 < T) :
    Integrable (fun p => exp (gain T p)) law ∧
    (∫ p, exp (gain T p) ∂law) = (factor T)^2 := by
  have hi : Integrable (fun W => exp (peak (-1/2) T W)) wiener := by
    by_contra h
    have he : factor T = 0 := integral_undef h
    linarith [(factor_bounds hT).1]
  simp only [gain,exp_add]
  refine ⟨(hi.mul_prod hi).comp_fst _,?_⟩
  rw [integral_fun_fst (fun p : Path × Path =>
    exp (peak (-1/2) T p.1)*exp (peak (-1/2) T p.2)), probReal_univ, one_smul,
    integral_prod_mul (fun W => exp (peak (-1/2) T W)) (fun W => exp (peak (-1/2) T W)),sq]
  rfl


private theorem core_law : HasLaw Prod.snd (gaussianReal 0 1) law :=
  ⟨measurable_snd.aemeasurable, by simp [law]⟩

private theorem independent (T : ℝ) : IndepFun (gain T) Prod.snd law :=
  indepFun_prod (X := fun p : Path × Path => peak (-1/2) T p.1 + peak (-1/2) T p.2)
    (Y := id) (((measurable_peak ..).comp measurable_fst).add
      ((measurable_peak ..).comp measurable_snd)) measurable_id

theorem upper (hT : 0 < T) (hu : 0 < u) :
    law.real (curved T u) / prefactor u ≤ (factor T)^2 * exp ((T/u)^2) := by
  let e := (T/u)^2
  have hind : IndepFun (fun p => gain T p + e) Prod.snd law :=
    (independent T).comp (measurable_id.add_const e) measurable_id
  obtain ⟨hi,hf⟩ := gain_moment hT
  have hm : Integrable (fun p => exp (gain T p + e)) law := by
    simp only [exp_add]
    exact hi.mul_const _
  rw [div_le_iff₀ (prefactor_pos hu)]
  refine (measureReal_mono (outer hu)).trans ((random_shift hu
    ((gain_meas T).add_const e) measurable_snd core_law hind hm).trans_eq ?_)
  simp only [exp_add,integral_mul_const,hf]
  rw [mul_comm]

/-- The exact local coefficient, retaining the curvature of the
standardising square root in the scanned event. -/
theorem curved_limit (hT : 0 < T) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun n => law.real (curved T (u n)) / prefactor (u n)) atTop
      (𝓝 ((factor T)^2)) := by
  obtain ⟨hi,hf⟩ := gain_moment hT
  have hl := independent_limit hu (gain_meas T) measurable_snd core_law (independent T) hi
  rw [hf] at hl
  have h := ((tendsto_const_nhds (x := T)).div_atTop hu).pow 2
  have hr : Tendsto (fun n => (factor T)^2 * exp ((T/u n)^2)) atTop
      (𝓝 ((factor T)^2)) := by
    simpa using ((continuous_exp.continuousAt.tendsto.comp h).const_mul ((factor T)^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right (measureReal_mono (inner hT.le hn)) (prefactor_pos hn).le
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
  exact upper hT hn

end OracleCount.Penalised.Extreme.Fast.ScanSquare
