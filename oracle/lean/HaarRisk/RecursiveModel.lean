module
public import HaarRisk.Phase
public import HaarRisk.Tree
import Mathlib.Tactic

/-! Recursive optimization on a common random field. In the white-noise
model Z is the standardized increment on the unit interval, and the two
maps restrict and normalize the noise on the children of a split.
Only invariance of the two marginal laws is used. -/
open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

inductive Shape (S : Finset ℝ) where
  | leaf
  | fork (p : S) (left right : Shape S)
deriving Countable

structure SplitField {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Finset ℝ) where
  interior : ∀ p : S, p.val ∈ Ioo (0:ℝ) 1
  Z : Ω → ℝ
  measurable : Measurable Z
  square : Integrable (fun ω => Z ω ^ 2) μ
  left : S → Ω → Ω
  right : S → Ω → Ω
  leftLaw : ∀ p, MeasurePreserving (left p) μ μ
  rightLaw : ∀ p, MeasurePreserving (right p) μ μ

def logSteps (S : Finset ℝ) : Set ℝ :=
  {a | ∃ p ∈ S, a = -log p ∨ a = -log (1-p)}

namespace SplitField
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S : Finset ℝ} (F : SplitField μ S)

/-- Total cost divided by root length, with x the log length. -/
def cost (x : ℝ) (ω : Ω) : Shape S → ℝ
  | .leaf => exp (2*x)/12 + exp (-x) * F.Z ω ^ 2
  | .fork p L R => p.val * cost (x+log p.val) (F.left p ω) L +
      (1-p.val) * cost (x+log (1-p.val)) (F.right p ω) R

def best (x : ℝ) (ω : Ω) := ⨅ T, F.cost x ω T
def risk (x : ℝ) := ∫ ω, F.best x ω ∂μ

instance : Nonempty (Shape S) := ⟨.leaf⟩

private theorem cost_nonneg (x : ℝ) (ω : Ω) (T : Shape S) : 0 ≤ F.cost x ω T := by
  induction T generalizing x ω with
  | leaf => rw [cost]; positivity
  | fork p L R ih jh =>
    rw [cost]
    exact add_nonneg (mul_nonneg (F.interior p).1.le (ih _ _))
      (mul_nonneg (sub_nonneg.mpr (F.interior p).2.le) (jh _ _))

theorem best_le (x : ℝ) (ω : Ω) (T : Shape S) : F.best x ω ≤ F.cost x ω T :=
  ciInf_le ⟨0,forall_mem_range.mpr (F.cost_nonneg x ω)⟩ T

theorem best_nonneg (x : ℝ) (ω : Ω) : 0 ≤ F.best x ω :=
  le_ciInf (F.cost_nonneg x ω)

private theorem cost_meas (x : ℝ) (T : Shape S) : Measurable (fun ω => F.cost x ω T) := by
  induction T generalizing x with
  | leaf =>
    simp only [cost]
    exact measurable_const.add (measurable_const.mul (F.measurable.pow_const 2))
  | fork p L R ih jh =>
    simp only [cost]
    exact (measurable_const.mul ((ih _).comp (F.leftLaw p).measurable)).add
      (measurable_const.mul ((jh _).comp (F.rightLaw p).measurable))

theorem best_meas (x : ℝ) : Measurable (F.best x) := Measurable.iInf (F.cost_meas x)

theorem best_split (x : ℝ) (p : S) (ω : Ω) :
    F.best x ω ≤ p.val * F.best (x+log p.val) (F.left p ω) +
      (1-p.val) * F.best (x+log (1-p.val)) (F.right p ω) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨L,hl⟩ := exists_lt_of_ciInf_lt
    (show F.best (x+log p.val) (F.left p ω) < _ from lt_add_of_pos_right _ hε)
  obtain ⟨R,hr⟩ := exists_lt_of_ciInf_lt
    (show F.best (x+log (1-p.val)) (F.right p ω) < _ from lt_add_of_pos_right _ hε)
  refine (F.best_le x ω (.fork p L R)).trans_lt ?_
  rw [cost]
  linarith only [mul_lt_mul_of_pos_left hl (F.interior p).1,
    mul_lt_mul_of_pos_left hr (sub_pos.mpr (F.interior p).2)]

variable [IsProbabilityMeasure μ]

theorem best_int (x : ℝ) : Integrable (F.best x) μ := by
  have hm : Measurable (F.best x) := Measurable.iInf (F.cost_meas x)
  refine ((integrable_const (exp (2*x)/12)).add (F.square.const_mul (exp (-x)))).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (F.best_nonneg x ω)]
  exact F.best_le x ω .leaf

private theorem scale (x y : ℝ) : F.risk y ≤ exp (2*|y-x|)*F.risk x := by
  have aux (ω : Ω) (T : Shape S) : F.cost y ω T ≤ exp (2*|y-x|)*F.cost x ω T := by
    induction T generalizing x y ω with
    | leaf =>
      rw [cost,cost,mul_add,← mul_div_assoc,← mul_assoc,← exp_add,← exp_add]
      have h := le_abs_self (y-x)
      have h' := neg_le_abs (y-x)
      gcongr <;> linarith
    | fork p L R ih jh =>
      rw [cost,cost,mul_add,mul_left_comm _ p.val,mul_left_comm _ (1-p.val)]
      have hi := ih (x+log p.val) (y+log p.val) (F.left p ω)
      have hj := jh (x+log (1-p.val)) (y+log (1-p.val)) (F.right p ω)
      simp only [add_sub_add_right_eq_sub] at hi hj
      exact add_le_add (mul_le_mul_of_nonneg_left hi (F.interior p).1.le)
        (mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr (F.interior p).2.le))
  unfold risk
  rw [← integral_const_mul]
  refine integral_mono (F.best_int _) ((F.best_int _).const_mul _) (fun ω => ?_)
  rw [mul_comm,← div_le_iff₀ (exp_pos _)]
  refine le_ciInf fun T => (div_le_iff₀ (exp_pos _)).mpr ?_
  rw [mul_comm]
  exact (F.best_le _ _ T).trans (aux ω T)

theorem risk_cont : Continuous F.risk := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have H (a : ℝ) : Tendsto (fun y => exp (a*|y-x|)*F.risk x) (𝓝 x) (𝓝 (F.risk x)) := by
    simpa using (show Continuous (fun y => exp (a*|y-x|)*F.risk x) by fun_prop).continuousAt
      (x := x) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (H (-2)) (H 2) ?_ (F.scale x)
  intro y
  have h := F.scale y x
  rw [abs_sub_comm] at h
  simp only [neg_mul,exp_neg,inv_mul_eq_div]
  exact (div_le_iff₀ (exp_pos _)).mpr (by rwa [mul_comm])

private theorem risk_split (x : ℝ) (p : S) :
    F.risk x ≤ p.val * F.risk (x+log p.val) + (1-p.val)*F.risk (x+log (1-p.val)) := by
  have int (u : ℝ) (φ : Ω → Ω) (hp : MeasurePreserving φ μ μ) :
      Integrable (F.best u ∘ φ) μ ∧ (∫ ω, (F.best u ∘ φ) ω ∂μ) = F.risk u := by
    have hi := F.best_int u
    refine ⟨(hp.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
    have m : AEStronglyMeasurable (F.best u) (μ.map φ) := hp.map_eq.symm ▸ hi.aestronglyMeasurable
    exact (integral_map hp.measurable.aemeasurable m).symm.trans (by rw [hp.map_eq]; rfl)
  obtain ⟨il,el⟩ := int (x+log p.val) _ (F.leftLaw p)
  obtain ⟨ir,er⟩ := int (x+log (1-p.val)) _ (F.rightLaw p)
  rw [← el,← er,← integral_const_mul,← integral_const_mul,
    ← integral_add (il.const_mul _) (ir.const_mul _)]
  refine integral_mono (F.best_int x) ((il.const_mul _).add (ir.const_mul _)) (fun ω => ?_)
  simp only [Function.comp_apply]
  exact F.best_split x p ω

omit [IsProbabilityMeasure μ] in
include F in
theorem delay_of_split (hS : S.Nonempty) (g : ℝ → ℝ)
    (hs : ∀ x (p : S), g x ≤ p.val * g (x+log p.val) +
      (1-p.val)*g (x+log (1-p.val))) : DelayLaw (logSteps S) g := by
  obtain ⟨q,hq⟩ := hS
  refine ⟨⟨-log q,q,hq,Or.inl rfl⟩,?_,?_⟩
  · rintro a ⟨p,hp,h|h⟩
    · obtain ⟨h₁,h₂⟩ := F.interior ⟨p,hp⟩
      exact h.symm ▸ neg_pos.mpr (log_neg h₁ h₂)
    · have h' : p ∈ Ioo (0:ℝ) 1 := F.interior ⟨p,hp⟩
      rw [h]
      exact neg_pos.mpr (log_neg (by linarith [h'.2]) (by linarith [h'.1]))
  · rintro a ⟨p,hp,h|h⟩
    · refine ⟨-log (1-p),⟨p,hp,Or.inr rfl⟩,p,F.interior ⟨p,hp⟩,fun x => ?_⟩
      rw [h,sub_neg_eq_add,sub_neg_eq_add]
      exact hs x ⟨p,hp⟩
    · have h' : p ∈ Ioo (0:ℝ) 1 := F.interior ⟨p,hp⟩
      refine ⟨-log p,⟨p,hp,Or.inl rfl⟩,1-p,⟨by linarith [h'.2],by linarith [h'.1]⟩,fun x => ?_⟩
      rw [h,sub_neg_eq_add,sub_neg_eq_add,sub_sub_cancel,add_comm ((1-p)*_)]
      exact hs x ⟨p,hp⟩

theorem delay (hS : S.Nonempty) : DelayLaw (logSteps S) F.risk :=
  F.delay_of_split hS F.risk F.risk_split

theorem dense_limit (hS : S.Nonempty)
    (ha : Dense (AddSubgroup.closure (logSteps S) : Set ℝ)) :
    ∃ L : ℝ, Tendsto F.risk atTop (𝓝 L) := by
  refine (F.delay hS).nonarithmetic (fun x => integral_nonneg (F.best_nonneg x))
    F.risk_cont (fun x y h => ?_) ha
  simpa [abs_of_nonneg (sub_nonneg.mpr h)] using F.scale x y

theorem lattice_limit (hS : S.Nonempty) {s : ℝ} (hs : 0 < s)
    (ha : AddSubgroup.closure (logSteps S) = AddSubgroup.zmultiples s) (r : ℝ) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => F.risk (r+n*s)) atTop (𝓝 L) :=
  (F.delay hS).arithmetic (fun x => integral_nonneg (F.best_nonneg x)) F.risk_cont hs ha r

/-- Uniform control of drifting phases. No assertion that the periodic
function is nonconstant. -/
theorem lattice_profile (hS : S.Nonempty) {s : ℝ} (hs : 0 < s)
    (ha : AddSubgroup.closure (logSteps S) = AddSubgroup.zmultiples s) :
    ∃ P : ℝ → ℝ, Continuous P ∧ Function.Periodic P s ∧
      Tendsto (fun x => F.risk x - P x) atTop (𝓝 0) := by
  choose P hP using F.lattice_limit hS hs ha
  have per : Function.Periodic P s := by
    intro x
    refine tendsto_nhds_unique (hP (x+s)) ?_
    refine ((hP x).comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
    ring_nf
  have step (x y : ℝ) : P y ≤ exp (2*|y-x|)*P x := by
    refine le_of_tendsto_of_tendsto (hP y) ((hP x).const_mul _) (Eventually.of_forall fun n => ?_)
    simpa only [add_sub_add_right_eq_sub] using F.scale (x+n*s) (y+n*s)
  have pc : Continuous P := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have H (a : ℝ) : Tendsto (fun y => exp (a*|y-x|)*P x) (𝓝 x) (𝓝 (P x)) := by
      simpa using (show Continuous (fun y => exp (a*|y-x|)*P x) by fun_prop).continuousAt
        (x := x) |>.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (H (-2)) (H 2) ?_ (step x)
    intro y
    have h := step y x
    rw [abs_sub_comm] at h
    simp only [neg_mul,exp_neg,inv_mul_eq_div]
    exact (div_le_iff₀ (exp_pos _)).mpr (by rwa [mul_comm])
  refine ⟨P,pc,per,?_⟩
  have uniform (U : Set ℝ) (hu : U ∈ 𝓝 (0:ℝ)) :
      ∀ᶠ n : ℕ in atTop, ∀ y ∈ Icc 0 s, F.risk (y+n*s)-P y ∈ U := by
    by_contra hb
    obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hb)
    push Not at hbad
    choose y hy hy' using hbad
    obtain ⟨r,_,ψ,hψ,hr⟩ := isCompact_Icc.tendsto_subseq hy
    let k := φ ∘ ψ
    have hk : Tendsto k atTop atTop := (hφ.comp hψ).tendsto_atTop
    have H (a : ℝ) : Tendsto (fun n => exp (a*|y (ψ n)-r|)*F.risk (r+k n*s))
        atTop (𝓝 (P r)) := by
      simpa [Function.comp_def] using (((hr.sub_const r).abs.const_mul a).rexp.mul ((hP r).comp hk))
    have H' : Tendsto (fun n => F.risk (y (ψ n)+k n*s)) atTop (𝓝 (P r)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (H (-2)) (H 2) ?_ ?_
      · intro n
        have h := F.scale (y (ψ n)+k n*s) (r+k n*s)
        rw [add_sub_add_right_eq_sub,abs_sub_comm] at h
        simp only [neg_mul,exp_neg,inv_mul_eq_div]
        exact (div_le_iff₀ (exp_pos _)).mpr (by rw [mul_comm (F.risk _)]; exact h)
      · intro n
        simpa only [add_sub_add_right_eq_sub] using F.scale (r+k n*s) (y (ψ n)+k n*s)
    have lim := H'.sub (pc.continuousAt.tendsto.comp hr)
    rw [sub_self] at lim
    obtain ⟨n,hn⟩ := (lim.eventually hu).exists
    exact hy' (ψ n) hn
  intro U hu
  have ht : Tendsto (fun x : ℝ => ⌊x/s⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hs)
  change ∀ᶠ x in atTop, F.risk x - P x ∈ U
  filter_upwards [ht.eventually (uniform U hu),eventually_ge_atTop 0] with x hx hx0
  let n := ⌊x/s⌋₊
  have h : x-n*s ∈ Icc 0 s := by
    have hl := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hx0 hs.le))
    have hr := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (x/s))
    unfold n
    constructor <;> linarith
  have he : P (x-n*s) = P x := by simpa using ((per.nat_mul n) (x-n*s)).symm
  change ∀ y ∈ Icc 0 s, F.risk (y+n*s)-P y ∈ U at hx
  simpa only [he,sub_add_cancel] using hx _ h

end SplitField
end OracleCount.HaarRisk
