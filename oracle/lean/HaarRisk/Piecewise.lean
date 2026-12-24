module
public import HaarRisk.BoundaryCost
public import HaarRisk.ProfileL1
public import HaarRisk.LayoutError
public import HaarRisk.LocalProfile
import Mathlib.Tactic

/-! Piecewise homogeneous signals and clocks. The slope is a and the clock
rate is b/m. On regular pieces, the phase and weight are explicit. On each
axis the leading term is zero. No local convergence hypothesis is needed. -/

open MeasureTheory Filter Set Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} {ν : Measure Γ} {S : Finset ℝ}
    {X : ℝ → ℝ → Ω → ℝ} {f g P : ℝ → ℝ} {e : ℝ × ℝ}
    {F : SplitField ν S} {R A : ℝ → ℝ → ℝ} {B : Finset ℝ} {K η : ℝ}

theorem piece_scale {a b : ℝ} (ha : a ≠ 0) (hb : 0 < b) :
    (|a| * b)^(2/3:ℝ) = b * exp (log (a^2/b)/3) := by
  have hp := abs_pos.mpr ha
  rw [Real.rpow_def_of_pos (by positivity),log_mul hp.ne' hb.ne',
    log_div (by positivity) hb.ne',← sq_abs a,log_pow,Nat.cast_ofNat,
    ← exp_log hb, log_exp,← exp_add]
  congr 1
  ring

theorem piece_bias {a b w m : ℝ} (ha : a ≠ 0) (hb : 0 < b) (hw : 0 < w) (hm : 0 < m) :
    m^2*a^2*w^3 = w*(|a| * b)^(2/3:ℝ)*exp (2*(log m+log w+log (a^2/b)/3)) := by
  rw [piece_scale ha hb, mul_assoc w _ (exp _), mul_assoc b, ← exp_add,
    show log (a^2/b)/3 + 2*(log m+log w+log (a^2/b)/3) =
      log (a^2/b) + (log m + log m) + (log w + log w) by ring,
    exp_add,exp_add,exp_add,exp_add,exp_log hm,exp_log hw,exp_log (by positivity)]
  field_simp

theorem piece_noise {a b w m : ℝ} (ha : a ≠ 0) (hb : 0 < b) (hw : 0 < w) (hm : 0 < m) :
    w*(|a| * b)^(2/3:ℝ)*exp (-(log m+log w+log (a^2/b)/3)) = b/m := by
  rw [piece_scale ha hb, exp_neg,exp_add,exp_add,exp_log hm,exp_log hw]
  field_simp

/-- The raw field match uses only the local clock rate b/m. -/
def Piece (μ : Measure Ω) (F : SplitField ν S) (P f : ℝ → ℝ) (X : ℝ → ℝ → Ω → ℝ)
    (A R : ℝ → ℝ → ℝ) (e : ℝ × ℝ) : Prop :=
  (∃ c a b : ℝ, a ≠ 0 ∧ 0 < b ∧ (∀ u ∈ Icc e.1 e.2, f u = c+a*u) ∧
    (∀ᶠ m in atTop, R m e.2-R m e.1 =
      (e.2-e.1)*(|a| * b)^(2/3:ℝ)*P (log m+log (a^2/b)/3)) ∧
    ∀ᶠ m in atTop, BlockMatch μ F (X m) e (b/m) 0) ∨
  (∃ c : ℝ, (∀ u ∈ Icc e.1 e.2, f u = c) ∧ (∀ᶠ m in atTop, R m e.2-R m e.1 = 0)) ∨
  (∃ c a : ℝ, (∀ u ∈ Icc e.1 e.2, f u = c+a*u) ∧ (∀ᶠ m in atTop, R m e.2-R m e.1 = 0) ∧
    ∀ᶠ m in atTop, ∀ u ∈ Icc e.1 e.2, A m u = A m e.1)

structure Piecewise (μ : Measure Ω) (F : SplitField ν S) (P f g : ℝ → ℝ)
    (X : ℝ → ℝ → Ω → ℝ) (A R : ℝ → ℝ → ℝ) (B : Finset ℝ) (K : ℝ) : Prop where
  signal : SobolevSignal f g
  clock : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m)
  pos : 0 ≤ K
  energy : ∀ e, reachable (fractionCuts S) e → (∫ x in e.1..e.2, g x ^ 2) ≤ K*(e.2-e.1)
  increments : ∀ m, 1 ≤ m → ∀ e, reachable (fractionCuts S) e →
    A m e.2-A m e.1 ≤ K*(e.2-e.1)/m
  target : ∀ m, 1 ≤ m → ∀ e, reachable (fractionCuts S) e →
    |R m e.2-R m e.1| ≤ K*(e.2-e.1)
  pieces : ∀ e, reachable (fractionCuts S) e → (¬ ∃ x ∈ B, e.1 < x ∧ x < e.2) →
    Piece μ F P f X A R e

theorem Piecewise.blockLimit [IsProbabilityMeasure ν] (h : Piecewise μ F P f g X A R B K)
    (p : S) (h4 : Integrable (fun ω => F.Z ω ^ 4) ν)
    (hc : ∀ x, (∫ ω, F.best (x+log p.val) (F.left p ω) *
      F.best (x+log (1-p.val)) (F.right p ω) ∂ν) =
        F.risk (x+log p.val) * F.risk (x+log (1-p.val)))
    (hperiod : ∀ s ∈ AddSubgroup.closure (logSteps S), ∀ x, P (x+s) = P x)
    (ht : Tendsto (fun x => F.risk x-P x) atTop (𝓝 0))
    (hη : 0 < η) (hl : η ≤ p.val) (hr : η ≤ 1-p.val) :
    BlockLimit μ (fractionCuts S) f X R B (K+K/η) := by
  have proper {e} (he : reachable (fractionCuts S) e) : 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1 := by
    obtain ⟨_,hv,_,hm⟩ := he
    exact hv.bins_free.proper _ hm
  have hk := div_nonneg h.pos hη.le
  refine ⟨add_nonneg h.pos hk,fun m hm e he => (h.target m hm e he).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk)
      (sub_nonneg.mpr (proper he).2.1.le)),?_,?_⟩
  · intro e he hgood
    have hw := sub_pos.mpr (proper he).2.1
    rcases h.pieces e he hgood with ⟨c,a,b,ha,hb,hf,hR,hM⟩ | ⟨c,hf,hR⟩ | ⟨c,a,hf,hR,hA⟩
    · refine local_profile F hperiod (F.profile_l1_of_limit p h4 hc ht) he h.signal.cont hf
        (w := (|a| * b)^(2/3:ℝ)) (d := log (a^2/b)/3) (by positivity) hR ?_ ?_
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with m hm
        exact piece_bias ha hb hw hm
      · filter_upwards [eventually_gt_atTop (0:ℝ),hM] with m hm hm'
        simpa only [BlockMatch,piece_noise ha hb hw hm,neg_zero,exp_zero,mul_one] using hm'
    · refine local_constant he h.signal.cont hf hR h.clock ?_
      refine squeeze_zero' (g := fun m => K*(e.2-e.1)/m) ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id)
      · filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm
        rw [← (h.clock m hm).second (proper he).2.1.le]
        exact integral_nonneg fun _ => sq_nonneg _
      · filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm
        exact h.increments m hm e he
    · exact local_silent ⟨p.val,p.property,F.interior p⟩ he h.signal.cont hf hR h.clock hA
  · intro e he _
    obtain ⟨hx,hxy,hy⟩ := proper he
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (η/(e.2-e.1))] with m hm hm'
    have hm0 := zero_lt_one.trans_le hm
    refine boundary_cost h.signal (h.clock m hm) hη hm0 ?_ hx hxy hy
      ((div_le_iff₀ hm0).mpr (by rw [mul_comm]; exact (div_le_iff₀ (sub_pos.mpr hxy)).mp hm'))
      (h.energy e he) (h.increments m hm e he)
    intro x y _ hxy _
    have hw := sub_pos.mpr hxy
    refine ⟨x+p.val*(y-x),Finset.mem_image_of_mem _ p.property,?_,?_,?_,?_⟩
    all_goals linarith [mul_pos hη hw,mul_le_mul_of_nonneg_right hl hw.le,
      mul_le_mul_of_nonneg_right hr hw.le]

end OracleCount.HaarRisk
