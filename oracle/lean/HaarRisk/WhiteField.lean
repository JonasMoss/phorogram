module
public import HaarRisk.PathLaw
public import HaarRisk.WhiteKernel
public import HaarRisk.PiecewiseLimit
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! Canonical Brownian split field on the product sigma algebra. All child
maps are defined pathwise. No path continuity is required for the oracle. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Finset ℝ} {X : ℝ → Ω → ℝ} {A : ℝ → ℝ} {l r q : ℝ}

def whiteField (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) : SplitField pathLaw S where
  interior p := hs p p.property
  Z w := w 1
  measurable := measurable_pi_apply _
  square := (path_clock.gaussian.hasGaussianLaw_eval 1).memLp_two.integrable_sq
  left p := zoom 1 0 p.val
  right p := zoom 1 p.val 1
  leftLaw p := path_zoom le_rfl (hs _ p.property).1 (hs _ p.property).2.le
  rightLaw p := path_zoom (hs _ p.property).1.le (hs _ p.property).2 le_rfl

theorem white_profile (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) (hne : S.Nonempty) :
    ∃ P, Continuous P ∧ FieldProfile (whiteField hs) P := by
  obtain ⟨p,hp⟩ := hne
  let F := whiteField hs
  refine F.has_profile ⟨p,hp⟩ ?_ ?_
  · have hi := ((path_clock.gaussian.hasGaussianLaw_eval 1).memLp
      (ENNReal.natCast_ne_top 4)).integrable_norm_pow (by norm_num)
    exact hi.congr (ae_of_all _ fun w => Even.pow_abs (by decide) (w 1))
  intro x
  let a := x+Real.log p
  let b := x+Real.log (1-p)
  have h := (zoom_independent path_clock (hs p hp)).comp (F.best_meas a) (F.best_meas b)
  have aux (y : ℝ) (φ : (ℝ → ℝ) → (ℝ → ℝ)) (hφ : MeasurePreserving φ pathLaw pathLaw) :
      (∫ w, (F.best y ∘ φ) w ∂pathLaw) = F.risk y := by
    have hm : AEStronglyMeasurable (F.best y) (pathLaw.map φ) :=
      hφ.map_eq.symm ▸ (F.best_int y).aestronglyMeasurable
    exact (integral_map hφ.measurable.aemeasurable hm).symm.trans (by rw [hφ.map_eq]; rfl)
  have hl := F.leftLaw ⟨p,hp⟩
  have hr := F.rightLaw ⟨p,hp⟩
  exact (h.integral_mul_eq_mul_integral
    ((F.best_meas a).comp hl.measurable).aestronglyMeasurable
    ((F.best_meas b).comp hr.measurable).aestronglyMeasurable).trans
    (congrArg₂ (· * ·) (aux a _ hl) (aux b _ hr))

theorem white_match (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) (hx : GaussianClock μ X A)
    {e : ℝ × ℝ} (he : 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1) (hq : 0 < q)
    (hlin : ∀ u v, e.1 ≤ u → u ≤ v → v ≤ e.2 → A v-A u = q*(v-u)) :
    BlockMatch μ (whiteField hs) X e q 0 := by
  refine ⟨fun ω u v => zoom q u v (fun t => X t ω),zoom_law hx hq he.2.1 hlin,?_⟩
  refine ae_of_all _ fun ω => ⟨?_,?_⟩
  · intro u v _ hu _
    rw [neg_zero,Real.exp_zero,mul_one]
    exact zoom_value (fun t => X t ω) hq hu
  intro u v _ huv _ p
  obtain ⟨hp,hr⟩ := hs p p.property
  constructor
  · simpa only [whiteField,mul_zero,add_zero,mul_comm (v-u) p.val] using
      (zoom_nested (q := q) (l := u) (r := v) (fun t => X t ω) le_rfl hp hr.le)
  · simpa only [whiteField,mul_one,add_sub_cancel,mul_comm (v-u) p.val] using
      (zoom_nested (q := q) (l := u) (r := v) (fun t => X t ω) hp.le hr le_rfl)

end OracleCount.HaarRisk
