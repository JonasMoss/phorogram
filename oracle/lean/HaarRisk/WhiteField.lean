module
public import HaarRisk.WhiteZoom
public import HaarRisk.GaussianKernel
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

def unitKernel (s t : ℝ) := whiteEnd (min s t)

theorem unitKernel_psd (J : Finset ℝ) :
    (Matrix.of fun s t : J => unitKernel s.val t.val).PosSemidef := by
  let v : ℝ → ℝ := fun _ => 1
  have hk (s t : ℝ) : unitKernel s t = whiteKernel (whiteCut v s) (whiteCut v t) := by
    rw [whiteKernel_self intervalIntegrable_const intervalIntegrable_const]
    simp [unitKernel]
  simp_rw [hk]
  exact Matrix.posSemidef_gram ℝ (fun i : J => whiteCut v i.val)

def pathLaw := gaussianLaw unitKernel

instance pathLaw_prob : IsProbabilityMeasure pathLaw := gaussianLaw_prob unitKernel_psd

theorem path_clock : GaussianClock pathLaw (fun t (w : ℝ → ℝ) => w t) whiteEnd :=
  ⟨gaussianLaw_gaussian unitKernel_psd,measurable_pi_apply,
    gaussianLaw_centered unitKernel_psd,gaussianLaw_cov unitKernel_psd⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Finset ℝ} {X : ℝ → Ω → ℝ} {A : ℝ → ℝ} {l r q : ℝ}

theorem zoom_law (hx : GaussianClock μ X A) (hq : 0 < q) (hlr : l < r)
    (hlin : ∀ u v, l ≤ u → u ≤ v → v ≤ r → A v - A u = q*(v-u)) :
    MeasurePreserving (fun ω => zoom q l r (fun t => X t ω)) μ pathLaw := by
  have h := zoom_clock hx hq hlr hlin
  exact ⟨Measurable.of_eval h.measurable,
    gaussianLaw_unique unitKernel_psd h.gaussian h.measurable h.centered h.cov⟩

theorem path_zoom (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    MeasurePreserving (zoom 1 l r) pathLaw pathLaw := by
  refine zoom_law path_clock one_pos hlr ?_
  intro u v hu huv hv
  rw [whiteEnd_eq (show v ∈ Icc (0:ℝ) 1 from ⟨hl.trans (hu.trans huv),hv.trans hr⟩),
    whiteEnd_eq (show u ∈ Icc (0:ℝ) 1 from ⟨hl.trans hu,huv.trans (hv.trans hr)⟩),one_mul]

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
