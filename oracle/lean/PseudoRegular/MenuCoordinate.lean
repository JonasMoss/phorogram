module

public import PseudoRegular.MenuJoint
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk
local notation "Ω" => ((ℕ → ℝ) × (ℕ → ℝ))
local notation "P" => (gaussLaw.prod gaussLaw)
local notation "γ" => (gaussianReal 0 1)

theorem menu_update_law (k : ℕ) :
    HasLaw (fun z : (ℕ → ℝ) × ℝ => Function.update z.1 k z.2) gaussLaw
      (gaussLaw.prod γ) := by
  let U := fun z : (ℕ → ℝ) × ℝ => Function.update z.1 k z.2
  have hu : Measurable U := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i = k
    · simpa [hi,U] using (measurable_snd : Measurable (Prod.snd : (ℕ → ℝ) × ℝ → ℝ))
    · simp only [U,Function.update_of_ne hi]
      fun_prop
  refine ⟨hu.aemeasurable, ?_⟩
  let F := fun i : ℕ => if i = k then (Prod.snd : ℝ × ℝ → ℝ) else Prod.fst
  have hm (i) : Measurable (F i) := by unfold F; split <;> fun_prop
  have he (i) : ((γ).prod γ).map (F i) = γ := by
    unfold F
    split <;> simp [Measure.map_fst_prod,Measure.map_snd_prod]
  have ha : (P).map (Prod.map id (fun g : ℕ → ℝ => g k)) = gaussLaw.prod γ := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply k),Measure.map_id]
    exact congrArg (gaussLaw.prod ·) (Measure.infinitePi_map_eval (fun _ : ℕ => γ) k)
  have hb : (P).map (fun z i => (z.1 i,z.2 i)) = Measure.infinitePi fun _ : ℕ => (γ).prod γ :=
    Measure.infinitePi_prod_infinitePi (fun _ : ℕ => γ)
  have hc := Measure.infinitePi_map_pi (fun _ : ℕ => (γ).prod γ) hm
  simp_rw [he] at hc
  rw [← hb,Measure.map_map (by fun_prop) (by fun_prop)] at hc
  rw [← ha,Measure.map_map hu (by fun_prop)]
  convert hc using 2
  ext z i
  simp only [Function.comp_apply,U,F,Function.update_apply]
  split <;> simp_all
  rfl

private theorem coordinate_stein (k : ℕ) {f f' : (ℕ → ℝ) → ℝ}
    (hd : ∀ g, HasDerivAt (fun x => f (Function.update g k x)) (f' g) (g k))
    (hf : Integrable f gaussLaw) (hxf : Integrable (fun g => g k * f g) gaussLaw)
    (hf' : Integrable f' gaussLaw) :
    (∫ g, g k * f g ∂gaussLaw) = ∫ g, f' g ∂gaussLaw := by
  have h := menu_update_law k
  rw [← h.integral_comp hxf.aestronglyMeasurable,← h.integral_comp hf'.aestronglyMeasurable,
    integral_prod _ (h.integrable_comp hxf),integral_prod _ (h.integrable_comp hf')]
  refine integral_congr_ae ?_
  filter_upwards [(h.integrable_comp hf).prod_right_ae, (h.integrable_comp hxf).prod_right_ae,
    (h.integrable_comp hf').prod_right_ae] with g hg hgx hg'
  simp only [Function.comp_apply,Function.update_self] at hg hgx hg' ⊢
  refine menu_stein ?_ hg hgx hg'
  intro x
  simpa only [Function.update_self,Function.update_idem] using hd (Function.update g k x)

theorem menu_stein_fst (k : ℕ) {f f' : Ω → ℝ}
    (hd : ∀ ω : Ω, HasDerivAt (fun x => f (Function.update ω.1 k x, ω.2)) (f' ω) (ω.1 k))
    (hf : Integrable f P) (hxf : Integrable (fun ω => ω.1 k * f ω) P)
    (hf' : Integrable f' P) :
    (∫ ω, ω.1 k * f ω ∂P) = ∫ ω, f' ω ∂P := by
  rw [integral_prod_symm _ hxf,integral_prod_symm _ hf']
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_left_ae,hxf.prod_left_ae,hf'.prod_left_ae] with z hz hzx hz'
  exact coordinate_stein k (fun g => hd (g,z)) hz hzx hz'

theorem menu_stein_snd (k : ℕ) {f f' : Ω → ℝ}
    (hd : ∀ ω : Ω, HasDerivAt (fun x => f (ω.1, Function.update ω.2 k x)) (f' ω) (ω.2 k))
    (hf : Integrable f P) (hxf : Integrable (fun ω => ω.2 k * f ω) P)
    (hf' : Integrable f' P) :
    (∫ ω, ω.2 k * f ω ∂P) = ∫ ω, f' ω ∂P := by
  rw [integral_prod _ hxf,integral_prod _ hf']
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae,hxf.prod_right_ae,hf'.prod_right_ae] with z hz hzx hz'
  exact coordinate_stein k (fun g => hd (z,g)) hz hzx hz'

end OracleCount.PseudoRegular
