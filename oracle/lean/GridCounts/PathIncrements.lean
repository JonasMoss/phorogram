module
public import GridCounts.PathWindow
import Mathlib.Tactic

/-! # The increment law on the continuous path space

For oracle/notes/ratio-one-general.md, §4. Evaluating a path at any
ordered list of times gives independent increments. A physical cell
of mass p contributes variance T p, in the natural units of §1.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

namespace WindowGaussian

variable {f : ℝ → ℝ} {l r T : ℝ} {G : Measure (WindowPath l r)}
  (h : WindowGaussian f l r T G)

include h

theorem starts_zero (hlr : l ≤ r) :
    ∀ᵐ g ∂G, g ⟨l,left_mem_Icc.mpr hlr⟩ = 0 := by
  let a : Icc l r := ⟨l,left_mem_Icc.mpr hlr⟩
  let F := fun g : WindowPath l r => fun _ : Unit => g a
  have hm : Measurable F := Continuous.measurable (by unfold F; fun_prop)
  have h' := h (fun _ : Unit => a)
  have hg := h'.gaussian.hasGaussianLaw_eval ()
  have he := hg.map_eq_gaussianReal
  rw [h'.centered,← covariance_self hg.aemeasurable,h'.cov,min_self,
    show probClock f a.val = probClock f l from rfl,sub_self,mul_zero,
    Real.toNNReal_zero,gaussianReal_zero_var] at he
  have hd : HasLaw (fun g : WindowPath l r => g a) (Measure.dirac (0:ℝ)) G :=
    ⟨((measurable_pi_apply ()).comp hm).aemeasurable,
      (Measure.map_map (measurable_pi_apply ()) hm).symm.trans he⟩
  exact hd.ae_eq_of_dirac

theorem increment_law (hf : H1Density f) (hl : 0 ≤ l) (hr : r ≤ 1)
    {s t : Icc l r} (hst : s ≤ t) :
    HasLaw (fun g : WindowPath l r => g t - g s)
      (gaussianReal 0 (T * (densLaw f).real (Ico s.val t.val)).toNNReal) G := by
  let u : Bool → Icc l r := fun b => if b then t else s
  have h' := (h u).increment_law (i := false) (j := true) (hf.dens.mono hst)
  have hm : Measurable (fun g : WindowPath l r => fun b => g (u b)) :=
    Continuous.measurable (by fun_prop)
  have hd : Measurable (fun z : Bool → ℝ => z true - z false) := by fun_prop
  rw [path_mass hf (hl.trans s.property.1) hst (t.property.2.trans hr)]
  exact ⟨(hd.comp hm).aemeasurable,(Measure.map_map hd hm).symm.trans h'.map_eq⟩

theorem increments [IsProbabilityMeasure G] (hf : H1Density f) :
    HasIndepIncrements (fun t (g : WindowPath l r) => g t) G := by
  intro n t ht
  let u := fun g : WindowPath l r => fun i => g (t i)
  let D := fun i : Fin n => fun z : Fin (n+1) → ℝ => z i.succ - z i.castSucc
  have hm : Measurable u := Continuous.measurable (by unfold u; fun_prop)
  have hd (i : Fin n) : Measurable (D i) := by unfold D; fun_prop
  have h' : iIndepFun D (G.map u) :=
    (h t).increments (fun _ _ hij => hf.dens.mono (ht hij)) n id monotone_id
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hd i).comp hm).aemeasurable)).mpr ?_
  have hD : Measurable (fun z i => D i z) := measurable_pi_iff.mpr hd
  refine (Measure.map_map hD hm).symm.trans ?_
  rw [h'.map_fun_eq_pi_map (fun i => (hd i).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => Measure.map_map (hd i) hm)

end WindowGaussian
end OracleCount.GridCone
