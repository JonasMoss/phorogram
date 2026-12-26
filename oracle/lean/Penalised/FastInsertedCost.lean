module
public import Penalised.FastInsert
public import Penalised.FastSubcritical
import Mathlib.Tactic

/-! Cost of inserting successful short bins in a matching partition. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set
open scoped Classical

variable {f g x : ℝ → ℝ} {γ M w H R d L q δ B C e m : ℝ}
  {P D : Bins} {K : Finset ℝ} {n : ℕ} {X : Fin n → ℝ}

theorem Model.inserted_cost (h : Model f g γ M) (hw : Bias.Windows P K x w H R)
    (hi : Bias.Inserted P D K x w) (hd : 0 < d) (hL : 0 < L)
    (hq : 1/2 < q) (hq' : q < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hb : 0 ≤ B)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, y ≤ t →
      Bias.residual (Bias.phi γ) (Bias.psi γ) (f t) (f y) ≤ B*(t-y)^2)
    (hs : ∀ t ∈ K, (1-6*δ)*L ≤ score (densLaw f) (Ico (x t) (x t+w)) X ^ 2)
    (hsize : sizeTerm γ f d P ≤ C)
    (he : d^2*(P.card*(H*(B*(R+H)^2))) ≤ e) (hj : 4*h.J/d ≤ e)
    (hm : ((P.filter fun e => e.1 ∉ K).card:ℝ)/d*h.V ≤ m) :
    sizeTerm γ f d D ≤ 2*C+2*e ∧
      proxy γ q f X d L D ≤ Bias.scaledBias f γ d P + (2*q-1)*tally γ f d P +
        3*e + m + 6*δ*C := by
  obtain ⟨_,_,_,geom⟩ := h.geometry
  have hb0 : 0 ≤ Bias.scaledBias f γ d P :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun b hb =>
      nonneg_gap geom h.dens.cont h.power b (hw.base.1.proper _ hb))
  have hb' : Bias.scaledBias f γ d D ≤ Bias.scaledBias f γ d P + e := by
    have hh := mul_le_mul_of_nonneg_left (hw.bias hi h.dens.cont
      ((Bias.phi_cont h.power).comp h.dens.cont) (geom.support h.power) hb hc) (sq_nonneg d)
    rw [mul_add] at hh
    exact hh.trans (add_le_add le_rfl he)
  have hw' : tally γ f d D ≤ 2*tally γ f d P + e := by
    have hh := div_le_div_of_nonneg_right
      (hw.weight hi h.dens.cont h.J_nn h.lip h.regular.pos) hd.le
    rw [add_div,mul_div_assoc] at hh
    exact hh.trans (add_le_add le_rfl hj)
  unfold sizeTerm at hsize ⊢
  constructor
  · linarith only [hsize,hb0,hb',hw']
  have ht : 0 ≤ 1-6*δ := by linarith
  have hn : (1-6*δ)*(tally γ f d P - 2*h.J/d -
      ((P.filter fun e => e.1 ∉ K).card:ℝ)/d*h.V) ≤ fluctuation γ f X d L D := by
    have hh := hw.noise_lower hi h.dens.cont h.J_nn h.lip h.regular.pos h.regular.weight
      (mul_nonneg ht hL.le) hs
    unfold fluctuation tally
    rw [le_div_iff₀ (mul_pos hd hL)]
    refine le_trans (le_of_eq ?_) hh
    field_simp
  have hJ := h.J_nn
  have he' : 0 ≤ e := le_trans (by positivity) hj
  have hm' : 0 ≤ m := le_trans (mul_nonneg (by positivity) h.V_nn) hm
  have hj' : 2*h.J/d ≤ e := (div_le_div_of_nonneg_right (by linarith) hd.le).trans hj
  have hn' : tally γ f d P - e - m - 6*δ*C ≤ fluctuation γ f X d L D := by
    refine le_trans ?_ hn
    have hh := mul_le_mul_of_nonneg_left
      (show tally γ f d P - e - m ≤ tally γ f d P - 2*h.J/d -
        ((P.filter fun e => e.1 ∉ K).card:ℝ)/d*h.V by linarith only [hm,hj']) ht
    have hct : tally γ f d P - e - m ≤ C := by linarith only [hsize,hb0,he',hm']
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hct hδ.le]) hh
  unfold proxy
  linarith only [hb',hn',mul_le_mul_of_nonneg_left hw' (by linarith : 0 ≤ q),
    mul_le_mul_of_nonneg_right hq'.le he']

end OracleCount.Penalised.Extreme.Fast
