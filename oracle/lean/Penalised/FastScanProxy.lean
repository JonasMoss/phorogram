module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The empty-cut proxy for two fixed anchors. The affine terms,
the exterior optimum and the common price are constant in the cut.
Here g is the quadratic trend coefficient a√L, u and w are the
anchor errors, and e is the error at the cut. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanProxy
open Real Set

def score (A B g u w t e : ℝ) :=
  (g*(t^2-A^2)/2 + e-u)^2/(t-A) + (g*(B^2-t^2)/2 + w-e)^2/(B-t)

def noise (A B u w t e : ℝ) := (e-u)^2/(t-A) + (w-e)^2/(B-t)

variable {A B t v g u w e f r H d δ : ℝ}

theorem expand (ht : t ∈ Ioo A B) (g u w e : ℝ) :
    score A B g u w t e =
      g^2/4*((t-A)*(t+A)^2+(B-t)*(B+t)^2) +
      g*((t+A)*(e-u)+(B+t)*(w-e)) + noise A B u w t e := by
  have ha := sub_pos.mpr ht.1
  have hb := sub_pos.mpr ht.2
  unfold score noise
  field_simp
  ring

theorem variation (ht : t ∈ Ioo A B) (hv : v ∈ Ioo A B) (g u w e f : ℝ) :
    score A B g u w v f - score A B g u w t e =
      -(g^2/4)*(B-A)*(v-t)*(v+t-A-B) +
      g*((v-t)*(w-u)-(B-A)*(f-e)) + (noise A B u w v f - noise A B u w t e) := by
  rw [expand ht,expand hv]
  ring

theorem gain (ht : t ∈ Ioo A B) (g u w e δ : ℝ) :
    score A B g u w t (e-δ) - score A B g u w t e =
      δ*(g*(B-A) + 2*((w-e)/(B-t) - (e-u)/(t-A))) +
      δ^2*(1/(t-A)+1/(B-t)) := by
  rw [expand ht,expand ht]
  unfold noise
  have ha := sub_pos.mpr ht.1
  have hb := sub_pos.mpr ht.2
  field_simp
  ring


theorem gain_bound (hr : 0 < r) (ha : r ≤ t-A) (hb : r ≤ B-t) (hδ : 0 ≤ δ)
    (hu : |e-u| ≤ H) (hw : |w-e| ≤ H) (g : ℝ) :
    δ*(g*(B-A)-4*H/r) ≤ score A B g u w t (e-δ) - score A B g u w t e := by
  have ha' := hr.trans_le ha
  have hb' := hr.trans_le hb
  rw [gain ⟨sub_pos.mp ha',sub_pos.mp hb'⟩]
  have h₁ : |(w-e)/(B-t)| ≤ H/r := by
    rw [abs_div,abs_of_pos hb']
    exact div_le_div₀ ((abs_nonneg _).trans hw) hw hr hb
  have h₂ : |(e-u)/(t-A)| ≤ H/r := by
    rw [abs_div,abs_of_pos ha']
    exact div_le_div₀ ((abs_nonneg _).trans hu) hu hr ha
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ hδ) (by positivity)
  rw [mul_div_assoc]
  linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]

theorem square_diff {x y a b : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b)
    (hx : |x| ≤ H) (hy : |y| ≤ H) :
    |x^2/a-y^2/b| ≤ 2*H*|x-y|/r + H^2*|a-b|/r^2 := by
  have ha' := hr.trans_le ha
  have hb' := hr.trans_le hb
  have he : x^2/a-y^2/b = (x+y)*(x-y)/a + y^2*(b-a)/(a*b) := by
    field_simp
    ring
  rw [he]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_mul,abs_of_pos ha']
    have hn := (abs_nonneg _).trans hx
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hr ha
    linarith [abs_add_le x y]
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_sub_comm b a,abs_of_pos (mul_pos ha' hb')]
  refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    (sq_pos_of_pos hr) ?_
  · simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq]
  exact mul_le_mul ha hb hr.le ha'.le


theorem noise_diff (hr : 0 < r) (ha : r ≤ t-A) (hb : r ≤ B-t)
    (hc : r ≤ v-A) (hd : r ≤ B-v)
    (hu : |e-u| ≤ H) (hw : |w-e| ≤ H) (hu' : |f-u| ≤ H) (hw' : |w-f| ≤ H) :
    |noise A B u w v f - noise A B u w t e| ≤
      4*H*|f-e|/r + 2*H^2*|v-t|/r^2 := by
  have h₁ := square_diff hr hc ha hu' hu
  have h₂ := square_diff hr hd hb hw' hw
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h₁
  rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,abs_sub_comm e f,abs_sub_comm t v] at h₂
  unfold noise
  rw [add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring


/-- Finite error bound in the local comparison. The linear correction
of slope s includes the trend imposed by the terminal count. -/
theorem comparison (hr : 0 < r) (ha : r ≤ t-A) (hb : r ≤ B-t)
    (hc : r ≤ v-A) (hd : r ≤ B-v)
    (hu : |e-u| ≤ H) (hw : |w-e| ≤ H) (hu' : |f-u| ≤ H) (hw' : |w-f| ≤ H)
    (g s : ℝ) :
    |score A B g u w v f - score A B g u w t e +
      g*(B-A)*(f-e-s*(v-t))| ≤
    |g^2/4*(B-A)*(v-t)*(v+t-A-B)| +
      |g*(v-t)*(w-u-(B-A)*s)| + (4*H*|f-e|/r + 2*H^2*|v-t|/r^2) := by
  rw [variation ⟨sub_pos.mp (hr.trans_le ha),sub_pos.mp (hr.trans_le hb)⟩
    ⟨sub_pos.mp (hr.trans_le hc),sub_pos.mp (hr.trans_le hd)⟩]
  rw [show -(g^2/4)*(B-A)*(v-t)*(v+t-A-B) +
        g*((v-t)*(w-u)-(B-A)*(f-e)) + (noise A B u w v f - noise A B u w t e) +
        g*(B-A)*(f-e-s*(v-t)) =
      (-(g^2/4*(B-A)*(v-t)*(v+t-A-B))+g*(v-t)*(w-u-(B-A)*s)) +
        (noise A B u w v f - noise A B u w t e) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ (noise_diff hr ha hb hc hd hu hw hu' hw'))
  exact (abs_add_le ..).trans_eq (by rw [abs_neg])

end OracleCount.Penalised.Extreme.Fast.ScanProxy
