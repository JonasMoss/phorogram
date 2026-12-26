module
public import Penalised.FastCell
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-! The normalized power generators including twice KL at zero. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.Bias
open Real Set

def phi (a x : ℝ) := if a = 0 then 2*(x*log x)
  else 2*(x^(1+a)-x)/(a*(1+a))

def psi (a x : ℝ) := if a = 0 then 2*(log x+1)
  else 2*((1+a)*x^a-1)/(a*(1+a))

variable {a x c k : ℝ}

theorem phi_cont (ha : 0 ≤ a) : Continuous (phi a) := by
  unfold phi
  by_cases h : a = 0
  · simp only [h, ↓reduceIte]
    exact continuous_const.mul continuous_mul_log
  simp only [h, ↓reduceIte]
  exact (continuous_const.mul ((continuous_rpow_const (by positivity)).sub continuous_id)).div_const _

theorem phi_deriv (hx : 0 < x) (a : ℝ) : HasDerivAt (phi a) (psi a x) x := by
  unfold phi psi
  by_cases h : a = 0
  · simp only [h, ↓reduceIte]
    convert ((hasDerivAt_id' x).mul (hasDerivAt_log hx.ne')).const_mul (2:ℝ) using 1
    field_simp
  simp only [h, ↓reduceIte]
  have hd := hasDerivAt_rpow_const (x := x) (p := 1+a) (.inl hx.ne')
  rw [show 1+a-1 = a by ring] at hd
  exact ((hd.sub (hasDerivAt_id' x)).const_mul (2:ℝ)).div_const _

theorem psi_deriv (ha : 0 ≤ a) (hx : 0 < x) :
    HasDerivAt (psi a) (2*x^(a-1)) x := by
  unfold psi
  by_cases h : a = 0
  · subst a
    simp only [zero_sub,rpow_neg_one]
    exact ((hasDerivAt_log hx.ne').add_const (1:ℝ)).const_mul _
  simp only [h, ↓reduceIte]
  have hd := hasDerivAt_rpow_const (x := x) (p := a) (.inl hx.ne')
  convert ((((hd.const_mul (1+a)).sub_const 1).const_mul (2:ℝ)).div_const (a*(1+a))) using 1
  have : 0 < 1+a := by linarith
  field_simp

private theorem increasing {p q : ℝ → ℝ} {l r : ℝ} (h : l < r)
    (hd : ∀ y ∈ Icc l r, HasDerivAt p (q y) y)
    (hn : ∀ y ∈ Ioo l r, 0 ≤ q y) : p l ≤ p r := by
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope p q h
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => hd y (Ioo_subset_Icc_self hy))
  have := hn z hz
  rw [hz'] at this
  rw [le_div_iff₀ (sub_pos.mpr h), zero_mul] at this
  exact sub_nonneg.mp this

private theorem signed_curvature (ha : 0 ≤ a) (hx : 0 < x) (hc : 0 < c)
    (u : ℝ) (hk : ∀ y ∈ uIcc x c, k ≤ u*y^(a-1)) :
    k*(x-c)^2 ≤ u*residual (phi a) (psi a) x c := by
  let P := fun y => u*residual (phi a) (psi a) y c - k*(y-c)^2
  let Q := fun y => u*(psi a y - psi a c) - 2*k*(y-c)
  have hy (y) (h : y ∈ uIcc x c) : 0 < y := (lt_min hx hc).trans_le h.1
  have hp (y) (h : y ∈ uIcc x c) : HasDerivAt P (Q y) y := by
    have hi := (hasDerivAt_id' y).sub_const c
    convert ((((phi_deriv (hy y h) a).sub_const (phi a c)).sub
      (hi.const_mul (psi a c))).const_mul u).sub ((hi.pow 2).const_mul k) using 1
    · rfl
    simp [Q]; ring
  have hq (y) (h : y ∈ uIcc x c) : HasDerivAt Q (u*(2*y^(a-1))-2*k) y := by
    convert (((psi_deriv ha (hy y h)).sub_const (psi a c)).const_mul u).sub
      (((hasDerivAt_id' y).sub_const c).const_mul (2*k)) using 1; ring
  have mono : MonotoneOn Q (uIcc x c) := by
    intro l hl r hr hlr
    rcases hlr.eq_or_lt with rfl|hlt
    · exact le_rfl
    have sub := Icc_subset_Icc hl.1 hr.2
    exact increasing hlt (fun y h => hq y (sub h)) fun y h => by
      linarith [hk y (sub (Ioo_subset_Icc_self h))]
  have h0 : Q c = 0 := by simp [Q]
  have h : P c ≤ P x := by
    rcases lt_trichotomy c x with h|h|h
    · rw [uIcc_of_ge h.le] at hp mono
      exact increasing h hp fun y h' => h0 ▸ mono (left_mem_Icc.mpr h.le)
        (Ioo_subset_Icc_self h') h'.1.le
    · rw [h]
    rw [uIcc_of_le h.le] at hp mono
    apply neg_le_neg_iff.mp
    apply increasing (p := fun y => -P y) h (fun y hy => (hp y hy).neg)
    intro y hy
    exact neg_nonneg.mpr ((mono (Ioo_subset_Icc_self hy) (right_mem_Icc.mpr h.le) hy.2.le).trans_eq h0)
  simpa [P,residual] using h

theorem curvature (ha : 0 ≤ a) (hx : 0 < x) (hc : 0 < c)
    (hk : ∀ y ∈ uIcc x c, k ≤ y^(a-1)) :
    k*(x-c)^2 ≤ residual (phi a) (psi a) x c := by
  simpa using signed_curvature ha hx hc 1 (k := k) (by simpa using hk)

theorem upper_curvature (ha : 0 ≤ a) (hx : 0 < x) (hc : 0 < c)
    (hk : ∀ y ∈ uIcc x c, y^(a-1) ≤ k) :
    residual (phi a) (psi a) x c ≤ k*(x-c)^2 := by
  simpa using signed_curvature ha hx hc (-1) (k := -k) (by simpa using hk)

end OracleCount.Penalised.Extreme.Fast.Bias
