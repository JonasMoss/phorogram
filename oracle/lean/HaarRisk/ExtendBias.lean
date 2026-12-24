module
public import SharpRisk.Squares
import Mathlib.Tactic

/-! Uniform bias control for enlarging a bin at both ends. On a long bin
we compare each extension with the nearest strip of length 1/m. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk
variable {f g : ℝ → ℝ} {m τ a b l r : ℝ}

theorem extend_bias (hD : Dens f g) (hm : 0 < m) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hal : a ≤ l) (hlr : l < r) (hrb : r ≤ b) (hl : m*(l-a) ≤ τ) (hr : m*(b-r) ≤ τ) :
    m^2 * bias f a b ≤ (1 + 16*τ)*(m^2 * bias f l r) + 16*τ*(∫ x in a..b, g x ^ 2) := by
  obtain ⟨z,hz,he⟩ := mean_value hD.cont hlr.le
  let E := ∫ x in a..b, g x ^ 2
  let D := fun x => (f x - f z)^2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall (by linarith : a ≤ b)
    fun _ => sq_nonneg _
  have hi (u v : ℝ) : IntervalIntegrable D volume u v :=
    ((hD.cont.sub continuous_const).pow 2).intervalIntegrable _ _
  have hB : 0 ≤ bias f l r := bias_nonneg hlr.le
  have hw : 0 < 1/m := by positivity
  have hl' : l-a ≤ 1/m := (le_div_iff₀ hm).mpr (by linarith)
  have hr' : b-r ≤ 1/m := (le_div_iff₀ hm).mpr (by linarith)
  let K := 2*m*bias f l r + 4*(1/m)*E
  have hK : 0 ≤ K := by unfold K; positivity
  have bound (x : ℝ) (hx : x ∈ Icc a l ∨ x ∈ Icc r b) : D x ≤ K := by
    by_cases h : r-l ≤ 1/m
    · have h1 : D x ≤ (b-a)*E := incr_sq hD
        (by rcases hx with ⟨_,_⟩|⟨_,_⟩ <;> constructor <;> linarith)
        ⟨hal.trans hz.1,hz.2.trans hrb⟩
      exact h1.trans ((mul_le_mul_of_nonneg_right (show b-a ≤ 4*(1/m) by linarith) hE).trans
        (le_add_of_nonneg_left (by positivity)))
    have strip {u v p q : ℝ} (hu : a ≤ u) (hv : v ≤ b) (hw' : v-u ≤ 2*(1/m))
        (hp : l ≤ p) (hq : q ≤ r) (hpq : q-p = 1/m)
        (hx' : x ∈ Icc u v) (hu' : u ≤ p) (hv' : q ≤ v) : D x ≤ K := by
      have hpq' : p ≤ q := by linarith
      have h1 : (∫ y in p..q, D y) ≤ bias f l r := by
        rw [he]
        exact intervalIntegral.integral_mono_interval hp hpq' hq
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hi l r)
      have h2 : (∫ _ in p..q, D x) ≤ ∫ y in p..q, 2 * D y + 4*(1/m)*E := by
        apply intervalIntegral.integral_mono_on hpq' intervalIntegrable_const
          (((hi p q).const_mul _).add intervalIntegrable_const)
        intro y hy
        have h3 := incr_sq hD hx' ⟨hu'.trans hy.1,hy.2.trans hv'⟩
        have h4 : (f x - f y)^2 ≤ 2*(1/m) * E :=
          h3.trans (mul_le_mul hw'
            (intervalIntegral.integral_mono_interval hu (hu'.trans (hpq'.trans hv')) hv
              (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hD.sq a b))
            (intervalIntegral.integral_nonneg_of_forall (hu'.trans (hpq'.trans hv')) fun _ => sq_nonneg _) (by positivity))
        unfold D
        nlinarith [sq_nonneg (f x - 2*f y + f z)]
      rw [intervalIntegral.integral_const, intervalIntegral.integral_add
        ((hi p q).const_mul _) intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, hpq] at h2
      apply le_of_mul_le_mul_left _ hw
      rw [show 1/m*K = 2*bias f l r + 1/m*(4*(1/m)*E) by unfold K; field_simp]
      linarith
    rcases hx with ⟨hx,hx'⟩|⟨hx,hx'⟩
    · exact strip (u:=a) (v:=l+1/m) (p:=l) (q:=l+1/m) le_rfl (by linarith)
        (by linarith) le_rfl (by linarith) (by ring) ⟨hx,by linarith⟩ hal le_rfl
    · exact strip (u:=r-1/m) (v:=b) (p:=r-1/m) (q:=r) (by linarith) le_rfl
        (by linarith) (by linarith) le_rfl (by ring) ⟨by linarith,hx'⟩ le_rfl hrb
  have left : (∫ x in a..l, D x) ≤ ∫ _ in a..l, K :=
    intervalIntegral.integral_mono_on hal (hi a l) intervalIntegrable_const fun x h => bound x (.inl h)
  have right : (∫ x in r..b, D x) ≤ ∫ _ in r..b, K :=
    intervalIntegral.integral_mono_on hrb (hi r b) intervalIntegrable_const fun x h => bound x (.inr h)
  rw [intervalIntegral.integral_const,smul_eq_mul] at left right
  have hh : bias f a b ≤ ∫ x in a..b, D x := by
    unfold D
    simp_rw [fun x => sub_sq_comm (f x) (f z)]
    exact bias_le hD.cont (by linarith) _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a l) (hi l b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi l r) (hi r b)] at hh
  change bias f l r = ∫ x in l..r, D x at he
  have hsum : bias f a b ≤ bias f l r + (2*τ/m)*K := by
    have := mul_le_mul_of_nonneg_right
      (show l-a+(b-r) ≤ 2*τ/m from (le_div_iff₀ hm).mpr (by linarith)) hK
    linarith
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg m)).trans ?_
  rw [show m^2*(bias f l r + 2*τ/m*K) =
    (1 + 4*τ)*(m^2*bias f l r) + 8*τ*E by unfold K; field_simp; ring]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith) hE)

end OracleCount.HaarRisk
