module

public import Penalised.Cancel
import Mathlib.Tactic

/-! The integrals of the four slope bounds on an event are controlled by
a cubic in the horizon times a common bound on the restricted second moments
of the unit-interval oscillations and the mass of the event. -/

open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def capConstant (θ p : ℝ) := 4 * (θ^2 + 12*|p| + 14400)

variable {s : Set Path} {a : ℝ} {φ : Path → Path}

private theorem account_bound (hφ : MeasurePreserving φ wiener wiener)
    (h : ∀ i : ℕ, (∫ W in s, stepOsc (φ W) i ^ 2 ∂wiener) ≤ a) (k : ℕ) :
    (∫ W in s, account (φ W) k ∂wiener) ≤ (2*k+1)*a := by
  have ii (j : ℕ) : Integrable (fun W => prefixSq (φ W) j) (wiener.restrict s) :=
    (hφ.integrable_comp_of_integrable (prefix_int j)).restrict
  have pref (j : ℕ) : (∫ W in s, prefixSq (φ W) j ∂wiener) ≤ j*a := by
    unfold prefixSq
    have ip (i : ℕ) : Integrable (fun W => stepOsc (φ W) i ^ 2) (wiener.restrict s) :=
      (hφ.integrable_comp_of_integrable
        ((stationary_shift i).integrable_comp_of_integrable sq_integrable)).restrict
    rw [integral_finsetSum _ (fun i _ => ip i)]
    exact (Finset.sum_le_sum (s := Finset.range j) (fun i _ => h i)).trans_eq
      (by simp)
  simp only [account,Nat.floor_natCast]
  rw [integral_add (ii _) (ii _)]
  exact (add_le_add (pref k) (pref (k+1))).trans_eq (by push_cast; ring)

private theorem cap_bound (θ : ℝ) (p : ℝ) (n k : ℕ) (hk : k ≤ n+2)
    (ha : 0 ≤ a) (hm : wiener.real s ≤ a)
    (hφ : MeasurePreserving φ wiener wiener)
    (h : ∀ i : ℕ, (∫ W in s, stepOsc (φ W) i ^ 2 ∂wiener) ≤ a) :
    (∫ W in s, cap θ p k (φ W) ∂wiener) ≤
      (θ^2 + 12*|p| + 14400)*((n:ℝ)+3)^3*a := by
  have ii : Integrable (fun W => account (φ W) k) (wiener.restrict s) :=
    (hφ.integrable_comp_of_integrable (account_int k)).restrict
  have ic : Integrable (fun W => cap θ p k (φ W)) (wiener.restrict s) :=
    (hφ.integrable_comp_of_integrable (cap_int θ p k)).restrict
  let A := θ^2 * (k:ℝ)^3 + 12*|p| * k
  have hA : 0 ≤ A := by unfold A; positivity
  have hk' : (k:ℝ) ≤ n+2 := by exact_mod_cast hk
  have hnn : (0:ℝ) ≤ n := by positivity
  have h3 : (n:ℝ)+3 ≤ ((n:ℝ)+3)^3 := by
    apply le_self_pow₀ (by linarith) (by decide)
  have hk3 : (k:ℝ)^3 ≤ ((n:ℝ)+3)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ ≤ ∫ W in s, A + 7200 * account (φ W) k ∂wiener := by
      apply integral_mono ic ((integrable_const A).add (ii.const_mul _))
      intro W
      simp only [Pi.add_apply, cap, A]
      linarith [(value_bounds_signed θ p (show |(1/2:ℝ)| ≤ 1/2 by norm_num) k (φ W)).2,
        (value_bounds_signed θ p (show |(-1/2:ℝ)| ≤ 1/2 by norm_num) k (φ W)).1]
    _ ≤ a * A + 7200 * ((2*k+1)*a) := by
      rw [integral_add (integrable_const A) (ii.const_mul _), setIntegral_const,
        smul_eq_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hm hA)
        (mul_le_mul_of_nonneg_left (account_bound hφ h k) (by norm_num))
    _ = (A + 7200*(2*k+1))*a := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ ha
      unfold A
      linarith [mul_le_mul_of_nonneg_left hk3 (sq_nonneg θ),
        mul_le_mul_of_nonneg_left (hk'.trans (show (n:ℝ)+2 ≤ ((n:ℝ)+3)^3 by linarith)) (abs_nonneg p)]

theorem fourCap_bound (θ : ℝ) (p : ℝ) (n : ℕ) {s : Set Path} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ i : ℕ, (∫ W in s, stepOsc W i ^ 2 ∂wiener) ≤ a)
    (h' : ∀ i : ℕ, (∫ W in s, stepOsc (shift 1 W) i ^ 2 ∂wiener) ≤ a)
    (hm : wiener.real s ≤ a) :
    (∫ W in s, fourCap θ p n W ∂wiener) ≤ capConstant θ p * ((n:ℝ)+3)^3 * a := by
  have i (k) := (cap_int θ p k).restrict (s := s)
  have j (k) : Integrable (fun W => cap θ p k (shift 1 W)) (wiener.restrict s) :=
    ((stationary_shift 1).integrable_comp_of_integrable (cap_int θ p k)).restrict
  have ia : Integrable (fun W => cap θ p (n+2) W + cap θ p (n+1) W) (wiener.restrict s) :=
    (i _).add (i _)
  have ib : Integrable (fun W => cap θ p (n+1) (shift 1 W) + cap θ p n (shift 1 W))
      (wiener.restrict s) := (j _).add (j _)
  unfold fourCap
  rw [integral_add ia ib, integral_add (i _) (i _), integral_add (j _) (j _)]
  have hid := MeasurePreserving.id wiener
  exact (add_le_add
    (add_le_add (cap_bound θ p n (n+2) le_rfl ha hm hid h)
      (cap_bound θ p n (n+1) (by omega) ha hm hid h))
    (add_le_add (cap_bound θ p n (n+1) (by omega) ha hm (stationary_shift 1) h')
      (cap_bound θ p n n (by omega) ha hm (stationary_shift 1) h'))).trans_eq
        (by unfold capConstant; ring)

end OracleCount.Penalised.Local
