module
public import Penalised.FastMarkedTaylor
import Mathlib.Tactic

/-! The population projection and the smoothing correction at short widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedBias
open Real MeasureTheory Set Filter Topology MarkedBase
open scoped Classical

variable {n : ℕ} {f : ℝ → ℝ} {e : ℝ × ℝ} {γ m B K T y A h L : ℝ}

def Lip (f : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x-f y| ≤ T*|x-y|

theorem oscillation (hf : Continuous f) (ht : 0 ≤ T) (hl : Lip f T) (he : Bias.Inside e)
    {x : ℝ} (hx : x ∈ Icc e.1 e.2) :
    |f x-Bias.avg f e| ≤ T*(e.2-e.1) := by
  obtain ⟨y,hy,hy'⟩ := Bias.avg_attained hf he
  rw [← hy']
  refine (hl _ (Icc_subset_Icc he.1 he.2.2 hx)
    _ (Icc_subset_Icc he.1 he.2.2 (Ioo_subset_Icc_self hy))).trans ?_
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩) ht

theorem small_cube (hh : 0 < h) (hL : 1 ≤ L) (hc : (n:ℝ)*h^3 = L)
    (hs : e.2-e.1 ≤ h/L^6) : (n:ℝ)*(e.2-e.1)^3 ≤ 1 := by
  have hp := zero_lt_one.trans_le hL
  have hle : e.2-e.1 ≤ h/L :=
    hs.trans (div_le_div_of_nonneg_left hh.le hp (le_self_pow₀ hL (by decide)))
  calc
    _ ≤ (n:ℝ)*(h/L)^3 := mul_le_mul_of_nonneg_left (Odd.strictMono_pow
      (show Odd 3 by decide) |>.monotone hle) (Nat.cast_nonneg _)
    _ = L/L^3 := by rw [div_pow,← mul_div_assoc,hc]
    _ ≤ 1 := (div_le_one (by positivity)).mpr (le_self_pow₀ hL (by decide))

theorem projection (hf : Continuous f) (hg : 0 ≤ γ) (hm : 0 < m)
    (hK : 0 < K) (hk : ∀ x ∈ Icc m B, x^(γ-1) ≤ K)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc m B)
    (ht : 0 ≤ T) (hl : Lip f T) (he : Bias.Inside e)
    (hA : Bias.avg f e ∈ Icc m B) (hc : (n:ℝ)*(e.2-e.1)^3 ≤ 1) :
    |(n:ℝ)*Bias.gap f (Bias.phi γ) e| ≤ K*T^2 := by
  let G := fun t => powerDev γ (f t) (Bias.avg f e)
  have hi : Continuous G := (((Bias.phi_cont hg).comp hf).sub continuous_const).sub
    (continuous_const.mul (hf.sub continuous_const))
  have hb : |Bias.gap f (Bias.phi γ) e| ≤ (e.2-e.1)*(K*(T*(e.2-e.1))^2) := by
    rw [← Bias.centered hf ((Bias.phi_cont hg).comp hf) he (Bias.psi γ)]
    change |∫ x in e.1..e.2, G x| ≤ _
    have eq : (∫ _x in e.1..e.2, K*(T*(e.2-e.1))^2) = (e.2-e.1)*(K*(T*(e.2-e.1))^2) :=
      by rw [intervalIntegral.integral_const,smul_eq_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs he.2.1.le).trans (le_trans ?_ eq.le)
    refine intervalIntegral.integral_mono_on he.2.1.le
      (hi.abs.intervalIntegrable _ _) intervalIntegrable_const ?_
    intro t ht'
    have hx := hF _ (Icc_subset_Icc he.1 he.2.2 ht')
    have hn : 0 ≤ G t := by
      simpa only [zero_mul] using Bias.curvature hg (hm.trans_le hx.1)
        (hm.trans_le hA.1) (k := 0) (fun x h => rpow_nonneg
          (hm.le.trans (uIcc_subset_Icc hx hA h).1) _)
    rw [abs_of_nonneg hn]
    exact (power_quadratic hg hm hk hx hA).trans (mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr ((oscillation hf ht hl he ht').trans (le_abs_self _))) hK.le)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)).trans ?_
  linear_combination (K*T^2)*hc

theorem smoothing (hg : 0 ≤ γ) (hm : 0 < m) (h1 : 1 ∈ Icc m B)
    (hK : 0 < K) (hk : ∀ x ∈ Icc m B, x^(γ-1) ≤ K)
    (hn : 2 ≤ n) (he : Bias.Inside e) (hA : A ∈ Icc m B) (hy : y ∈ Icc m B) :
    |(n:ℝ)*(e.2-e.1)*(powerDev γ A (mixHeight (mix γ n) y) - powerDev γ A y)| ≤
      2*K*B*B := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hp := zero_lt_one.trans_le hn'
  have hB := zero_lt_one.trans_le h1.2
  have hv : mix γ n ∈ Icc (0:ℝ) (1/n) := by
    unfold mix
    split <;> exact ⟨by positivity, by first | exact le_rfl | positivity⟩
  have hle := hv.2.trans ((div_le_one hp).mpr hn')
  have hz : mixHeight (mix γ n) y ∈ Icc m B := by
    simpa only [mixHeight,smul_eq_mul,mul_one] using (convex_Icc (𝕜 := ℝ) m B) hy h1
      (sub_nonneg.mpr hle) hv.1 (sub_add_cancel 1 (mix γ n))
  have hs : |mixHeight (mix γ n) y - y| ≤ B*(1/(n:ℝ)) := by
    rw [show mixHeight (mix γ n) y - y = (1-y)*mix γ n by unfold mixHeight; ring,
      abs_mul,abs_of_nonneg hv.1]
    exact mul_le_mul (abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1,h1.2]⟩)
      hv.2 hv.1 hB.le
  have hw := sub_pos.mpr he.2.1
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*(e.2-e.1))]
  refine (mul_le_mul_of_nonneg_left ((power_move hg hm hK hk hA hy hz).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))) (by positivity)).trans ?_
  field_simp
  linarith only [he.1,he.2.2]

end OracleCount.Penalised.Extreme.Fast.MarkedBias
