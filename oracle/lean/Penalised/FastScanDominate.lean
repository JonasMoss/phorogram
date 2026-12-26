module
public import Penalised.FastScanNumerical
public import Penalised.FastScanSpeed
import Mathlib.Tactic

/-! One allowance for all the tiles of a smooth piece. The multiplier
is independent of the sample size, the width and the Hölder exponent. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanDominate
open Real Set ScanBlocks ScanNumerical

variable {τ b M K L h w f₀ z E V β : ℝ} {n : ℕ}

theorem width_le_one (hL : 1 ≤ L) : width L ≤ 1 := by
  rw [width,exp_le_one_iff]
  linarith [log_nonneg hL]

theorem mesh_bound (hL : 1 ≤ L) : √((1/L^3)*log L) ≤ 1/L := by
  have hp := zero_lt_one.trans_le hL
  have hlog : log L ≤ L := by linarith [log_le_sub_one_of_pos hp]
  rw [sqrt_le_iff]
  exact ⟨by positivity,(mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1/L^3)).trans_eq
    (by field_simp)⟩

def clockFactor (τ b M K : ℝ) := 2*K + 4*M*(τ+1)/b
def factor (τ b M K : ℝ) :=
  2*K/√b + (longConst τ b M K + shortConst τ b M K)*(K+clockFactor τ b M K+2)

theorem factor_nonneg (hτ : 0 < τ) (hb : 0 < b) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    0 ≤ factor τ b M K := by
  unfold factor clockFactor longConst shortConst bridgeCost ceiling H
  positivity

private theorem coupled {N : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (hn : 0 < n)
    (hw : 0 < w) (hE : E ≤ K*log n) (hN : (n:ℝ)*w*b ≤ N) :
    2*E/√N ≤ 2*K/√b * (1*log n/√((n:ℝ)*w)) := by
  have := log_natCast_nonneg n
  have ht : 0 < (n:ℝ)*w*b := by positivity
  calc
    _ ≤ 2*(K*log n)/√((n:ℝ)*w*b) :=
      div_le_div₀ (by positivity) (by linarith only [hE]) (sqrt_pos.mpr ht) (sqrt_le_sqrt hN)
    _ = _ := by rw [sqrt_mul (by positivity : 0 ≤ (n:ℝ)*w)]; ring

private theorem combine {R S N : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (hM : 0 ≤ M) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hh : 0 < h) (hz : z ∈ Icc 0 (K*R))
    (hS : 0 ≤ S)
    (hd : E/√N ≤ 2*K/√b*S) (hd' : 2*E/√(N*width L) ≤ 2*K/√b*S)
    (hV : √L*V ≤ K*S) (hr : √L*R ≤ S)
    (hh' : √L*h ≤ S) (ha : √L*(1/L^3) ≤ S) (hm : 1/L ≤ S) :
    longBound τ b M K E N L (1/L^3) V (tolerance τ b M h z) h ≤ factor τ b M K * S ∧
    shortBound τ b M K E N L (1/L^3) (tolerance τ b M h z) ≤ factor τ b M K * S := by
  let ε := tolerance τ b M h z
  have hc : 0 ≤ clockFactor τ b M K := by unfold clockFactor; positivity
  have he : 0 ≤ ε := by have := hz.1; unfold ε tolerance; positivity
  have hl : 0 ≤ longConst τ b M K := by unfold longConst H; positivity
  have hs : 0 ≤ shortConst τ b M K := by unfold shortConst bridgeCost ceiling H; positivity
  have hε : √L*ε ≤ clockFactor τ b M K * S := by
    have hi := mul_le_mul_of_nonneg_left hz.2 (sqrt_nonneg L)
    have hj := mul_le_mul_of_nonneg_left hr hK
    have hk := mul_le_mul_of_nonneg_left hh' (show 0 ≤ 4*M*(τ+1)/b by positivity)
    unfold ε tolerance clockFactor
    simp only [div_eq_mul_inv] at hk ⊢
    linarith only [hi,hj,hk]
  have hlog : √(log L) ≤ √L := sqrt_le_sqrt
    ((log_le_sub_one_of_pos (zero_lt_one.trans_le hL)).trans (sub_le_self _ zero_le_one))
  have hmesh := (mesh_bound hL).trans hm
  have htime := mul_le_mul_of_nonneg_left hlog (show 0 ≤ ε+h by positivity)
  let T := (K+clockFactor τ b M K+2)*S
  have ht : 0 ≤ T := by unfold T; positivity
  have h₁ : √L*V + (ε+h)*√(log L) + √(1/L^3*log L) ≤ T := by
    unfold T
    linarith only [hV,hε,hmesh,htime,hh']
  have h₂ : (1/L^3+ε)*√L + √(1/L^3*log L) ≤ T := by
    unfold T
    linarith only [ha,hε,hmesh,mul_nonneg hK hS]
  have h₃ : 2*K/√b*S + (longConst τ b M K + shortConst τ b M K)*T =
      factor τ b M K * S := by unfold T factor; ring
  constructor
  · exact (add_le_add hd ((mul_le_mul_of_nonneg_left h₁ hl).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs) ht))).trans_eq h₃
  exact (add_le_add hd' ((mul_le_mul_of_nonneg_left h₂ hs).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hl) ht))).trans_eq h₃

/-- Explicit domination. The same factor absorbs both errors,
with no extra logarithm and no lower bound on the exponent β. -/
theorem bounds (hτ : 0 < τ) (hb : 0 < b) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hn : 0 < n) (hL : 1 ≤ L) (hh : 0 < h) (hw : w = h*width L) (hf : b ≤ f₀)
    (hE : E ∈ Icc 0 (K*log n)) (hV : V ≤ K*h^β)
    (hz : z ∈ Icc 0 (ScanSpeed.relative n L h K)) :
    longBound τ b M K E (n*h*f₀) L (1/L^3) V (tolerance τ b M h z) h ≤
      ScanSpeed.allowance n L h w β (factor τ b M K) ∧
    shortBound τ b M K E (n*h*f₀) L (1/L^3) (tolerance τ b M h z) ≤
      ScanSpeed.allowance n L h w β (factor τ b M K) := by
  let R := ScanSpeed.relative n L h 1
  let P := ScanSpeed.empirical n w 1
  let S := P + √L*(h^β+(R+h+1/L^3)) + 1/L
  have hp := zero_lt_one.trans_le hL
  have hR : 0 ≤ R := by unfold R ScanSpeed.relative; positivity
  have hP : 0 ≤ P := by have := log_natCast_nonneg n; unfold P ScanSpeed.empirical; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have hβ := rpow_pos_of_pos hh β
  have hmain : √L*(h^β+(R+h+1/L^3)) ≤ S :=
    (le_add_of_nonneg_left hP).trans (le_add_of_nonneg_right (by positivity))
  have hp' : P ≤ S := (le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))
  have hb' : 1/L ≤ S := le_add_of_nonneg_left (by positivity)
  have hmono (u : ℝ) (hu : u ≤ h^β+(R+h+1/L^3)) : √L*u ≤ S :=
    (mul_le_mul_of_nonneg_left hu (sqrt_nonneg _)).trans hmain
  have ha : 0 ≤ 1/L^3 := by positivity
  have hvar : √L*V ≤ K*S := calc
    _ ≤ √L*(K*h^β) := mul_le_mul_of_nonneg_left hV (sqrt_nonneg _)
    _ = K*(√L*h^β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ (le_add_of_nonneg_right (by positivity))) hK
  have hz' : z ∈ Icc 0 (K*R) := by
    rw [show K*R = ScanSpeed.relative n L h K by unfold R ScanSpeed.relative; ring]
    exact hz
  have hq : 0 < width L := exp_pos _
  have hw' : 0 < w := hw.symm ▸ mul_pos hh hq
  have ht : (n:ℝ)*w*b ≤ n*h*f₀*width L := by
    rw [hw]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (n:ℝ)*h)) hq.le)
    exact le_of_eq (by ring)
  have hn' : (n:ℝ)*w*b ≤ n*h*f₀ :=
    ht.trans (mul_le_of_le_one_right (mul_nonneg (by positivity) (hb.le.trans hf)) (width_le_one hL))
  have hcount {N : ℝ} (hN : (n:ℝ)*w*b ≤ N) : 2*E/√N ≤ 2*K/√b*S :=
    (coupled hb hK hn hw' hE.2 hN).trans (mul_le_mul_of_nonneg_left hp' (by positivity))
  have hsmall : E/√(n*h*f₀) ≤ 2*K/√b*S :=
    (div_le_div_of_nonneg_right (by linarith [hE.1] : E ≤ 2*E) (sqrt_nonneg _)).trans
      (hcount hn')
  exact combine hτ hb hM hK hL hh hz' hS hsmall (hcount ht) hvar
    (hmono _ (by linarith)) (hmono _ (by linarith)) (hmono _ (by linarith)) hb'

theorem uniform (hτ : 0 < τ) (hb : 0 < b) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {n : ℕ} {L h w f₀ E V β z : ℝ},
      0 < n → 1 ≤ L → 0 < h → w = h*width L → b ≤ f₀ →
      E ∈ Icc 0 (K*log n) → V ∈ Icc 0 (K*h^β) →
      z ∈ Icc 0 (ScanSpeed.relative n L h K) →
      longBound τ b M K E (n*h*f₀) L (1/L^3) V (tolerance τ b M h z) h ≤
        ScanSpeed.allowance n L h w β A ∧
      shortBound τ b M K E (n*h*f₀) L (1/L^3) (tolerance τ b M h z) ≤
        ScanSpeed.allowance n L h w β A := by
  refine ⟨factor τ b M K,factor_nonneg hτ hb hM hK,?_⟩
  intro n L h w f₀ E V β z hn hL hh hw hf hE hV hz
  exact bounds hτ hb hM hK hn hL hh hw hf hE hV.2 hz

/-- Both error slots in the transfer accept the same allowance. -/
theorem accuracy {m : ℕ} {σ C x p Z : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hn : 0 < n) (hL : 1 ≤ L) (hh : 0 < h) (hw : w = h*width L) (hf : b ≤ f₀)
    (hscale : L = n*h^3) (hs : h*M ≤ b)
    (hE : C*log m+x ∈ Icc 0 (K*log n)) (hV : V ∈ Icc 0 (K*h^β))
    (hcount : |(m:ℝ)/(n*p)-1| ≤ z) (hz : z ≤ ScanSpeed.relative n L h K) (hz' : z ≤ 1)
    (hξ : |ScanTransfer.fluct m σ (n*h*f₀) (n*p)| ≤ K*√(log L))
    (he : ScanSpeed.allowance n L h w β (factor τ b M K) ≤ 1) (hZ : 6*√L ≤ Z) :
    let d := ScanSpeed.allowance n L h w β (factor τ b M K)
    ScanControl.Accuracy n m h τ f₀ p σ C x b M V z (tolerance τ b M h z) d d L Z (1/L^3) := by
  obtain ⟨hlong,hshort⟩ := bounds hτ hb hM hK hn hL hh hw hf hE hV.2
    ⟨(abs_nonneg _).trans hcount,hz⟩
  exact ScanNumerical.accuracy hτ hb hf hM hV.1 hh.le hs hK hL hscale rfl hz' hcount hξ
    hlong hshort (cap_sufficient hL he hZ)

/-- The count fluctuation bound also gives the required scale for
z, uniformly for frozen densities between b and A. -/
theorem relative_bound {A : ℝ} (hτ : 0 < τ) (hb : 0 < b) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hn : 0 < n) (hL : 1 ≤ L) (hh : 0 < h) (hf : b ≤ f₀) :
    ScanNumerical.relative τ b A K L (n*h*f₀) ≤
      ScanSpeed.relative n L h (K*A/(√b*τ*b)) := by
  have hl := zero_lt_one.trans_le hL
  have hlog : √(log L) ≤ √L := sqrt_le_sqrt
    ((log_le_sub_one_of_pos hl).trans (sub_le_self _ zero_le_one))
  unfold ScanNumerical.relative ScanSpeed.relative
  calc
    _ ≤ K*√L/√(n*h*b)*(A/(τ*b)) := by gcongr
    _ = _ := by rw [sqrt_mul (by positivity : 0 ≤ (n:ℝ)*h)]; ring

end OracleCount.Penalised.Extreme.Fast.ScanDominate
