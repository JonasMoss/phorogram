module
public import NearZero.Split
public import NearZero.Power
public import Penalised.FastMarkedSplit
import Mathlib.Tactic

/-! For the density 2x, two halves of a bin at zero have a smaller Kullback–Leibler loss than the
bin itself, by a multiple of the squared length. -/
noncomputable section
@[expose] public section
namespace OracleCount.NearZero
open Set MeasureTheory Penalised Real
open Penalised.Extreme.Fast (powerLoss powerDev mixHeight)
open Penalised.Extreme.Fast.Bias (phi psi phi_cont)
open Penalised.Extreme.Fast.ShapeReplace
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {D E : Bins} {w t a l r h ε : ℝ} {f : ℝ → ℝ}

abbrev ramp (x : ℝ) : ℝ := 2*x

theorem ramp_eq : ramp = powDens 1 := by ext x; norm_num [powDens]

theorem ramp_h1 : H1Density ramp := ramp_eq ▸ powDens_h1 1

theorem ramp_prim (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    prim (ext ramp) r-prim (ext ramp) l = r^2-l^2 := by
  rw [prim_sub ramp_h1.dens.cont,intervalIntegral.integral_congr (g := fun x => 2*x) fun x hx => ?_,
    intervalIntegral.integral_const_mul,integral_id]
  · ring
  · rw [uIcc_of_le hlr] at hx
    exact ext_eq ⟨hl.trans hx.1,hx.2.trans hr⟩

/-- Twice the Kullback–Leibler loss of a height on one bin. -/
theorem dev_int (hf : Continuous f) (l r : ℝ) (h : ℝ) :
    (∫ x in l..r, powerDev 0 (f x) h) = (∫ x in l..r, phi 0 (f x)) -
      2*log h*(prim f r-prim f l)-2*(prim f r-prim f l)+2*h*(r-l) := by
  have e (x : ℝ) : powerDev 0 (f x) h = phi 0 (f x)-(2*log h+2)*f x+2*h := by
    simp only [powerDev,Extreme.Fast.Bias.residual,phi,psi,ite_true]; ring
  have i1 : IntervalIntegrable (fun x => phi 0 (f x)) volume l r :=
    ((phi_cont le_rfl).comp hf).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => (2*log h+2)*f x) volume l r :=
    (continuous_const.mul hf).intervalIntegrable _ _
  simp_rw [e]
  rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
    intervalIntegral.integral_sub i1 i2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,prim_sub hf,smul_eq_mul]
  ring

def cellLoss (ε : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ :=
  ∫ x in e.1..e.2, powerDev 0 (f x) (mixHeight ε (sampleHeight X e.1 e.2))

/-- Two partitions that differ only before a. -/
theorem swap_loss (hD : Valid w D) (ha : a ≤ 1) (hk : IsKnot D a)
    {E E' : Bins} (hE : Piece 0 a E) (hE' : Piece 0 a E') :
    powerLoss 0 ε f X (swap D a E)-powerLoss 0 ε f X (swap D a E') =
      (∑ e ∈ E, cellLoss ε f X e)-∑ e ∈ E', cellLoss ε f X e := by
  have hi := inside hD le_rfl ha (knot_zero hD.1) hk
  have h1 : (∑ e ∈ swap D a E, cellLoss ε f X e)-(∑ e ∈ D, cellLoss ε f X e) = _ :=
    sum_change hD (Finset.filter_subset _ _) hi.1 hE (cellLoss ε f X)
  have h2 : (∑ e ∈ swap D a E', cellLoss ε f X e)-(∑ e ∈ D, cellLoss ε f X e) = _ :=
    sum_change hD (Finset.filter_subset _ _) hi.1 hE' (cellLoss ε f X)
  change (∑ e ∈ swap D a E, cellLoss ε f X e)-(∑ e ∈ swap D a E', cellLoss ε f X e) = _
  linarith

/-- The two halves of [0,a). -/
def halves (a : ℝ) : Bins := {(0,a/2)} ∪ {(a/2,a)}

theorem halves_sum (ha : 0 < a) (F : ℝ × ℝ → ℝ) : ∑ e ∈ halves a, F e = F (0,a/2)+F (a/2,a) := by
  rw [halves,Finset.sum_union,Finset.sum_singleton,Finset.sum_singleton]
  rw [Finset.disjoint_singleton]
  intro e
  have := congrArg Prod.fst e
  simp only at this
  linarith

theorem halves_feasible (hw : 0 < w) (ha : 2*w ≤ a) : Feasible w 0 a (halves a) :=
  two_bins hw (by linarith) (by linarith)

theorem halves_gain (ha : 0 < a) (ha1 : a ≤ 1)
    (h0 : 0 < mixHeight ε (sampleHeight X 0 a)) (h1 : 0 < mixHeight ε (sampleHeight X 0 (a/2)))
    (h2 : 0 < mixHeight ε (sampleHeight X (a/2) a)) :
    (∑ e ∈ ({(0,a)} : Bins), cellLoss ε (ext ramp) X e)-∑ e ∈ halves a, cellLoss ε (ext ramp) X e =
      a^2/2*log (mixHeight ε (sampleHeight X 0 (a/2))/mixHeight ε (sampleHeight X 0 a)) +
      3*a^2/2*log (mixHeight ε (sampleHeight X (a/2) a)/mixHeight ε (sampleHeight X 0 a)) := by
  have hc := ramp_h1.dens.cont
  have hm := sampleMass_split (X := X) (show 0 ≤ a/2 by positivity) (show a/2 ≤ a by linarith)
  have e0 : sampleMass X 0 a = a*sampleHeight X 0 a := by
    rw [sampleHeight,sub_zero]; exact (mul_div_cancel₀ _ ha.ne').symm
  have e1 : sampleMass X 0 (a/2) = a/2*sampleHeight X 0 (a/2) := by
    rw [sampleHeight,sub_zero]; exact (mul_div_cancel₀ _ (by positivity)).symm
  have e2 : sampleMass X (a/2) a = a/2*sampleHeight X (a/2) a := by
    rw [sampleHeight,show a-a/2 = a/2 by ring]; exact (mul_div_cancel₀ _ (by positivity)).symm
  rw [e0,e1,e2] at hm
  have hF : (∫ x in (0:ℝ)..a, phi 0 (ext ramp x)) =
      (∫ x in (0:ℝ)..a/2, phi 0 (ext ramp x))+∫ x in (a/2)..a, phi 0 (ext ramp x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (((phi_cont le_rfl).comp hc).intervalIntegrable _ _)
      (((phi_cont le_rfl).comp hc).intervalIntegrable _ _)).symm
  rw [halves_sum ha,Finset.sum_singleton]
  simp only [cellLoss]
  rw [dev_int hc,dev_int hc,dev_int hc,hF,ramp_prim le_rfl ha.le ha1,
    ramp_prim le_rfl (by positivity) (by linarith),ramp_prim (by positivity) (by linarith) ha1,
    log_div h1.ne' h0.ne',log_div h2.ne' h0.ne']
  have hs : 2*mixHeight ε (sampleHeight X 0 a)*(a-0) = 2*mixHeight ε (sampleHeight X 0 (a/2))*(a/2-0) +
      2*mixHeight ε (sampleHeight X (a/2) a)*(a-a/2) := by
    unfold mixHeight; linear_combination -2*(1-ε)*hm
  rw [hs]; ring

/-- Numbers close to those of the density give at least a²/6. -/
theorem gain_lower {x y z : ℝ} (hz : 0 < z) (hx : 0.485*z ≤ x) (hy : 1.47*z ≤ y) :
    a^2/6 ≤ a^2/2*log (x/z)+3*a^2/2*log (y/z) := by
  have h1 : 0.485 ≤ x/z := (le_div_iff₀ hz).mpr hx
  have h2 : 1.47 ≤ y/z := (le_div_iff₀ hz).mpr hy
  have h3 : 1/3 ≤ log (x/z)+3*log (y/z) := by
    have e1 : log (x/z)+3*log (y/z) = log (x/z*(y/z)^3) := by
      rw [log_mul (by linarith) (by positivity),log_pow]; norm_num
    have h4 : 3/2 ≤ x/z*(y/z)^3 := by
      have := mul_le_mul h1 (pow_le_pow_left₀ (by norm_num) h2 3) (by norm_num) (by linarith)
      norm_num at this ⊢; linarith
    rw [e1]
    refine le_trans ?_ (log_le_log (by norm_num) h4)
    have := one_sub_inv_le_log_of_pos (show (0:ℝ) < 3/2 by norm_num)
    norm_num at this ⊢; linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg a)]

/-- When the four masses near t and t/2 are close to their means, the halves gain t²/24. -/
theorem close_gain (ht : 0 < t) (hw : 0 < w) (hwt : w ≤ t/1000) (ha : |a-t| ≤ w) (ha1 : a ≤ 1)
    (hε : 0 ≤ ε) (hεt : ε ≤ t/1000) (hε1 : ε ≤ 1/2)
    (m1 : |sampleMass X 0 (t-w)-(t-w)^2| ≤ t^2/1000) (m2 : |sampleMass X 0 (t+w)-(t+w)^2| ≤ t^2/1000)
    (m3 : |sampleMass X 0 ((t-w)/2)-((t-w)/2)^2| ≤ t^2/1000)
    (m4 : |sampleMass X 0 ((t+w)/2)-((t+w)/2)^2| ≤ t^2/1000) :
    t^2/24 ≤ (∑ e ∈ ({(0,a)} : Bins), cellLoss ε (ext ramp) X e) -
      ∑ e ∈ halves a, cellLoss ε (ext ramp) X e := by
  obtain ⟨a1,a2⟩ := abs_le.mp ha
  have ha0 : 0 < a := by linarith
  rw [abs_le] at m1 m2 m3 m4
  have u1 := mass_mono X (le_refl (0:ℝ)) (show 0 ≤ t-w by linarith) (show t-w ≤ a by linarith)
  have u2 := mass_mono X (le_refl (0:ℝ)) ha0.le (show a ≤ t+w by linarith)
  have u3 := mass_mono X (le_refl (0:ℝ)) (show 0 ≤ (t-w)/2 by linarith) (show (t-w)/2 ≤ a/2 by linarith)
  have u4 := mass_mono X (le_refl (0:ℝ)) (show 0 ≤ a/2 by linarith) (show a/2 ≤ (t+w)/2 by linarith)
  have hm := sampleMass_split (X := X) (show 0 ≤ a/2 by positivity) (show a/2 ≤ a by linarith)
  have sq1 : (999/1000*t)^2 ≤ (t-w)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have sq2 : (t+w)^2 ≤ (1001/1000*t)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have ht2 : 0 < t^2 := by positivity
  set M := sampleMass X 0 a
  set M1 := sampleMass X 0 (a/2)
  set M2 := sampleMass X (a/2) a
  have b1 : 0.996*t^2 ≤ M := by nlinarith [m1.1]
  have b2 : M ≤ 1.0031*t^2 := by nlinarith [m2.2]
  have b3 : 0.2484*t^2 ≤ M1 := by nlinarith [m3.1]
  have b4 : M1 ≤ 0.2516*t^2 := by nlinarith [m4.2]
  have e0 : sampleHeight X 0 a = M/a := by rw [sampleHeight,sub_zero]
  have e1 : sampleHeight X 0 (a/2) = 2*M1/a := by rw [sampleHeight,sub_zero]; field_simp; rfl
  have e2 : sampleHeight X (a/2) a = 2*M2/a := by
    rw [sampleHeight,show a-a/2 = a/2 by ring]; field_simp; rfl
  have hMa : 0.99*t ≤ M/a := by
    rw [le_div_iff₀ ha0]
    nlinarith
  have hε2 : 0 ≤ 1-ε := by linarith
  have hP : 0.49*t ≤ (1-ε)*(M/a) := by
    have := mul_le_mul (show 1/2 ≤ 1-ε by linarith) hMa (by positivity) hε2
    linarith
  have hx' := mul_le_mul_of_nonneg_left (show 0.49*(M/a) ≤ 2*M1/a by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) ha0.le) hε2
  have hy' := mul_le_mul_of_nonneg_left (show 1.49*(M/a) ≤ 2*M2/a by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) ha0.le) hε2
  rw [mul_left_comm] at hx' hy'
  have hz : mixHeight ε (M/a) ≤ 1.01*((1-ε)*(M/a)) := by unfold mixHeight; linarith
  have hz0 : 0 < mixHeight ε (M/a) := by unfold mixHeight; linarith
  have hx : 0.485*mixHeight ε (M/a) ≤ mixHeight ε (2*M1/a) := by
    have : 0.485*mixHeight ε (M/a) ≤ (1-ε)*(2*M1/a) := by linarith
    exact this.trans (le_add_of_nonneg_right hε)
  have hy : 1.47*mixHeight ε (M/a) ≤ mixHeight ε (2*M2/a) := by
    have : 1.47*mixHeight ε (M/a) ≤ (1-ε)*(2*M2/a) := by linarith
    exact this.trans (le_add_of_nonneg_right hε)
  rw [halves_gain ha0 ha1 (by rw [e0]; exact hz0) (by rw [e1]; linarith) (by rw [e2]; linarith),
    e0,e1,e2]
  refine le_trans ?_ (gain_lower hz0 hx hy)
  nlinarith

end OracleCount.NearZero
