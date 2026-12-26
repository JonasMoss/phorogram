module

public import PseudoRegular.FixedFamily
import Mathlib.Tactic

/-! Mesh and tolerance choices for a uniform bound over each rounded configuration. -/
open Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

structure Calibrated (n D : ℕ) (a M η v b : ℝ) : Prop where
  pos : 0 < n
  grid : 0 < D
  small : scale n * (1/D) ≤ a/2
  base : b = a * scale n^2
  high : scale n ≤ v
  move : (n:ℝ)*(1/D) ≤ η*b
  mass : (n:ℝ)*(M*(1/D)) ≤ v
  budget : a/2 + 3*η*(a/2+2*M*(2/a)) + ((1+1/η)*64*(24*(2/a)+2)+2/a)*(v/b) ≤ a

theorem calibrate {a M : ℝ} (ha : 0 < a) (hm : 0 < M) :
    ∃ (η C : ℝ) (D : ℕ → ℕ), 0 < η ∧ η ≤ 1 ∧ 0 < C ∧
      ∀ᶠ n in atTop, (D n:ℝ)+1 ≤ C*scale n ∧ ∃ v b, Calibrated n (D n) a M η v b := by
  let p := a/2+2*M*(2/a)
  have hp : 0 < p := by unfold p; positivity
  let η := min 1 (a/(12*p))
  have hη : 0 < η := by unfold η; positivity
  have hηp : η*(12*p) ≤ a := (le_div_iff₀ (by positivity : 0 < 12*p)).mp (min_le_right _ _)
  let q := (1+1/η)*64*(24*(2/a)+2)+2/a
  have hq : 0 < q := by unfold q; positivity
  let ρ := a/(4*q)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρq : ρ*(4*q) = a := div_mul_cancel₀ _ (by positivity)
  let s := min (a/2) (min (η*a) (ρ*a/M))
  have hs : 0 < s := by unfold s; positivity
  let D (n : ℕ) := ⌈scale n/s⌉₊
  refine ⟨η,1/s+2,D,hη,min_le_left _ _,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0, scale_limit.eventually (eventually_ge_atTop 1),
    scale_limit.eventually (eventually_ge_atTop (1/(ρ*a)))] with n hn ht hhigh
  have hT := scale_pos hn
  have hd : 0 < D n := Nat.ceil_pos.mpr (by positivity)
  have hd' : 0 < (D n:ℝ) := by exact_mod_cast hd
  have hstep : scale n * (1/D n) ≤ s := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hd',mul_comm s]
    exact (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have ha' := hstep.trans (show s ≤ a/2 from min_le_left _ _)
  have hstep' := hstep.trans (show s ≤ min (η*a) (ρ*a/M) from min_le_right _ _)
  let b := a * scale n^2
  have hb : 0 < b := by unfold b; positivity
  refine ⟨?_,ρ*b,b,hn,hd,ha',rfl,?_,?_,?_,?_⟩
  · have hD : (D n:ℝ) < scale n/s + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [add_mul,div_mul_eq_mul_div,one_mul]
    linarith only [hD,ht]
  · have h1 := (div_le_iff₀ (mul_pos hρ ha)).mp hhigh
    unfold b
    linarith only [mul_le_mul_of_nonneg_right h1 hT.le]
  · rw [← scale_cube n]
    unfold b
    linarith only [mul_le_mul_of_nonneg_right (le_min_iff.mp hstep').1 (sq_nonneg (scale n))]
  · have h1 := (le_div_iff₀ hm).mp (le_min_iff.mp hstep').2
    rw [← scale_cube n]
    unfold b
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (scale n))]
  · change a/2 + 3*η*p + q*(ρ*b/b) ≤ a
    rw [mul_div_cancel_right₀ _ hb.ne']
    linarith only [hηp,hρq]

end OracleCount.PseudoRegular
