module
public import Penalised.FastPower
import Mathlib.Tactic

/-! A multiplicative approximation of the density-power bias profile. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.Bias
open Real Set MeasureTheory

def profile (f g : ℝ → ℝ) (a x : ℝ) :=
  f x ^ a * (g x ^ 2 / f x) ^ (1/3:ℝ)

variable {f g : ℝ → ℝ} {a V C r : ℝ} {Z : Finset ℝ}

theorem profile_cube (g : ℝ → ℝ) (a : ℝ) {x : ℝ} (h : 0 < f x) :
    profile f g a x ^ 3 = (f x ^ a)^2 * f x^(a-1) * g x^2 := by
  unfold profile
  rw [mul_pow,← rpow_mul_natCast (by positivity : 0 ≤ g x ^ 2 / f x),
    rpow_sub h,rpow_one]
  norm_num
  ring

def Varies (r : ℝ) (S : Set ℝ) (p : ℝ → ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, r*p x ≤ p y

structure Regular (f g : ℝ → ℝ) (a V C : ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x
  weight : ∀ x ∈ Icc (0:ℝ) 1, f x ^ a ≤ V
  bound : ∀ x ∈ Icc (0:ℝ) 1, profile f g a x ≤ C
  integ : IntervalIntegrable (profile f g a) volume 0 1

structure Pieces (f g : ℝ → ℝ) (a r : ℝ) (Z : Finset ℝ) : Prop where
  local_bounds : ∀ e : Cell, Inside e → (∀ z ∈ Z, e.2 ≤ z ∨ z ≤ e.1) →
    (∀ x ∈ Ioo e.1 e.2, HasDerivAt f (g x) x) ∧
    Varies r (Icc e.1 e.2) (fun x => (f x ^ a)^2) ∧
    Varies r (Icc e.1 e.2) (fun x => f x ^ (a-1)) ∧
    Varies r (Ioo e.1 e.2) (fun x => g x ^ 2)

theorem Regular.nn (h : Regular f g a V C) (x) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ profile f g a x := by
  have := h.pos x hx
  unfold profile
  positivity

theorem Regular.approx (h : Regular f g a V C) (ha : 0 ≤ a) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hp : Pieces f g a r Z) :
    Certificate Z (gap f (phi a)) (powerWeight f a)
      (fun x => r^2 * profile f g a x) V C := by
  have hs : Supports f (phi a) (psi a) := by
    intro x hx y hy
    have hx' := h.pos x hx
    have hy' := h.pos y hy
    simpa using curvature ha hx' hy' (k := 0) (fun z hz =>
      rpow_nonneg ((lt_min hx' hy').trans_le hz.1).le _)
  refine certificate h.cont ((phi_cont ha).comp h.cont) hs
    (fun x hx => ⟨rpow_pos_of_pos (h.pos x hx) _,h.weight x hx⟩)
    (h.integ.const_mul _) ?_ ?_
  · intro x hx
    exact ⟨mul_nonneg (sq_nonneg _) (h.nn _ hx),
      (mul_le_of_le_one_left (h.nn _ hx) (pow_le_one₀ hr hr')).trans (h.bound _ hx)⟩
  intro e he hz
  obtain ⟨hd,hv,hk,hg⟩ := hp.local_bounds e he hz
  have sub : Icc e.1 e.2 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc he.1 he.2.2
  obtain ⟨b,hb,havg⟩ := avg_attained h.cont he
  have hb' := Ioo_subset_Icc_self hb
  have hfb := h.pos b (sub hb')
  let k := r * f b^(a-1)
  let s := √(r * g b^2)
  have hsq : s^2 = r*g b^2 := sq_sqrt (by positivity)
  refine ⟨k,s,r*profile f g a b,by unfold k; positivity,?_,?_,?_,?_⟩
  · intro x hx
    rw [← havg]
    apply curvature ha (h.pos _ (sub hx)) hfb
    intro y hy
    obtain ⟨z,hz',rfl⟩ := intermediate_value_uIcc (a := x) (b := b)
      h.cont.continuousOn hy
    exact hk b hb' z (uIcc_subset_Icc hx hb' hz')
  · apply secants h.cont
    intro x hx
    exact ⟨g x,hd x hx,hsq.trans_le (hg b hb x hx)⟩
  · intro x hx
    have hx' := Ioo_subset_Icc_self hx
    have hf := h.pos _ (sub hx')
    have hle : (r*profile f g a x)^3 ≤ profile f g a b ^3 := by
      rw [mul_pow,profile_cube g a hf,profile_cube g a hfb]
      calc
        _ = (r*(f x^a)^2)*(r*f x^(a-1))*(r*g x^2) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul (hv _ hx' _ hb') (hk _ hx' _ hb')
          (by change 0 ≤ r*f x^(a-1); positivity) (sq_nonneg _)) (hg _ hx _ hb)
          (by change 0 ≤ r*g x^2; positivity) (by positivity)
    have hle' := (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp hle
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left hle' hr
  rw [mul_pow,profile_cube g a hfb,hsq]
  change _ ≤ (avg f e ^ a)^2 * k * _
  rw [← havg]
  unfold k
  nlinarith only [mul_le_mul_of_nonneg_right (hv b hb' b hb')
    (show 0 ≤ r^2*f b^(a-1)*g b^2 by positivity)]

end OracleCount.Penalised.Extreme.Fast.Bias
