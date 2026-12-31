module

public import MenuSharp.FarPath
public import PhiFinite.LevelDefs
public import PhiFinite.CellsSpread
public import PhiFinite.WedgeMove
import Mathlib.Tactic

/-! # The far event at the highest point of a window

The coarse walk is under a wedge outside of its window (`Under`), which concerns the even points. So
the walk on double cells is used. If the fine path comes close to the top of the window at a place q
that is D fine steps away, then the far event holds at the top (`far_window`). -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

variable {k a N τ q L J₁ n D : ℕ} {f : ℕ → ℝ} {δ K w T A : ℝ}

/-- The fine path in units of a coarse step. -/
def fineX (k : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ := (√k)⁻¹ * MeshExcess.psum f x

theorem fineX_coarse (k : ℕ) (f : ℕ → ℝ) (c : ℕ) :
    fineX k f (k*c) = MeshExcess.psum (groupSum k f) c := (psum_group k f c).symm

theorem fineX_double (k : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    lin (2*k) (MeshExcess.psum (groupSum (2*k) f)) x + noise (2*k) f x = (√2)⁻¹ * fineX k f x := by
  rw [← fine_eq, fineX, ← mul_assoc, ← mul_inv, ← Real.sqrt_mul (by norm_num)]
  push_cast; rfl

theorem double_coarse (k : ℕ) (f : ℕ → ℝ) (c : ℕ) :
    MeshExcess.psum (groupSum (2*k) f) c = (√2)⁻¹ * MeshExcess.psum (groupSum k f) (2*c) := by
  rw [psum_group, psum_group, ← mul_assoc, ← mul_inv, ← Real.sqrt_mul (by norm_num)]
  push_cast
  congr 2; ring

/-- The wedge at the top of the window. -/
theorem wedge_top {g : ℕ → ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hU : Under δ K w a N g)
    (h1 : a ≤ τ) (h2 : τ < a + N) (htop : MeshExcess.psum g τ - MeshExcess.psum g a = high a N g)
    {s D : ℕ} (hs : Even s) (h3 : τ ≤ s + D) (h4 : s ≤ τ + D) (hD : δ*D ≤ w) :
    MeshExcess.psum g s - MeshExcess.psum g τ ≤ K*(1+√δ*D) := by
  have h0 : 0 ≤ K*(1+√δ*D) := by positivity
  rcases Nat.lt_or_ge s a with h5 | h5
  · have h6 : (a:ℝ) - s ≤ D := by
      have : (a:ℝ) ≤ s + D := by exact_mod_cast (by omega : a ≤ s + D)
      linarith
    have h7 := ((hU.2 s hs).1 h5.le) ((mul_le_mul_of_nonneg_left h6 hδ.le).trans hD)
    have h8 : K*(1+√δ*((a:ℝ)-s)) ≤ K*(1+√δ*D) := by gcongr
    linarith
  rcases Nat.lt_or_ge s (a+N) with h6 | h6
  · have := rise_le_high (g := g) h5 h6
    linarith
  · have h7 : (s:ℝ) - (a+N:ℕ) ≤ D := by
      have : (s:ℝ) ≤ (a+N:ℕ) + D := by exact_mod_cast (by omega : s ≤ a+N+D)
      linarith
    have h8 := ((hU.2 s hs).2 h6) ((mul_le_mul_of_nonneg_left h7 hδ.le).trans hD)
    have h9 : K*(1+√δ*((s:ℝ)-(a+N:ℕ))) ≤ K*(1+√δ*D) := by gcongr
    linarith

/-- **The far event at the top of the window.** -/
theorem far_window (hk : 0 < k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK : 0 ≤ K) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hU : Under δ K w a N (groupSum k f)) (h1 : a ≤ τ) (h2 : τ < a + N)
    (htop : MeshExcess.psum (groupSum k f) τ - MeshExcess.psum (groupSum k f) a =
      high a N (groupSum k f)) (hL : δ*(2*L+2) ≤ w) (hLτ : 2*L ≤ τ) (hnL : n ≤ L) (hJ : 1 ≤ J₁)
    (hD : k*τ = q + D ∨ q = k*τ + D) (hD1 : k*(2*J₁+6) ≤ D) (hD2 : D + 4*k ≤ 2*k*n)
    (hV : fineX k f (k*τ) - fineX k f q ≤ T + A*(D/k)) :
    FarEv (3*K) (T+4*A) (2*K*√δ+2*A) (2*K*√δ) (2*k) L J₁ n (τ/2) (k*τ)
      (groupSum (2*k) f) (noise (2*k) f) := by
  have hh : 0 < 2*k := by omega
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hte : (k*τ)/(2*k) = τ/2 := by rw [mul_comm 2 k, Nat.mul_div_mul_left _ _ hk]
  have r2 : 0 < (√2)⁻¹ := by positivity
  have r2' : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  have hd1 : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
  have hd0 := Real.sqrt_nonneg δ
  -- the wedge
  have we {c D' : ℕ} (h3 : τ ≤ 2*c + D') (h4 : 2*c ≤ τ + D') (h5 : D' ≤ 2*L+2) :
      MeshExcess.psum (groupSum (2*k) f) c - (lin (2*k) (MeshExcess.psum (groupSum (2*k) f)) (k*τ) +
        noise (2*k) f (k*τ)) ≤ K*(1+√δ*D') := by
    rw [fineX_double, double_coarse, fineX_coarse, ← mul_sub]
    have h6 : δ*D' ≤ w := by
      refine le_trans ?_ hL
      have : (D':ℝ) ≤ 2*L+2 := by exact_mod_cast h5
      gcongr
    have h7 := wedge_top hδ hK hU h1 h2 htop (even_two_mul c) h3 h4 h6
    have h8 : 0 ≤ K*(1+√δ*D') := by positivity
    calc _ ≤ (√2)⁻¹*(K*(1+√δ*D')) := by gcongr
      _ ≤ 1*(K*(1+√δ*D')) := by gcongr
      _ = _ := one_mul _
  -- the distance in double cells
  obtain ⟨i, hq, hi, hin, hiD⟩ : ∃ i, (τ/2 = q/(2*k) + i ∨ q/(2*k) = τ/2 + i) ∧ J₁+1 ≤ i ∧ i ≤ n ∧
      D ≤ 2*k*(i+1) := by
    have q1 := Nat.div_add_mod q (2*k)
    have q2 := Nat.mod_lt q hh
    have t1 := Nat.div_add_mod (k*τ) (2*k)
    have t2 := Nat.mod_lt (k*τ) hh
    rw [hte] at t1
    set c := q/(2*k)
    set e := τ/2
    have e1 : k*(2*J₁+6) = 2*k*(J₁+3) := by ring
    rw [e1] at hD1
    have e2 : 4*k = 2*k*2 := by ring
    rw [e2] at hD2
    generalize 2*k = b at *
    have low {i : ℕ} (h3 : D ≤ b*(i+1)) : J₁+1 ≤ i := by
      by_contra h4
      have h5 : b*(i+1) ≤ b*(J₁+1) := Nat.mul_le_mul_left _ (by omega)
      have h6 : b*(J₁+3) = b*(J₁+1) + b*2 := by ring
      omega
    have upp {i : ℕ} (h3 : b*i ≤ D + b) : i ≤ n := by
      by_contra h4
      have h5 : b*(n+1) ≤ b*i := Nat.mul_le_mul_left _ (by omega)
      have h6 : b*(n+1) = b*n + b := by ring
      omega
    have hbig : b*3 ≤ D := (Nat.mul_le_mul_left _ (by omega)).trans hD1
    rcases hD with h3 | h3
    · have hce : c ≤ e := by
        by_contra h4
        have : b*(e+1) ≤ b*c := Nat.mul_le_mul_left _ (by omega)
        rw [mul_add] at this; omega
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hce
      have h5 : b*e = b*c + b*i := by rw [hi]; ring
      have h6 : b*(i+1) = b*i + b := by ring
      refine ⟨i, Or.inl hi, low (by omega), upp (by omega), by omega⟩
    · have hce : e ≤ c := by
        by_contra h4
        have : b*(c+1) ≤ b*e := Nat.mul_le_mul_left _ (by omega)
        rw [mul_add] at this; omega
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hce
      have h5 : b*c = b*e + b*i := by rw [hi]; ring
      have h6 : b*(i+1) = b*i + b := by ring
      refine ⟨i, Or.inr hi, low (by omega), upp (by omega), by omega⟩
  have hV' : lin (2*k) (MeshExcess.psum (groupSum (2*k) f)) (k*τ) + noise (2*k) f (k*τ) -
      (lin (2*k) (MeshExcess.psum (groupSum (2*k) f)) q + noise (2*k) f q) ≤ (T+2*A) + 2*A*i := by
    rw [fineX_double, fineX_double, ← mul_sub]
    have h3 : (D:ℝ)/k ≤ 2*(i+1) := by
      rw [div_le_iff₀ hk0]
      have : (D:ℝ) ≤ 2*k*(i+1) := by exact_mod_cast hiD
      linarith
    have h4 : T + A*(D/k) ≤ (T+2*A) + 2*A*i := by nlinarith [mul_le_mul_of_nonneg_left h3 hA]
    calc _ ≤ (√2)⁻¹*((T+2*A) + 2*A*i) := by gcongr; exact hV.trans h4
      _ ≤ 1*((T+2*A) + 2*A*i) := by gcongr
      _ = _ := one_mul _
  have := far_of_wedge (y₀ := 3*K) (μ := 2*K*√δ) (L := L) (n := n) hh hte
    (by positivity : 0 ≤ 3*K) (by positivity : 0 ≤ 2*A)
    (by omega) hJ (by omega)
    (fun j h3 h4 => (we (c := τ/2-j) (D' := 2*j+1) (by omega) (by omega) (by omega)).trans (by
      push_cast; nlinarith [mul_nonneg hK (sub_nonneg.2 hd1)]))
    (fun j h3 h4 => (we (c := τ/2+1+j) (D' := 2*j+2) (by omega) (by omega) (by omega)).trans (by
      push_cast; nlinarith [mul_nonneg hK (sub_nonneg.2 hd1)])) hq hi hin hV'
  rw [show T+4*A = T+2*A+2*A by ring]
  exact this

end OracleCount.MenuSharp
