module
public import Penalised.FastRigidityGaussian
import Mathlib.Tactic

/-! Variance of the sum of n equal increments at unit spacing. The pressure path is continued constantly beyond the grid endpoint. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityRows
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalGrid
open scoped Classical

variable {m : ℕ} (G : Grid m) {x h : ℝ} {n : ℕ}

def row (W : ℝ → ℝ) (x : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, W (x+i)

def hit (x h : ℝ) (j : Fin m) : ℝ :=
  if ((j.val:ℝ)+1)*G.step ∈ Ioc x (x+h) then 1 else 0

def coeff (x h : ℝ) (n : ℕ) (j : Fin m) :=
  √G.step * ∑ i ∈ Finset.range n, hit G (x+i) h j

theorem increment (x : ℝ) (hh : 0 ≤ h) (z : Vec m) :
    RefreshPrune.noise G z (x+h) - RefreshPrune.noise G z x =
      √G.step * ∑ j, hit G x h j * z j := by
  unfold RefreshPrune.noise
  rw [← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : ((j.val:ℝ)+1)*G.step ≤ x
  · simp [hit,e,e.trans (le_add_of_nonneg_right hh),not_lt.mpr e]
  simp [hit,e,lt_of_not_ge e]

theorem form (x : ℝ) (hh : 0 ≤ h) (n : ℕ) (z : Vec m) :
    row (RefreshPrune.noise G z) (x+h) n - row (RefreshPrune.noise G z) x n =
      RigidityGaussian.form (coeff G x h n) z := by
  rw [row,row,← Finset.sum_sub_distrib]
  simp_rw [show ∀ i : ℕ, x+h+i = x+i+h from fun _ => by ring,increment G _ hh,
    ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [RigidityGaussian.form,coeff,mul_assoc,Finset.sum_mul,Finset.mul_sum]

theorem size (hx : aligned G x) (hh : aligned G h) :
    G.step * (∑ j, hit G x h j) ≤ h := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hh
  unfold hit
  rw [Finset.sum_boole,mul_comm]
  apply mul_le_mul_of_nonneg_right _ G.pos.le
  apply Nat.cast_le.mpr
  conv_rhs => rw [show b = (Finset.Ico a (a+b)).card by simp]
  refine Finset.card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ e => Fin.ext e)
  intro j hj
  obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hj).2
  rw [mul_lt_mul_iff_left₀ G.pos,← Nat.cast_add_one,Nat.cast_lt] at h₁
  rw [← add_mul,mul_le_mul_iff_left₀ G.pos,← Nat.cast_add,← Nat.cast_add_one,Nat.cast_le] at h₂
  exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩

theorem once (x : ℝ) (hh : h ≤ 1) (n : ℕ) (j : Fin m) :
    (∑ i ∈ Finset.range n, hit G (x+i) h j)^2 = ∑ i ∈ Finset.range n, hit G (x+i) h j := by
  unfold hit
  rw [Finset.sum_boole]
  suffices ∀ k : ℕ, k ≤ 1 → (k:ℝ)^2 = k by
    apply this
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨h₃,h₄⟩ := (Finset.mem_filter.mp hb).2
    have he : a < b+1 := by exact_mod_cast (show (a:ℝ) < b+1 by linarith)
    have hf : b < a+1 := by exact_mod_cast (show (b:ℝ) < a+1 by linarith)
    omega
  intro k hk
  interval_cases k <;> norm_num

theorem variance (hu : aligned G 1) (hx : aligned G x) (hh : aligned G h)
    (hs : h ≤ 1) (n : ℕ) : ∑ j, coeff G x h n j ^ 2 ≤ n*h := by
  simp only [coeff,mul_pow,sq_sqrt G.pos.le,once G _ hs,← Finset.mul_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  have hd (i : ℕ) (_ : i ∈ Finset.range n) :=
    size G (x := x+i) (by simpa using aligned_add G hx hu i) hh
  simpa using Finset.sum_le_card_nsmul _ _ _ hd

end OracleCount.Penalised.Extreme.Fast.RigidityRows
