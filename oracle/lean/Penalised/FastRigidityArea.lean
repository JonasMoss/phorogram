module
public import Penalised.FastRigidityUniform
import Mathlib.Tactic

/-! A discrete primitive and the regular chain cross term. All identities hold on aligned points including the constant continuation beyond the horizon. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityArea
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalGrid RigidityRows RigidityUniform
open scoped Classical

variable {m : ℕ} (G : Grid m) (W : ℝ → ℝ) {x h : ℝ}

def area (x : ℝ) := G.step * ∑ i ∈ Finset.range ⌊x/G.step⌋₊, W (i*G.step)

theorem index (j : ℕ) : area G W (j*G.step) =
    G.step * ∑ i ∈ Finset.range j, W (i*G.step) := by
  rw [area,mul_div_cancel_right₀ _ G.pos.ne',Nat.floor_natCast]

theorem add (hx : aligned G x) (b : ℕ) :
    area G W (x+b*G.step) - area G W x =
      G.step * ∑ i ∈ Finset.range b, W (x+i*G.step) := by
  obtain ⟨a,rfl⟩ := hx
  rw [← add_mul,← Nat.cast_add,index,index,Finset.sum_range_add,← mul_sub,add_sub_cancel_left]
  simp only [Nat.cast_add,add_mul]

theorem shift (hx : aligned G x) (hu : aligned G 1) (j : ℕ) : aligned G (x+j) := by
  simpa using aligned_add G hx hu j

theorem rect (hx : aligned G x) (hu : aligned G 1) (n b : ℕ) :
    area G W (x+n+b*G.step) - area G W (x+n) -
      (area G W (x+b*G.step) - area G W x) =
      G.step * ∑ i ∈ Finset.range b, (W (x+i*G.step+n) - W (x+i*G.step)) := by
  rw [add G W (shift G hx hu n),add G W hx,← mul_sub,← Finset.sum_sub_distrib]
  simp only [add_right_comm x (n:ℝ)]

theorem regular (hx : aligned G x) (hu : aligned G 1) (n b : ℕ) (hb : (b:ℝ)*G.step = 1) :
    area G W (x+n) - area G W x =
      G.step * ∑ i ∈ Finset.range b, row W (x+i*G.step) n := by
  have ht := Finset.sum_range_sub (fun j => area G W (x+j)) n
  rw [Nat.cast_zero,add_zero] at ht
  rw [← ht]
  simp only [row]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_add,Nat.cast_one,← add_assoc,← hb,add G W (shift G hx hu j)]
  simp only [add_right_comm x (j:ℝ)]

def cross (x y : ℝ) :=
  2*(area G W y - area G W x) - (y-x)*(W x+W y)

def chain (x : ℝ) (n : ℕ) :=
  2*(area G W (x+n) - area G W x) - (row W x n + row W (x+1) n)

theorem telescope (x : ℝ) (n : ℕ) :
    row W (x+1) n - row W x n = W (x+n)-W x := by
  have he := Finset.sum_range_sub (fun i => W (x+i)) n
  simpa only [row,← Finset.sum_sub_distrib,Nat.cast_add,Nat.cast_zero,Nat.cast_one,add_zero,
    add_comm (1:ℝ),add_assoc] using he

theorem chain_add (x : ℝ) (i j : ℕ) :
    chain G W x (i+j) = chain G W x i + chain G W (x+i) j := by
  simp only [chain,row,Finset.sum_range_add,Nat.cast_add,← add_assoc,
    add_right_comm x (1:ℝ) (i:ℝ)]
  ring

theorem chain_one (x : ℝ) : chain G W x 1 = cross G W x (x+1) := by
  simp [chain,row,cross]

theorem chain_zero (x : ℝ) : chain G W x 0 = 0 := by simp [chain,row]

end OracleCount.Penalised.Extreme.Fast.RigidityArea
