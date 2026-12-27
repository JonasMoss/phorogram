module
public import Penalised.FastCombEnergy
import Mathlib.Tactic

/-! Realization by standardized increments on the whole finite horizon. Between adjacent fine vertices the pressure path uses the left value. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombSignal
open Real Set CombTent CombMesh CombShape CombEnergy
open scoped Classical

variable {m q : ℕ} {d x y b w u : ℝ}

def signal (d : ℝ) (z : Fin m → ℝ) (u : ℝ) :=
  √d * ∑ i, if ((i.val:ℝ)+1)*d ≤ u then z i else 0

def pulse (m q : ℕ) (d x y b w : ℝ) :=
  signal d (coord (m:=m) q d x y b w)

structure Window (m q : ℕ) (d x y b : ℝ) : Prop extends Setup q d x y b where
  lo : 0 ≤ x
  hi : y ≤ m*d

theorem sample (h : Window m q d x y b) (w : ℝ) (hu : 0 ≤ u) :
    pulse m q d x y b w u = node (tent x y b w) q d (min m ⌊u/d⌋₊) := by
  have hv : 0 ≤ u/d := div_nonneg hu h.mesh.le
  have hr : (Finset.range m).filter (fun i : ℕ => ((i:ℝ)+1)*d ≤ u) =
      Finset.range (min m ⌊u/d⌋₊) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
    rw [← le_div_iff₀ h.mesh,← Nat.cast_add_one,← Nat.le_floor_iff hv]
    omega
  have hz : tent x y b w 0 = 0 := by
    by_contra hn
    linarith [(active hn).1,h.lo,h.toSetup.positive]
  unfold pulse signal coord
  rw [Fin.sum_univ_eq_sum_range (fun i => if ((i:ℝ)+1)*d ≤ u then
    √d*CombMesh.slope (tent x y b w) q d i else 0),← Finset.sum_filter,hr,Finset.mul_sum]
  simp_rw [← mul_assoc,Real.mul_self_sqrt h.mesh.le]
  simp_rw [← increment _ h.count h.mesh]
  rw [Finset.sum_range_sub,CombMesh.zero _ h.count h.mesh,hz,sub_zero]

theorem within (h : Window m q d x y b) (w : ℝ) (hu : 0 ≤ u) (hr : u ≤ m*d) :
    ∃ i : ℕ, u ∈ Icc ((i:ℝ)*d) (i*d+d) ∧
      pulse m q d x y b w u = node (tent x y b w) q d i := by
  have hv := div_nonneg hu h.mesh.le
  have h₁ := Nat.floor_le hv
  have h₂ := Nat.lt_floor_add_one (u/d)
  have h₃ : ⌊u/d⌋₊ ≤ m := Nat.cast_le (α := ℝ) |>.mp (h₁.trans ((div_le_iff₀ h.mesh).mpr hr))
  exact ⟨_,⟨(le_div_iff₀ h.mesh).mp h₁,by linarith [(div_lt_iff₀ h.mesh).mp h₂]⟩,
    by rw [sample h _ hu,min_eq_right h₃]⟩

theorem outside (h : Window m q d x y b) (w : ℝ) (hu : u ∉ Ioo x y) :
    pulse m q d x y b w u = 0 := by
  rcases lt_or_ge u 0 with h'|h'
  · have hh (i : Fin m) : ¬ ((i.val:ℝ)+1)*d ≤ u :=
      not_le.mpr (h'.trans (mul_pos (by positivity) h.mesh))
    simp [pulse,signal,hh]
  rcases le_total u (m*d) with he|he
  · obtain ⟨i,hi,hi'⟩ := within h w h' he
    rw [hi']
    exact Classical.byContradiction fun hn => hu (support h.toSetup hi hn).1
  rw [sample h w h',min_eq_left (Nat.le_floor ((le_div_iff₀ h.mesh).mpr he))]
  by_contra hn
  exact h.hi.not_gt (support h.toSetup (u := m*d)
    ⟨le_rfl,le_add_of_nonneg_right h.mesh.le⟩ hn).1.2

theorem peak_value (h : Window m q d x y b) (hu : u ∈ Icc (x+2) (y-2))
    (hw : phase w u ≤ b) : pulse m q d x y b w u = b := by
  obtain ⟨i,hi,hi'⟩ := within h w (by linarith [h.lo,hu.1] : 0 ≤ u) (by linarith [h.hi,hu.2])
  exact hi'.trans (plateau h.toSetup hi hu hw)

end OracleCount.Penalised.Extreme.Fast.CombSignal
