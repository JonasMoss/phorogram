module
public import GridCounts.WindowAdjacent
public import GridCounts.ConeSampleTransport
import Mathlib.Tactic

/-! # Converting the fixed-window costs to natural units

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1). Lengths
and target heights gain a factor T, so derivatives are unchanged.
Cumulative mass gains T² and the integrated squared error gains T³.
-/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {g q M : ℝ → ℝ} {l r D T p : ℝ} {S : Set ℝ} {x : ℕ → ℝ} {n : ℕ}

def stepTarget (T l : ℝ) (g : ℝ → ℝ) (z : ℝ) := T*g (l+z/T)

def stepMass (T l : ℝ) (M : ℝ → ℝ) (z : ℝ) := T^2*M (l+z/T)

theorem BoundedSlope.step_target (hg : BoundedSlope l r D g) (ht : 0 < T) :
    BoundedSlope 0 (T*(r-l)) D (stepTarget T l g) := by
  have mem (z : ℝ) (hz : z ∈ Ioo 0 (T*(r-l))) : l+z/T ∈ Ioo l r :=
    ⟨lt_add_of_pos_right _ (div_pos hz.1 ht),by
      linarith only [(div_lt_iff₀ ht).mpr (show z < (r-l)*T by rw [mul_comm]; exact hz.2)]⟩
  have hd (z : ℝ) (hz : z ∈ Ioo 0 (T*(r-l))) :
      HasDerivAt (stepTarget T l g) (deriv g (l+z/T)) z := by
    have hf := (hg.diff.differentiableAt (isOpen_Ioo.mem_nhds (mem z hz))).hasDerivAt
    have he := ((hasDerivAt_id' z).div_const T).const_add l
    rw [show deriv g (l+z/T) = T*(deriv g (l+z/T)*(1/T)) by field_simp]
    exact (hf.comp z he).const_mul _
  refine ⟨hg.nonneg,(hg.cont.comp (f := fun z => l+z/T) (by fun_prop) ?_).const_mul _,
    fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,?_⟩
  · intro z hz
    exact ⟨le_add_of_nonneg_right (div_nonneg hz.1 ht.le),by
      linarith only [(div_le_iff₀ ht).mpr (show z ≤ (r-l)*T by rw [mul_comm]; exact hz.2)]⟩
  · intro z hz
    rw [(hd z hz).deriv]
    exact hg.bound _ (mem z hz)

theorem BoundedSlope.step_sub (hg : BoundedSlope l r D (g-q)) (ht : 0 < T) :
    BoundedSlope 0 (T*(r-l)) D (stepTarget T l g - stepTarget T l q) := by
  have h : stepTarget T l g - stepTarget T l q = stepTarget T l (g-q) := by
    ext z
    simp only [Pi.sub_apply,stepTarget,mul_sub]
  rw [h]
  exact hg.step_target ht

private theorem step_cost_aux (M g : ℝ → ℝ) (p l : ℝ) (ht : 0 < T) (x : ℕ → ℝ) (n : ℕ) :
    pathCost (histogramFee (stepMass T l M) (stepTarget T l g) (T^3*p)) x 0 n =
      T^3*pathCost (histogramFee M g p) (fun i => l+x i/T) 0 n := by
  have h := histogramFee_normalize M g p l (T^2) (by positivity : 0 < 1/T)
  have he (z : ℝ) : 1/T*z = z/T := by ring
  have h₁ : (T^2)^2*(1/T) = T^3 := by field_simp
  have h₂ : T^2*(1/T) = T := by field_simp
  simp only [he,h₁,h₂] at h
  rw [pathCost,pathCost,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h (x i) (x (i+1))

theorem step_path_cost (M g : ℝ → ℝ) (p l : ℝ) (ht : 0 < T) (x : ℕ → ℝ) (n : ℕ) :
    pathCost (histogramFee (stepMass T l M) (stepTarget T l g) (T^3*p))
      (fun i => T*(x i-l)) 0 n = T^3*pathCost (histogramFee M g p) x 0 n := by
  rw [step_cost_aux M g p l ht]
  simp only [mul_div_cancel_left₀ _ ht.ne',add_sub_cancel]

theorem BestPath.step_scale (hx : BestPath S (histogramFee M g p) x n) (l : ℝ) (ht : 0 < T) :
    BestPath ((fun z => l+z/T) ⁻¹' S) (histogramFee (stepMass T l M) (stepTarget T l g) (T^3*p))
      (fun i => T*(x i-l)) n := by
  have cancel (u : ℝ) : l + T*(u-l)/T = u := by rw [mul_div_cancel_left₀ _ ht.ne',add_sub_cancel]
  refine ⟨?_,fun i hi => mul_lt_mul_of_pos_left (sub_lt_sub_right (hx.inc i hi) _) ht,?_⟩
  · intro i hi
    change l + T*(x i-l)/T ∈ S
    rw [cancel]
    exact hx.mem i hi
  intro y m h0 hm hmem hinc
  have hy := hx.best (fun i => l+y i/T) m (by rw [h0,cancel]) (by rw [hm,cancel]) hmem
    (fun i hi => add_lt_add_right (div_lt_div_of_pos_right (hinc i hi) ht) _)
  rw [step_path_cost M g p l ht,step_cost_aux M g p l ht]
  exact mul_le_mul_of_nonneg_left hy (by positivity)

end OracleCount.GridCone
