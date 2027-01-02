module
public import Penalised.FastCombSignal
import Mathlib.Tactic

/-! Choose the negative unit direction in the coarse subspace. The score gain survives normalization by the Euclidean norm. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombUnit
open Real Set CombTent CombMesh CombShape CombEnergy CombSignal
open scoped Classical

variable {m q : ℕ} {d x y b w t : ℝ}

def length (m q : ℕ) (d x y b w : ℝ) :=
  √(∑ i : Fin m, (coord q d x y b w i)^2)

def direction (q : ℕ) (d x y b w : ℝ) (i : Fin m) :=
  -(coord q d x y b w i / length m q d x y b w)

def rate (m q : ℕ) (d x y b w t : ℝ) := t*b / length m q d x y b w

theorem length_pos (h : Window m q d x y b) (w : ℝ) : 0 < length m q d x y b w := by
  let f := coord (m:=m) q d x y b w
  have he : ∃ i, f i ≠ 0 := by
    by_contra! h₀
    obtain ⟨u,hu,hw⟩ := center h.toSetup w
    have hp := peak_value h hu hw
    change signal d f u = b at hp
    simp [signal,h₀] at hp
    exact h.toSetup.positive.ne hp
  obtain ⟨i,hi⟩ := he
  exact sqrt_pos.mpr ((sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (f := fun i => f i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)))

theorem length_sq (m q : ℕ) (d x y b w : ℝ) :
    length m q d x y b w ^ 2 = ∑ i : Fin m, (coord q d x y b w i)^2 :=
  sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem unit (h : Window m q d x y b) (w : ℝ) :
    ∑ i : Fin m, direction q d x y b w i ^ 2 = 1 := by
  simp only [direction,neg_sq,div_pow,← Finset.sum_div]
  rw [← length_sq,div_self (pow_ne_zero 2 (length_pos h w).ne')]

theorem coarse {i j : Fin m} (he : i.val/q = j.val/q) :
    direction q d x y b w i = direction q d x y b w j := by
  unfold direction coord
  rw [CombMesh.constant _ he]

theorem downward (m q : ℕ) (d x y b w u : ℝ) :
    signal d (direction (m:=m) q d x y b w) u = -pulse m q d x y b w u / length m q d x y b w := by
  unfold pulse signal direction
  rw [neg_div,mul_div_assoc,← mul_neg,Finset.sum_div,← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by split <;> simp

theorem gain (h : Window m q d x y b) (w : ℝ) (ht : 0 < t) :
    0 < rate m q d x y b w t ∧
    |t| * √((y-x)*b) ≤ ((y-x-8)*rate m q d x y b w t) * (√18 * ((y-x)/(y-x-8))) := by
  have hl := length_pos h w
  have hb := h.toSetup.positive
  have hr : 0 < y-x-8 := by linarith [h.long]
  have hu : 0 < y-x := by linarith
  have he : length m q d x y b w ≤ √18 * √((y-x)*b) := by
    rw [← sqrt_mul (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by rw [length_sq]; linarith only [energy h.toSetup m w])
  unfold rate
  refine ⟨by positivity,?_⟩
  rw [abs_of_pos ht]
  field_simp
  have h₁ := mul_le_mul_of_nonneg_left he (sqrt_nonneg ((y-x)*b))
  have h₂ := sq_sqrt (by positivity : 0 ≤ (y-x)*b)
  nlinarith only [h₁,congrArg (fun a => √18*a) h₂]


theorem normalized (h : Window m q d x y b) (w : ℝ) (ht : 0 < t) (hr : 16 ≤ y-x) :
    |t| * √((y-x)*b) ≤ ((y-x-8)*rate m q d x y b w t)*10 := by
  obtain ⟨hp,hs⟩ := gain h w ht
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) hp.le))
  have h₁ : √18 ≤ 5 := Real.sqrt_le_iff.mpr (by norm_num)
  have h₂ : 0 < y-x-8 := by linarith
  have h₃ : (y-x)/(y-x-8) ≤ 2 := (div_le_iff₀ h₂).mpr (by linarith)
  exact (mul_le_mul h₁ h₃ (div_nonneg (by linarith) h₂.le) (by norm_num)).trans (by norm_num)

theorem localized (h : Window m q d x y b) {i : Fin m}
    (h₀ : direction q d x y b w i ≠ 0) :
    (i.val:ℝ)*d ∈ Ioo x y ∧ phase w (i.val*d) ≤ 4*b := by
  exact charged h.toSetup (fun he => h₀ (by simp [direction,coord,he]))


/-- Every fine bridge has zero sum on each coarse cell. The final cell may be partial. -/
def Bridge (q : ℕ) (z : Fin m → ℝ) :=
  ∀ j : ℕ, ∑ i : Fin m with i.val/q = j, z i = 0

theorem orthogonal {z : Fin m → ℝ} (hz : Bridge q z) :
    ∑ i, direction q d x y b w i * z i = 0 := by
  let group := fun i : Fin m => i.val/q
  have hm : ∀ i ∈ Finset.univ, group i ∈ Finset.range m :=
    fun i _ => Finset.mem_range.mpr ((Nat.div_le_self _ _).trans_lt i.isLt)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hh : (Finset.univ.filter fun i => group i = j).Nonempty
  · obtain ⟨k,hk⟩ := hh
    have he : ∑ i : Fin m with group i = j, direction q d x y b w k * z i = 0 := by
      rw [← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (hz j)
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro i hi
    rw [coarse (i := i) (j := k)
      (((Finset.mem_filter.mp hi).2).trans (Finset.mem_filter.mp hk).2.symm)]
  rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty]

end OracleCount.Penalised.Extreme.Fast.CombUnit
