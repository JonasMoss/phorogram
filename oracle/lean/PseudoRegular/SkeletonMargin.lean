module

public import PseudoRegular.SkeletonUniform
import Mathlib.Tactic

/-! # Two nested lattices with interior margins -/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

open scoped Topology

def skeletonWidth (j : ℕ) := ((1/2:ℝ)^j)^2

theorem skeletonWidth_pos (j : ℕ) : 0 < skeletonWidth j := by
  unfold skeletonWidth
  positivity

theorem skeletonWidth_small : Tendsto skeletonWidth atTop (𝓝 0) := by
  unfold skeletonWidth
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).pow 2

def skeletonShift (b : Bool) : ℝ := if b then 1/3 else 0

def skeletonPoint (j : ℕ) (b : Bool) (k : ℤ) := skeletonShift b + k*skeletonWidth j

theorem skeletonPoint_succ (j : ℕ) (b : Bool) (k : ℤ) :
    skeletonPoint j b (k+1) = skeletonPoint j b k + skeletonWidth j := by
  simp only [skeletonPoint,Int.cast_add,Int.cast_one]; ring

theorem skeletonPoint_nested (j : ℕ) (b : Bool) (k : ℤ) :
    skeletonPoint j b k = skeletonPoint (j+1) b (4*k) := by
  simp [skeletonPoint,skeletonWidth,pow_succ]
  ring

private theorem four_mod_three (j : ℕ) : ∃ z : ℤ, (4:ℝ)^j = 3*z + 1 := by
  induction j with
  | zero => exact ⟨0,by norm_num⟩
  | succ j ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨4*z+1,?_⟩
    rw [pow_succ,h]
    push_cast
    ring

theorem skeleton_separated (j : ℕ) (k l : ℤ) :
    skeletonWidth j / 3 ≤ |skeletonPoint j true k - skeletonPoint j false l| := by
  obtain ⟨z,hz⟩ := four_mod_three j
  let w := skeletonWidth j
  have hp : 0 < w := skeletonWidth_pos j
  have hw : w * 4^j = 1 := by
    unfold w skeletonWidth
    rw [pow_right_comm,← mul_pow]; norm_num
  have he : skeletonPoint j true k - skeletonPoint j false l =
      w/3 * (3 * (↑(z+k-l : ℤ):ℝ) + 1) := by
    rw [hz] at hw
    simp only [skeletonPoint,skeletonShift,ite_true,Bool.false_eq_true,ite_false,
      Int.cast_sub,Int.cast_add]
    unfold w at *
    linarith
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < w/3)]
  apply le_mul_of_one_le_right (by exact (div_pos hp (by norm_num)).le)
  have ho : (1:ℤ) ≤ |3 * (z+k-l) + 1| := by
    rw [le_abs]
    omega
  exact_mod_cast ho

/-- A shift works with a margin of one sixth of the mesh, which leaves
room for small movements of the parameter vector. -/
theorem skeleton_margin (j : ℕ) (x : ℝ) :
    ∃ b : Bool, ∃ k : ℤ, skeletonPoint j b k + skeletonWidth j/6 ≤ x ∧
      x ≤ skeletonPoint j b (k+1) - skeletonWidth j/6 := by
  have hshift : ∃ b : Bool, ∀ k : ℤ, skeletonWidth j / 6 ≤ |skeletonPoint j b k - x| := by
    by_contra! hn
    obtain ⟨k,hk⟩ := hn true
    obtain ⟨l,hl⟩ := hn false
    rw [abs_sub_comm] at hl
    linarith [skeleton_separated j k l,
      abs_sub_le (skeletonPoint j true k) x (skeletonPoint j false l)]
  obtain ⟨b,hb⟩ := hshift
  have hw := skeletonWidth_pos j
  let k := ⌊(x-skeletonShift b) / skeletonWidth j⌋
  have h1 : skeletonPoint j b k ≤ x := by
    unfold skeletonPoint
    have := (le_div_iff₀ hw).mp (Int.floor_le ((x-skeletonShift b)/skeletonWidth j))
    unfold k
    linarith
  have h2 : x ≤ skeletonPoint j b (k+1) := by
    simp only [skeletonPoint,Int.cast_add, Int.cast_one]
    have := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one ((x-skeletonShift b)/skeletonWidth j))
    unfold k
    linarith
  have h3 := hb k
  have h4 := hb (k+1)
  rw [abs_of_nonpos (sub_nonpos.mpr h1)] at h3
  rw [abs_of_nonneg (sub_nonneg.mpr h2)] at h4
  exact ⟨b,k,by linarith,by linarith⟩

variable {ι : Type*}

/-- A collection of bracketing cells, one per time coordinate. -/
def GoodSkeleton (w : ℝ → ℝ) (D : ℝ) (x : ι → ℝ) (b : ι → Bool) (j : ℕ) : Prop :=
  ∃ k : ι → ℤ, ∀ i,
    let l := skeletonPoint j (b i) (k i)
    let r := skeletonPoint j (b i) (k i + 1)
    l + skeletonWidth j/6 ≤ x i ∧ x i ≤ r - skeletonWidth j/6 ∧
    |w l - w (x i)| < D * Real.sqrt (skeletonWidth j) ∧
    |w r - w (x i)| < D * Real.sqrt (skeletonWidth j)

/-- The shift vector repeats at arbitrarily fine scales. The same event
works simultaneously for every possible tuple of interior times. -/
theorem recurrent_skeleton (h : IsBrownianReal W P) (ι : Type*) [Fintype ι] :
    ∃ D : ℝ, 0 < D ∧ ∀ᵐ ω ∂P, ∀ x : ι → ℝ, (∀ i, x i ∈ Ico (0:ℝ) 1) →
      ∃ b : ι → Bool, ∃ᶠ j in atTop, GoodSkeleton (fun s => W s.toNNReal ω) D x b j := by
  let e := Fintype.equivFin ι
  obtain ⟨D,hd,hw⟩ := skeleton_uniform h (Fintype.card ι) skeletonShift
  refine ⟨D,hd,?_⟩
  filter_upwards [hw] with ω hω x hx
  refine frequently_exists.mp (frequently_atTop.mpr ?_)
  intro N
  obtain ⟨n,hn,hN⟩ := (hω.and (eventually_ge_atTop N)).exists
  obtain ⟨i,hi⟩ := hn (x ∘ e.symm) (fun _ => hx _)
  let j := n+i.val
  choose b k hk using fun z => skeleton_margin j (x z)
  refine ⟨j,hN.trans (Nat.le_add_right _ _),b,k,?_⟩
  intro z
  obtain ⟨h1,h2⟩ := hk z
  have hw := skeletonWidth_pos j
  have he := skeletonPoint_succ j (b z) (k z)
  have hm (l : ℤ) (hl : |skeletonPoint j (b z) l - x z| ≤ skeletonWidth j) :
      |W (skeletonPoint j (b z) l).toNNReal ω - W (x z).toNNReal ω| <
        D * Real.sqrt (skeletonWidth j) := by
    have hr : Real.sqrt (skeletonWidth j) = skeletonScale n i.val :=
      Real.sqrt_sq (skeletonScale_pos n i.val).le
    rw [hr]
    have hv := hi (e z) (b z) l
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at hv
    exact hv hl
  exact ⟨h1,h2,hm _ (by rw [abs_le]; constructor <;> linarith),
    hm _ (by rw [abs_le]; constructor <;> linarith)⟩

end OracleCount.PseudoRegular
