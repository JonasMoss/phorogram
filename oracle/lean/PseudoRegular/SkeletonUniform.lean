module

public import PseudoRegular.SkeletonFine
import Mathlib.Tactic

/-! # Simultaneous good skeletons at arbitrary time tuples -/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}


/-- Four lattice neighbours bracketing a time rounded down to x, when
the rounding error is at most one lattice interval. -/
def skeletonNeighbour (x r b : ℝ) (j : Fin 4) : ℝ :=
  b + ((⌊(x-b)/r⌋ : ℤ) - 1 + (j.val:ℝ)) * r

theorem skeletonNeighbour_le (x b : ℝ) {r : ℝ} (hr : 0 < r) (j : Fin 4) :
    |skeletonNeighbour x r b j - x| ≤ 2*r := by
  have hl := (le_div_iff₀ hr).mp (Int.floor_le ((x-b)/r))
  have hu := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one ((x-b)/r))
  unfold skeletonNeighbour
  fin_cases j <;> norm_num [abs_le] <;> constructor <;> linarith

theorem skeletonNeighbour_mem {x y r b : ℝ} {k : ℤ} (hr : 0 < r)
    (hxy : x ≤ y) (hy : y ≤ x+r) (hk : |b+k*r-y| ≤ r) :
    ∃ j : Fin 4, b+k*r = skeletonNeighbour x r b j := by
  let q := ⌊(x-b)/r⌋
  have hl : (q:ℝ)*r ≤ x-b := (le_div_iff₀ hr).mp (Int.floor_le _)
  have hu : x-b < ((q:ℝ)+1)*r := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)
  rw [abs_le] at hk
  have h1 : q-1 ≤ k := by
    have h : (q:ℝ)-1 ≤ (k:ℝ) := le_of_mul_le_mul_right (by linarith) hr
    exact_mod_cast h
  have h2 : k < q+3 := by
    have h : (k:ℝ) < (q:ℝ)+3 := lt_of_mul_lt_mul_right (by linarith) hr.le
    exact_mod_cast h
  let j : Fin 4 := ⟨(k-q+1).toNat,by omega⟩
  have he : k = q-1+(j.val:ℤ) := by dsimp [j]; omega
  have he' : (k:ℝ) = (q:ℝ)-1+(j.val:ℝ) := by exact_mod_cast he
  exact ⟨j, by rw [he']; rfl⟩

/-- For any finite number of coordinates and any fixed finite family of shifts,
almost surely every time tuple has a common level whose bracketing increments
are small. This holds in every sufficiently late block of levels, uniformly
over the tuples. -/
theorem skeleton_uniform (h : IsBrownianReal W P) (m : ℕ)
    {κ : Type*} [Fintype κ] (shift : κ → ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∀ x : Fin m → ℝ, (∀ j, x j ∈ Ico (0:ℝ) 1) →
      ∃ i : Fin n, ∀ j : Fin m, ∀ b : κ, ∀ k : ℤ,
        let y := shift b + k * skeletonScale n i.val ^ 2
        |y - x j| ≤ skeletonScale n i.val ^ 2 →
        |W y.toNNReal ω - W (x j).toNNReal ω| < D * skeletonScale n i.val := by
  let T := fun n : ℕ => Fin m → Fin (256^n)
  have hcard (n : ℕ) : (Fintype.card (T n):ℝ) ≤ ((256:ℝ)^m)^n := by
    simp [T,pow_right_comm]
  let a := fun (n : ℕ) (q : T n) (i : Fin n) (j : Fin m × κ × Fin 4) =>
    skeletonNeighbour (skeletonSite n (q j.1)) (skeletonScale n i.val ^ 2) (shift j.2.1) j.2.2
  let b := fun (n : ℕ) (q : T n) (_ : Fin n) (j : Fin m × κ × Fin 4) =>
    skeletonSite n (q j.1)
  have ha (n) (q : T n) (i : Fin n) (j) :
      |a n q i j - b n q i j| ≤ 2 * skeletonScale n i.val ^ 2 :=
    skeletonNeighbour_le _ _ (pow_pos (skeletonScale_pos _ _) _) _
  obtain ⟨D,hd,hs⟩ := skeleton_levels h.toIsPreBrownianReal (T := T)
    (by positivity) (by norm_num) hcard a b ha
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [hs,skeleton_rounding h] with ω hω hr
  filter_upwards [hω,hr] with n hn hrn x hx
  choose q hq using fun j => skeleton_floor n (hx j)
  obtain ⟨i,hi⟩ := hn q
  refine ⟨i,?_⟩
  intro j c k y hy
  obtain ⟨h1,h2⟩ := skeletonScale_bounds n i
  have h3 := (hq j).2.trans (add_le_add_right h2 _)
  obtain ⟨u,hu⟩ := skeletonNeighbour_mem (pow_pos (skeletonScale_pos _ _) _) (hq j).1 h3
    (k := k) (b := shift c) hy
  have h4 : |W y.toNNReal ω - W (skeletonSite n (q j)).toNNReal ω| <
      D * skeletonScale n i.val := by
    unfold y
    rw [hu]
    exact hi (j,c,u)
  have h5 := (hrn _ _ (hq j)).trans_le h1
  rw [abs_sub_comm] at h5
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h4 h5).trans_eq (by ring))

end OracleCount.PseudoRegular
