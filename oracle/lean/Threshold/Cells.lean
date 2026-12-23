module

public import Threshold.QuietSum
import Mathlib.Tactic

/-! # Counting cells

The cells of an interval of times, seen as intervals of positions. A set of small measure contains
few cells, and few cells are close to a given finite set of points. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ} {lo hi l r h ρ t₀ : ℝ} {N : ℕ} {x : ℕ → ℝ}

theorem time_le (hD : Dens f g) (hhi : ∀ z, f z ≤ hi) {y z : ℝ} (hyz : y ≤ z) :
    prim f z - prim f y ≤ hi*(z-y) := by
  rw [prim_sub hD.cont]
  refine (intervalIntegral.integral_mono_on hyz (hD.cont.intervalIntegrable _ _)
    intervalIntegrable_const fun t _ => hhi t).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- The points x 0, …, x N of [l,r] cut the time into N cells of length h. -/
structure Cuts (f : ℝ → ℝ) (l r h : ℝ) (N : ℕ) (x : ℕ → ℝ) : Prop where
  mem : ∀ j ≤ N, x j ∈ Icc l r
  time : ∀ j ≤ N, prim f (x j) = prim f l + j*h

theorem exists_cuts (hD : Dens f g) (hlr : l ≤ r) (hh : 0 ≤ h)
    (hN : prim f l + N*h ≤ prim f r) : ∃ x, Cuts f l r h N x := by
  have key (j : ℕ) (hj : j ≤ N) : ∃ y ∈ Icc l r, prim f y = prim f l + j*h := by
    refine intermediate_value_Icc hlr (prim_cont hD.cont).continuousOn ⟨?_, ?_⟩
    · exact le_add_of_nonneg_right (by positivity)
    · refine le_trans ?_ hN
      gcongr
  choose! x h1 h2 using key
  exact ⟨x, h1, h2⟩

/-- The cell with index j in positions. -/
theorem Cuts.cell_iff (c : Cuts f l r h N x) (hD : Dens f g) (s : Spot f lo hi l r) {j : ℕ}
    (hj : j < N) (y : ℝ) : prim f y ∈ cell (prim f l) h j ↔ y ∈ Ioc (x j) (x (j+1)) := by
  rw [← prim_mem_Ioc hD (s.fpos (c.mem j hj.le)) (s.fpos (c.mem (j+1) hj)), c.time j hj.le,
    c.time (j+1) hj, cell]
  push_cast
  rw [show prim f l + (j+1)*h = prim f l + j*h + h by ring]

theorem Cuts.length (c : Cuts f l r h N x) (hD : Dens f g) (s : Spot f lo hi l r)
    (hhi : ∀ z, f z ≤ hi) (hh : 0 < h) {j : ℕ} (hj : j < N) :
    x j < x (j+1) ∧ h/hi ≤ x (j+1) - x j := by
  have h1 := c.time j hj.le
  have h2 := c.time (j+1) hj
  push_cast at h2
  have h3 : x j < x (j+1) := by
    rw [← hD.lt_iff' (s.fpos (c.mem j hj.le)), h1, h2]; linarith
  refine ⟨h3, ?_⟩
  rw [div_le_iff₀' s.hi_pos]
  have := time_le hD hhi h3.le
  linarith

/-- The cut points increase. -/
theorem Cuts.mono (c : Cuts f l r h N x) (hD : Dens f g) (s : Spot f lo hi l r) (hh : 0 < h)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : x i ≤ x j := by
  by_contra! hlt
  have h1 := (hD.lt_iff' (s.fpos (c.mem j hj))).mpr hlt
  rw [c.time j hj, c.time i (hij.trans hj)] at h1
  have : (i:ℝ)*h ≤ j*h := by gcongr
  linarith

/-- A set of measure m contains at most m/ρ cells. -/
theorem Cuts.card_le (c : Cuts f l r h N x) (hD : Dens f g) (s : Spot f lo hi l r)
    (hhi : ∀ z, f z ≤ hi) (hh : 0 < h) {E : Set ℝ} (hfin : volume E ≠ ⊤)
    {J : Finset ℕ} (hJ : ∀ j ∈ J, j < N ∧ Ioc (x j) (x (j+1)) ⊆ E) :
    (J.card:ℝ) ≤ volume.real E/(h/hi) := by
  have hρ : 0 < h/hi := div_pos hh s.hi_pos
  rw [le_div_iff₀ hρ]
  have hd : (J : Set ℕ).PairwiseDisjoint fun j : ℕ => Ioc (x j) (x (j+1)) := by
    have key {i j : ℕ} (hij : i < j) (hj : j < N) :
        Disjoint (Ioc (x i) (x (i+1))) (Ioc (x j) (x (j+1))) :=
      Set.disjoint_left.mpr fun z hz hz' =>
        (hz.2.trans (c.mono hD s hh hij hj.le)).not_gt hz'.1
    intro i hi j hj hij
    exact (lt_or_gt_of_ne hij).elim (fun h => key h (hJ j hj).1) fun h => (key h (hJ i hi).1).symm
  calc (J.card:ℝ)*(h/hi) = ∑ _j ∈ J, h/hi := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ J, volume.real (Ioc (x j) (x (j+1))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨h1, h2⟩ := c.length hD s hhi hh (hJ j hj).1
        rwa [Real.volume_real_Ioc_of_le h1.le]
    _ = volume.real (⋃ j ∈ J, Ioc (x j) (x (j+1))) :=
        (measureReal_biUnion_finset hd (fun j _ => measurableSet_Ioc)
          fun j _ => by simp).symm
    _ ≤ volume.real E := measureReal_mono (iUnion₂_subset fun j hj => (hJ j hj).2) hfin

/-- At most 3 |E| cells are close to one of the times in E. -/
theorem cells_near (E : Finset ℝ) (hh : 0 < h) (t₀ : ℝ) {J : Finset ℕ}
    (hJ : ∀ j ∈ J, ∃ e ∈ E, e ∈ Ioc (t₀+j*h-h) (t₀+j*h+2*h)) : J.card ≤ 3*E.card := by
  classical
  let S (a : ℝ) := J.filter fun j : ℕ => ∃ e ∈ E, e ∈ Ioc (a+j*h) (a+j*h+h)
  have hS (a : ℝ) : (S a).card ≤ E.card := by
    obtain ⟨h1, h2⟩ := cells_hit E hh a
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard (fun j hj => (Finset.mem_filter.mp hj).2) h1).trans h2
  have hsub : J ⊆ S (t₀-h) ∪ (S t₀ ∪ S (t₀+h)) := fun j hj => by
    obtain ⟨e, he, h1, h2⟩ := hJ j hj
    simp only [S, Finset.mem_union, Finset.mem_filter]
    rcases le_or_gt e (t₀+j*h) with h3 | h3
    · exact .inl ⟨hj, e, he, by linarith, by linarith⟩
    · rcases le_or_gt e (t₀+j*h+h) with h4 | h4
      · exact .inr (.inl ⟨hj, e, he, h3, h4⟩)
      · exact .inr (.inr ⟨hj, e, he, by linarith, by linarith⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (S (t₀-h)) (S t₀ ∪ S (t₀+h))
  have h3 := Finset.card_union_le (S t₀) (S (t₀+h))
  have := hS (t₀-h)
  have := hS t₀
  have := hS (t₀+h)
  omega

/-- The ends of finitely many intervals. -/
def endsOf (B : Finset (ℝ × ℝ)) : Finset ℝ := B.image Prod.fst ∪ B.image Prod.snd

theorem endsOf_card (B : Finset (ℝ × ℝ)) : (endsOf B).card ≤ 2*B.card := by
  have h1 : (B.image Prod.fst).card ≤ B.card := Finset.card_image_le
  have h2 : (B.image Prod.snd).card ≤ B.card := Finset.card_image_le
  have := Finset.card_union_le (B.image Prod.fst) (B.image Prod.snd)
  unfold endsOf; omega

theorem fst_endsOf {B : Finset (ℝ × ℝ)} {e : ℝ × ℝ} (he : e ∈ B) : e.1 ∈ endsOf B :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)

theorem snd_endsOf {B : Finset (ℝ × ℝ)} {e : ℝ × ℝ} (he : e ∈ B) : e.2 ∈ endsOf B :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)

end OracleCount.Threshold
