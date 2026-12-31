module
public import GridCounts.ConeLocal
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Interval.Set.Nat
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! # Summing the closed-window count inequalities

For oracle/notes/ratio-one-general.md, §3, Corollary 3. Adjacent windows
may share a knot. Deleting the left endpoint from each window and the
first knot of the whole path costs at most one knot per window in total.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {ι : Type*} [Fintype ι]

def windowError (e : ι → ℝ) (b : ℝ) := (∑ i, e i) + Fintype.card ι + b

variable [LinearOrder ι] {L U : ι → ℝ} {S : Set ℝ} {F : ℝ → ℝ → ℝ}
  {x : ℕ → ℝ} {n : ℕ}

omit [Fintype ι] in
theorem window_disjoint_Ioc (hsep : ∀ i j, i < j → U i ≤ L j) :
    Pairwise (fun i j => Disjoint (Ioc (L i) (U i)) (Ioc (L j) (U j))) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact Ioc_disjoint_Ioc_of_le (hsep i j h)
  · exact (Ioc_disjoint_Ioc_of_le (hsep j i h)).symm

/-- The number of windows of natural length at least 2R that fit in [0,1]. -/
theorem window_card {T R : ℝ} (ht : 0 < T) (hr : 0 < R)
    (hsep : ∀ i j, i < j → U i ≤ L j) (hL : ∀ i, 0 ≤ L i) (hU : ∀ i, U i ≤ 1)
    (hw : ∀ i, 2*R ≤ T*(U i-L i)) :
    (Fintype.card ι : ℝ) ≤ T/(2*R) := by
  have hs : (⋃ i, Ioc (L i) (U i)) ⊆ Ioc (0:ℝ) 1 :=
    iUnion_subset fun i => Ioc_subset_Ioc (hL i) (hU i)
  have hm := measureReal_mono (μ := volume) hs
  rw [measureReal_iUnion_fintype (window_disjoint_Ioc hsep) (fun i => measurableSet_Ioc),
    Real.volume_real_Ioc_of_le zero_le_one,sub_zero] at hm
  rw [le_div_iff₀ (by positivity : 0 < 2*R)]
  calc
    _ = ∑ _i : ι, 2*R := by simp
    _ ≤ ∑ i, T*volume.real (Ioc (L i) (U i)) := by
      refine Finset.sum_le_sum fun i _ => (hw i).trans ?_
      rw [Real.volume_real_Ioc]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le
    _ ≤ T := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right ht.le hm

/-- Closed windows count at most the n right endpoints of bins
plus one exceptional knot per window. -/
theorem BestPath.closed_windows (hx : BestPath S F x n)
    (hsep : ∀ i j, i < j → U i ≤ L j) :
    (∑ i, (x '' Iic n ∩ Icc (L i) (U i)).ncard) ≤ n + Fintype.card ι := by
  let Y := x '' Ioc 0 n
  let Z (i : ι) := Y ∩ Ioc (L i) (U i)
  have fy : Y.Finite := (finite_Ioc _ _).image _
  have fz : ∀ i, (Z i).Finite := fun i => fy.inter_of_left _
  have hcell (i : ι) :
      (x '' Iic n ∩ Icc (L i) (U i)).ncard ≤ (Z i).ncard + 1 := by
    apply le_trans _ (ncard_insert_le (max (x 0) (L i)) _)
    refine ncard_le_ncard ?_ ((fz i).insert _)
    rintro _ ⟨⟨k,hk,rfl⟩,hl,hu⟩
    rcases (max_le (hx.ordered (Nat.zero_le k) hk) hl).eq_or_lt with he|hlt
    · exact Or.inl he.symm
    · obtain ⟨hk₀,hl'⟩ := max_lt_iff.mp hlt
      have hk' : 0 < k := Nat.pos_of_ne_zero fun h => hk₀.ne (congrArg x h.symm)
      exact Or.inr ⟨⟨k,⟨hk',hk⟩,rfl⟩,hl',hu⟩
  have hd : Pairwise (fun i j => Disjoint (Z i) (Z j)) := by
    intro i j hij
    exact (window_disjoint_Ioc hsep hij).mono inter_subset_right inter_subset_right
  have hsum : (∑ i, (Z i).ncard) ≤ n := by
    rw [← finsum_eq_sum_of_fintype,← ncard_iUnion_of_finite fz hd]
    refine (ncard_le_ncard (iUnion_subset fun _ => inter_subset_left) fy).trans ?_
    exact (ncard_image_le (finite_Ioc _ _)).trans (by simp)
  refine (Finset.sum_le_sum fun i _ => hcell i).trans ?_
  simpa [Finset.sum_add_distrib] using Nat.add_le_add_right hsum (Fintype.card ι)

omit [LinearOrder ι] in
/-- Every knot belongs either to at least one window or to the remainder. -/
theorem BestPath.windows_cover (hx : BestPath S F x n) (L U : ι → ℝ) :
    n + 1 ≤ (∑ i, (x '' Iic n ∩ Icc (L i) (U i)).ncard) +
      (x '' Iic n \ ⋃ i, Icc (L i) (U i)).ncard := by
  have hm : StrictMonoOn x (Iic n) := fun _ _ _ hj hij => hx.mono hij hj
  have h := ncard_inter_add_ncard_sdiff_eq_ncard (x '' Iic n)
    (⋃ i, Icc (L i) (U i)) ((finite_Iic _).image _)
  rw [hm.injOn.ncard_image,ncard_Iic_nat,inter_iUnion] at h
  exact h.ge.trans (Nat.add_le_add_right (ncard_iUnion_le_of_fintype _) _)

/-- The per-window lower and upper bounds can share the same charge
even in a tie. The uncovered knots require a separate bound b. -/
theorem BestPath.window_sum (hx : BestPath S F x n) {lo hi e : ι → ℝ} {b : ℝ}
    (hsep : ∀ i j, i < j → U i ≤ L j)
    (hloc : ∀ i, let X := x '' Iic n ∩ Icc (L i) (U i)
      lo i ≤ X.ncard + e i ∧ (X.ncard : ℝ) ≤ hi i + e i)
    (hrest : ((x '' Iic n \ ⋃ i, Icc (L i) (U i)).ncard : ℝ) ≤ b) :
    (∑ i, lo i) - windowError e b ≤ n ∧ (n : ℝ) ≤ (∑ i, hi i) + windowError e b := by
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hloc i).1
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hloc i).2
  rw [Finset.sum_add_distrib] at hl hu
  have hlo := (Nat.cast_le (α := ℝ)).mpr (hx.closed_windows hsep)
  have hup := (Nat.cast_le (α := ℝ)).mpr (hx.windows_cover L U)
  push_cast at hlo hup
  have hb := (Nat.cast_nonneg _).trans hrest
  unfold windowError
  constructor
  · linarith only [hl,hlo,hb]
  · linarith only [hu,hup,hrest,Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

end OracleCount.GridCone
