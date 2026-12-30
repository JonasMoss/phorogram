module
public import GridCounts.StableTollSweep
import Mathlib.Tactic

/-! # A measurable sum over all interval starts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At a tie take the infimum over zero-price optimizers. Almost surely
the same reference works at every price and length.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {L u β v : ℝ} {k i j m N : ℕ} {x y : ℕ → ℝ}
    {p : Path × Path}

theorem Route.measurable_tollSweep (hx : Route S 0 L x j)
    (hs : (S ∩ Icc 0 L).Finite) (K : ℕ) (v : ℝ) :
    Measurable fun W => tollSweep S W x j K v := by
  refine Finset.measurable_sum _ fun i hi => ?_
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (hx.site (mem_range.mp hi).le).2.1 (hx.site (min_le_right (i+K) j)).2.2))
  apply Measurable.sub
  · unfold pathCost
    exact Finset.measurable_sum _ fun _ _ => by unfold fee energy; fun_prop
  exact measurable_routeMinimum (F:=fun W : ℝ → ℝ => fee W id v) hf
    (fun _ _ _ _ _ => by unfold fee energy; fun_prop) _

theorem tollSweep.congr (he : ∀ n ≤ j, x n = y n) (K : ℕ) (v : ℝ) (W : ℝ → ℝ) :
    tollSweep S W x j K v = tollSweep S W y j K v := by
  refine sum_congr rfl fun i hi => ?_
  have hi' := (mem_range.mp hi).le
  let b := min (i+K) j
  have hb : b ≤ j := min_le_right ..
  have hib : i ≤ b := le_min (Nat.le_add_right ..) hi'
  have hc : pathCost (fee W id v) x i b = pathCost (fee W id v) y i b := by
    simpa only [Nat.add_sub_of_le hib] using pathCost_shift (fee W id v) (x:=x) (y:=y)
      (a:=i) (b:=i) (m:=b-i) (fun n hn => he _ (by omega))
  change tollLocal S W x i b v = tollLocal S W y i b v
  unfold tollLocal
  rw [hc,he i hi',he b hb]

def tollSweepValues (k : ℕ) (u β : ℝ) (N : ℕ) (p : Path × Path) : Set ℝ :=
  {z | ∃ x j, Route (latticeSites 0 u) 0 (u*k) x j ∧
    BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j ∧
    tollSweep (latticeSites 0 u) (linePath p) x j N (linePrice u β) = z}

def tollSweepValue (k : ℕ) (u β : ℝ) (N : ℕ) (p : Path × Path) :=
  sInf (tollSweepValues k u β N p)

theorem tollSweepValue_eq (hf : uniqueFirst (latticeSites 0 u) (fee (linePath p) id 0))
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j) (β : ℝ) (N : ℕ) :
    tollSweepValue k u β N p = tollSweep (latticeSites 0 u) (linePath p) x j N (linePrice u β) := by
  apply IsLeast.csInf_eq
  refine ⟨⟨x,j,hx,ox,rfl⟩,?_⟩
  rintro z ⟨y,m,hy,oy,rfl⟩
  obtain ⟨rfl,he⟩ := hf.route_eq hx hy ox oy
  exact (tollSweep.congr he N _ _).le

private theorem tollSweepValues_nonneg (hu : 0 < u) :
    ∀ z ∈ tollSweepValues k u β N p, 0 ≤ z := by
  rintro _ ⟨x,j,hx,_,rfl⟩
  exact hx.toll_sweep_nonneg (sampleSites_finite _ _ _ hu) _ _ _

theorem tollSweepValue_nonneg (hu : 0 < u) (k : ℕ) (β : ℝ) (N : ℕ) (p : Path × Path) :
    0 ≤ tollSweepValue k u β N p :=
  Real.sInf_nonneg (tollSweepValues_nonneg hu)

theorem measurable_tollSweepValue (hu : 0 < u) (k : ℕ) (β : ℝ) (N : ℕ) :
    Measurable (tollSweepValue k u β N) := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  have hn (p : Path × Path) : (tollSweepValues k u β N p).Nonempty := by
    obtain ⟨x,j,hx,_,he⟩ := mem_routeCosts.mp
      (segment_min hs ⟨0,by simp⟩ ⟨k,by simp⟩ (by positivity) (fee (linePath p) id 0)).1
    have ht : turnNear (latticeSites 0 u) 0 (u*k) 0 (linePath p) x j :=
      ⟨hx,he.trans_le (le_add_of_nonneg_right le_rfl)⟩
    exact ⟨_,x,j,hx,ht.toll_best hs,rfl⟩
  have hw : Measurable linePath := by unfold linePath; fun_prop
  apply measurable_of_Iio
  intro a
  let Q (p : Path × Path) (x : ℕ → ℝ) (j : ℕ) :=
    tollSweep (latticeSites 0 u) (linePath p) x j N (linePrice u β) < a
  have hm : MeasurableSet {p | ∃ x j, Route (latticeSites 0 u) 0 (u*k) x j ∧
      BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j ∧ Q p x j} := by
    refine measurableSet_optimal_route (W:=linePath) hs
      (fun a _ => (measurable_pi_apply a).comp hw) Q ?_ ?_
    · intro x j hx
      exact measurableSet_lt ((hx.measurable_tollSweep hs N (linePrice u β)).comp hw) measurable_const
    intro x y j _ _ he p h
    exact lt_of_eq_of_lt (tollSweep.congr he N _ _).symm h
  apply hm.congr
  ext p
  change (∃ x j, _ ∧ _ ∧ Q p x j) ↔ sInf (tollSweepValues k u β N p) < a
  rw [csInf_lt_iff ⟨0,tollSweepValues_nonneg hu⟩ (hn p)]
  constructor
  · rintro ⟨x,j,hx,ox,h⟩
    exact ⟨_,⟨x,j,hx,ox,rfl⟩,h⟩
  rintro ⟨_,⟨x,j,hx,ox,rfl⟩,h⟩
  exact ⟨x,j,hx,ox,h⟩



end OracleCount.GridCone
