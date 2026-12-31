module
public import GridCounts.StableTollPeakTest
public import GridCounts.StableTollGain
import Mathlib.Tactic

/-! # Cumulative savings along a zero-price optimum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Truncate the index at the last knot. On ties take the infimum over
zero-price optima. The same full-measure event works for all prices.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {L u β v : ℝ} {k i j m N : ℕ} {x y : ℕ → ℝ}
    {F : ℝ → ℝ → ℝ} {p : Path × Path}

theorem Route.toll_gain_nonneg (hx : Route S 0 L x j) (hs : (S ∩ Icc 0 L).Finite)
    (hi : i ≤ j) (F : ℝ → ℝ → ℝ) : 0 ≤ tollGain S 0 x F i := by
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (le_refl 0) (hx.site hi).2.2))
  have ht : Route S 0 (x i) x i :=
    ⟨hx.left,rfl,fun n hn => hx.mem n (hn.trans hi),fun n hn => hx.inc n (hn.trans_le hi)⟩
  exact sub_nonneg.mpr ((ht.minimum (P:=fun _ _ => True) trivial hf F).2
    (mem_routeCosts.mpr ⟨x,i,ht,trivial,rfl⟩))

private theorem toll_gain_congr (he : ∀ n ≤ j, x n = y n) (hi : i ≤ j) (F : ℝ → ℝ → ℝ) :
    tollGain S 0 x F i = tollGain S 0 y F i := by
  unfold tollGain
  rw [he i hi]
  congr 1
  simpa using pathCost_shift F (x:=x) (y:=y) (a:=0) (b:=0) (m:=i)
    (fun n hn => by simpa using he n (hn.trans hi))

def tollAreaValues (k : ℕ) (u β : ℝ) (N : ℕ) (p : Path × Path) : Set ℝ :=
  {z | ∃ x j, Route (latticeSites 0 u) 0 (u*k) x j ∧
    BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j ∧
    (∑ f ∈ range (N+1), tollGain (latticeSites 0 u) 0 x
      (fee (linePath p) id (linePrice u β)) (min f j)) = z}

/-- Sum the signed-price savings at the first N+1 reference knots,
repeating the terminal savings if the path ends earlier. -/
def tollArea (k : ℕ) (u β : ℝ) (N : ℕ) (p : Path × Path) : ℝ :=
  sInf (tollAreaValues k u β N p)

theorem tollArea_eq (hf : uniqueFirst (latticeSites 0 u) (fee (linePath p) id 0))
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j) (β : ℝ) (N : ℕ) :
    tollArea k u β N p = ∑ f ∈ range (N+1), tollGain (latticeSites 0 u) 0 x
      (fee (linePath p) id (linePrice u β)) (min f j) := by
  apply IsLeast.csInf_eq
  refine ⟨⟨x,j,hx,ox,rfl⟩,?_⟩
  rintro z ⟨y,m,hy,oy,rfl⟩
  obtain ⟨rfl,he⟩ := hf.route_eq hx hy ox oy
  exact le_of_eq (sum_congr rfl fun _ _ => toll_gain_congr he (min_le_right ..) _)

theorem tollArea_eq_ae (u : ℝ) (k : ℕ) :
    ∀ᵐ p ∂lineLaw, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
      BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j → ∀ β : ℝ, ∀ N : ℕ,
      tollArea k u β N p = ∑ f ∈ range (N+1), tollGain (latticeSites 0 u) 0 x
        (fee (linePath p) id (linePrice u β)) (min f j) := by
  have hc : (latticeSites 0 u).Countable := Set.countable_range _
  filter_upwards [uniqueFirst_ae hc 0] with p hf x j hx ox
  exact tollArea_eq hf hx ox

private theorem tollAreaValues_nonneg (hu : 0 < u) :
    ∀ z ∈ tollAreaValues k u β N p, 0 ≤ z := by
  rintro _ ⟨x,j,hx,_,rfl⟩
  exact sum_nonneg fun _ _ => hx.toll_gain_nonneg (sampleSites_finite _ _ _ hu)
    (min_le_right ..) _

theorem tollArea_nonneg (hu : 0 < u) (k : ℕ) (β : ℝ) (N : ℕ) (p : Path × Path) :
    0 ≤ tollArea k u β N p :=
  Real.sInf_nonneg (tollAreaValues_nonneg hu)

theorem measurable_tollArea (hu : 0 < u) (k : ℕ) (β : ℝ) (N : ℕ) :
    Measurable (tollArea k u β N) := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  have hn (p : Path × Path) : (tollAreaValues k u β N p).Nonempty := by
    obtain ⟨x,j,hx,_,he⟩ := mem_routeCosts.mp
      (segment_min hs ⟨0,by simp⟩ ⟨k,by simp⟩ (by positivity) (fee (linePath p) id 0)).1
    have ht : turnNear (latticeSites 0 u) 0 (u*k) 0 (linePath p) x j :=
      ⟨hx,he.trans_le (le_add_of_nonneg_right le_rfl)⟩
    exact ⟨_,x,j,hx,ht.toll_best hs,rfl⟩
  have hw : Measurable linePath := by unfold linePath; fun_prop
  apply measurable_of_Iio
  intro a
  let Q (p : Path × Path) (x : ℕ → ℝ) (j : ℕ) :=
    (∑ f ∈ range (N+1), tollGain (latticeSites 0 u) 0 x
      (fee (linePath p) id (linePrice u β)) (min f j)) < a
  have hm : MeasurableSet {p | ∃ x j, Route (latticeSites 0 u) 0 (u*k) x j ∧
      BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j ∧ Q p x j} := by
    refine measurableSet_optimal_route (W:=linePath) hs
      (fun a _ => (measurable_pi_apply a).comp hw) Q ?_ ?_
    · intro x j hx
      exact measurableSet_lt (Finset.measurable_sum _ fun f _ =>
        (hx.measurable_toll_gain hs (min_le_right f j) (linePrice u β)).comp hw) measurable_const
    intro x y j _ _ he p h
    exact lt_of_eq_of_lt (sum_congr rfl fun f _ =>
      (toll_gain_congr he (min_le_right f j) _).symm) h
  apply hm.congr
  ext p
  change (∃ x j, _ ∧ _ ∧ Q p x j) ↔ sInf (tollAreaValues k u β N p) < a
  rw [csInf_lt_iff ⟨0,tollAreaValues_nonneg hu⟩ (hn p)]
  constructor
  · rintro ⟨x,j,hx,ox,h⟩
    exact ⟨_,⟨x,j,hx,ox,rfl⟩,h⟩
  rintro ⟨_,⟨x,j,hx,ox,rfl⟩,h⟩
  exact ⟨x,j,hx,ox,h⟩

end OracleCount.GridCone
