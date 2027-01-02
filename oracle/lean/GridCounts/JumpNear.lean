module
public import GridCounts.JumpWindowMean
public import GridCounts.GaussPrice
public import GridCounts.TieMeasurable
import Mathlib.Tactic

/-! # Counts of nearly optimal routes at zero price

For oracle/notes/ratio-one-general.md §1, hypothesis (J).
Compare the two signed-price optimizers with a pair of competitors.
Taking both competitors to be a single zero-price optimum bounds the
zero-price excess of each optimizer. A pair of nearly optimal competitors
instead gives a lower bound on the signed-price count difference.
-/

open Set MeasureTheory OracleCount.Penalised.Local
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def lineZeroMin (k : ℕ) (u : ℝ) (p : Path × Path) : ℝ :=
  sInf (routeCosts (latticeSites 0 u) 0 (u*k) (fun _ _ => True) (fee (linePath p) id 0))

def lineNearCount (k : ℕ) (u d : ℝ) (j : ℕ) (p : Path × Path) : Prop :=
  ∃ x, Route (latticeSites 0 u) 0 (u*k) x j ∧
    pathCost (fee (linePath p) id 0) x 0 j ≤ lineZeroMin k u p + d

/-- Two routes within d of the minimum at zero price whose counts differ by more than t. -/
def nearGap (k : ℕ) (u d t : ℝ) : Set (Path × Path) :=
  {p | ∃ j m : ℕ, t < (j : ℝ) - m ∧ lineNearCount k u d j p ∧ lineNearCount k u d m p}

variable {k j m : ℕ} {u h d t : ℝ} {p : Path × Path} {x y : ℕ → ℝ}

private theorem lineZeroMin_le (hu : 0 < u) (hx : Route (latticeSites 0 u) 0 (u*k) x j) :
    lineZeroMin k u p ≤ pathCost (fee (linePath p) id 0) x 0 j :=
  (hx.minimum (P := fun _ _ => True) trivial (sampleSites_finite _ _ _ hu) _).2
    (mem_routeCosts.mpr ⟨x,j,hx,trivial,rfl⟩)

private theorem lineGap_compare (hk : 0 < k) (hu : 0 < u)
    (hx : Route (latticeSites 0 u) 0 (u*k) x j) (hy : Route (latticeSites 0 u) 0 (u*k) y m)
    (h : ℝ) (p : Path × Path) :
    ∃ a b, Route (latticeSites 0 u) 0 (u*k) a (lineBins k u (-h) p) ∧
      Route (latticeSites 0 u) 0 (u*k) b (lineBins k u h p) ∧
      pathCost (fee (linePath p) id 0) a 0 (lineBins k u (-h) p) +
        pathCost (fee (linePath p) id 0) b 0 (lineBins k u h p) + linePrice u h * ((j:ℝ) - m) ≤
      pathCost (fee (linePath p) id 0) x 0 j + pathCost (fee (linePath p) id 0) y 0 m +
        linePrice u h * lineBinsGap k u h p := by
  obtain ⟨a,ha₀,ha₁,ha⟩ := lineBins_attained hk hu (-h) p
  obtain ⟨b,hb₀,hb₁,hb⟩ := lineBins_attained hk hu h p
  refine ⟨a,b,ha.route ha₀ ha₁,hb.route hb₀ hb₁,?_⟩
  have h₁ := ha.best x j (hx.left.trans ha₀.symm) (hx.right.trans ha₁.symm) hx.mem hx.inc
  have h₂ := hb.best y m (hy.left.trans hb₀.symm) (hy.right.trans hb₁.symm) hy.mem hy.inc
  rw [fee_path_price,fee_path_price _ _ (linePrice u (-h)),
    show linePrice u (-h) = -linePrice u h by simp [linePrice]] at h₁
  rw [fee_path_price,fee_path_price _ _ (linePrice u h)] at h₂
  unfold lineBinsGap
  linarith only [h₁,h₂]

theorem nearGap_of_lineBinsGap (hk : 0 < k) (hu : 0 < u) (_hh : 0 < h)
    (ht : t < lineBinsGap k u h p) (hd : linePrice u h * lineBinsGap k u h p ≤ d) :
    p ∈ nearGap k u d t := by
  obtain ⟨z,hz₀,hz₁,hz⟩ := lineBins_attained hk hu h p
  have hm := (hz.route hz₀ hz₁).minimum (P := fun _ _ => True) trivial
    (sampleSites_finite _ _ _ hu) (fee (linePath p) id 0)
  obtain ⟨x,j,hx,_,he⟩ := mem_routeCosts.mp hm.1
  change _ = lineZeroMin k u p at he
  obtain ⟨a,b,ha,hb,hc⟩ := lineGap_compare hk hu hx hx h p
  rw [he,sub_self,mul_zero,add_zero] at hc
  refine ⟨_,_,ht,⟨a,ha,?_⟩,⟨b,hb,?_⟩⟩
  · linarith only [hc,hd,lineZeroMin_le (p := p) hu hb]
  · linarith only [hc,hd,lineZeroMin_le (p := p) hu ha]

theorem lineBinsGap_of_nearGap (hk : 0 < k) (hu : 0 < u) (hh : 0 < h)
    (hp : p ∈ nearGap k u d t) :
    linePrice u h * t < linePrice u h * lineBinsGap k u h p + 2*d := by
  obtain ⟨j,m,ht,⟨x,hx,hxd⟩,⟨y,hy,hyd⟩⟩ := hp
  obtain ⟨a,b,ha,hb,hc⟩ := lineGap_compare hk hu hx hy h p
  have hv : 0 < linePrice u h := by unfold linePrice; positivity
  linarith only [hc,hxd,hyd,lineZeroMin_le (p := p) hu ha,lineZeroMin_le (p := p) hu hb,
    mul_lt_mul_of_pos_left ht hv]

/-- For a fixed count it suffices to test the cheapest route with that count. -/
theorem measurableSet_lineNearCount (k : ℕ) (hu : 0 < u) (d : ℝ) (j : ℕ) :
    MeasurableSet {p | lineNearCount k u d j p} := by
  by_cases hx : ∃ x, Route (latticeSites 0 u) 0 (u*k) x j
  · obtain ⟨x,hx⟩ := hx
    let P := fun (_ : ℕ → ℝ) (m : ℕ) => m = j
    let F := fun p => fee (linePath p) id 0
    have hs := sampleSites_finite 0 0 (u*k) hu
    have hm := measurable_routeMinimum (F := F) hs
      (fun _ _ _ _ _ => by unfold F fee energy linePath; fun_prop)
    have hiff (p) : lineNearCount k u d j p ↔
        sInf (routeCosts (latticeSites 0 u) 0 (u*k) P (F p)) ≤ lineZeroMin k u p + d := by
      have hmin := hx.minimum (P := P) rfl hs (F p)
      constructor
      · rintro ⟨y,hy,hc⟩
        exact (hmin.2 (mem_routeCosts.mpr ⟨y,j,hy,rfl,rfl⟩)).trans hc
      · intro hc
        obtain ⟨y,m,hy,hm,he⟩ := mem_routeCosts.mp hmin.1
        change m = j at hm
        subst m
        exact ⟨y,hy,he.trans_le hc⟩
    simp_rw [hiff]
    exact measurableSet_le (hm P) ((hm (fun _ _ => True)).add measurable_const)
  have he : {p | lineNearCount k u d j p} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨x,hx',_⟩ => hx ⟨x,hx'⟩
  rw [he]
  exact MeasurableSet.empty

theorem measurableSet_nearGap (k : ℕ) (hu : 0 < u) (d t : ℝ) :
    MeasurableSet (nearGap k u d t) := by
  simp only [nearGap,ofPred_exists]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun m =>
    (MeasurableSet.const _).inter
      ((measurableSet_lineNearCount k hu d j).inter (measurableSet_lineNearCount k hu d m))

end OracleCount.GridCone
