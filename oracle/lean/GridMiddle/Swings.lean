module

public import GridMiddle.Trials

/-! Two independent windows force ordered count excursions. No limit
theorem is required. The constants here are only for asymptotics. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

variable {n G Q i j : ℕ} {H : ℝ}

def jumpBand (n G Q : ℕ) (H a : ℝ) (i : ℕ) : Set Batch :=
  let x := gridRate n G i (i+Q) + a*H
  {w | x < (countIn (gridCell G i (i+Q)) w:ℝ) ∧
    (countIn (gridCell G i (i+Q)) w:ℝ) < x+2*H}

def swing (n G Q : ℕ) (H : ℝ) (i : ℕ) : Set Batch :=
  jumpBand n G Q H 20 i ∩ jumpBand n G Q H (-50) (i+Q)

private theorem band_meas (n G Q i : ℕ) (H a : ℝ) :
    MeasurableSet[regionField (gridCell G i (i+Q))] (jumpBand n G Q H a i) := by
  let x := gridRate n G i (i+Q) + a*H
  exact region_count (measurableSet_gridCell G i (i+Q)) (measurableSet_gridCell G i (i+Q))
    Subset.rfl (t := {k : ℕ | x < (k:ℝ) ∧ (k:ℝ) < x+2*H}) (Set.to_countable _).measurableSet

theorem swing_meas (n G Q i : ℕ) (H : ℝ) :
    MeasurableSet[regionField (gridCell G i (i+2*Q))] (swing n G Q H i) := by
  let _ := regionField (gridCell G i (i+2*Q))
  have h1 := region_mono (measurableSet_gridCell G i (i+Q)) (measurableSet_gridCell G i (i+2*Q))
    (gridCell_subset le_rfl (by omega))
  have h2 := region_mono (measurableSet_gridCell G (i+Q) (i+Q+Q)) (measurableSet_gridCell G i (i+2*Q))
    (gridCell_subset (by omega) (by omega))
  exact MeasurableSet.inter (h1 _ (band_meas _ _ _ _ _ _)) (h2 _ (band_meas _ _ _ _ _ _))

theorem swing_chance : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ (n G Q i : ℕ) (H : ℝ),
    0 < G → i+2*Q ≤ G → 128 ≤ H → H^2 = (n:ℝ)/G*Q →
    q ≤ (poissonSample uniformTime n).real (swing n G Q H i) := by
  obtain ⟨c,hc,hatom⟩ := poisson_atom_lower 104 (by norm_num)
  refine ⟨min 1 (c/2*(c/2)),by positivity,min_le_left _ _,?_⟩
  intro n G Q i H hg hi hh he
  have hh0 : 0 < H := by linarith
  have band (j : ℕ) (hj : j+Q ≤ G) (a : ℝ) (ha : -50 ≤ a) (ha' : a ≤ 20) :
      c/2 ≤ (poissonSample uniformTime n).real (jumpBand n G Q H a j) := by
    obtain ⟨r,hr,hp⟩ := gridCell_law (n := n) hg (Nat.le_add_right j Q) hj
    obtain ⟨lo,up⟩ := gridRate_bounds (n := n) hg (Nat.le_add_right j Q) hj
    rw [Nat.cast_add,add_sub_cancel_left,← he,← hr] at lo up
    have hr1 : 1 ≤ (r:ℝ) := by nlinarith
    have hl : H ≤ 2*√(r:ℝ) := by
      nlinarith [sq_sqrt (show (0:ℝ) ≤ r by positivity),sqrt_nonneg (r:ℝ)]
    have hu : √(r:ℝ) ≤ 2*H := by
      nlinarith [sq_sqrt (show (0:ℝ) ≤ r by positivity)]
    let x := gridRate n G j (j+Q) + a*H
    have hx : 0 ≤ x := by
      unfold x; rw [← hr]
      nlinarith [mul_le_mul_of_nonneg_right ha hh0.le]
    have hpk (k : ℕ) (hk : x < k) (hk' : (k:ℝ) < x+2*H) :
        c/(2*H) ≤ (poissonSample uniformTime n).real {w | countIn (gridCell G j (j+Q)) w = k} := by
      rw [hp]
      refine (div_le_div_of_nonneg_left hc.le (by positivity) hu).trans (hatom r hr1 k ?_)
      unfold x at hk hk'
      rw [← hr] at hk hk'
      apply abs_le.mpr
      constructor <;> linarith [mul_le_mul_of_nonneg_right ha hh0.le,
        mul_le_mul_of_nonneg_right ha' hh0.le,sqrt_nonneg (r:ℝ)]
    refine le_trans ?_ (interval_lower (measurableSet_gridCell G j (j+Q))
      hx (by linarith : 2 ≤ 2*H) (by positivity) hpk)
    exact le_of_eq (by field_simp)
  unfold swing
  rw [region_pair n (measurableSet_gridCell G i (i+Q)) (measurableSet_gridCell G (i+Q) (i+Q+Q))
    (gridCell_disjoint le_rfl) (band_meas _ _ _ _ _ _) (band_meas _ _ _ _ _ _)]
  exact (min_le_right _ _).trans (mul_le_mul (band i (by omega) 20 (by norm_num) le_rfl)
    (band (i+Q) (by omega) (-50) le_rfl (by norm_num)) (by positivity) measureReal_nonneg)

end OracleCount.GridMiddle
