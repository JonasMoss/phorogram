import Greedy.CubicGaps
import Greedy.Riemann
import Greedy.NominalDistance

/-!
# Population sufficiency in the continuum

No Fourier expansion is required. A separate mesh can be chosen to
approximate each integral since the counting result holds on every
comparison mesh with at least B cells.
-/

open MeasureTheory Filter GreedyStarts Set
open scoped Topology
noncomputable section
namespace GreedyNominal

theorem continuum {B : ℕ → ℕ} {js : ℕ → List ℕ}
    (hjs : ∀ᶠ n in atTop, ∀ j ∈ js n, 0 < j ∧ j ≤ B n)
    (hk : Tendsto (fun n => ((js n).map oddPart).eraseDups.length) atTop atTop) :
    Tendsto (fun n => ∫ x in (0:ℝ)..1, midpointDistance (B n) (js n) x ^ 2)
      atTop (𝓝 0) := by
  choose G hG hB h using fun n => mesh_for
    ((continuous_midpointDistance (B n) (js n)).pow 2) (B n)
    (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity)
  have ht : Tendsto (fun n : ℕ => (1:ℝ) / ((n:ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_div_atTop _
  have ht' := (midpointDistance_limit (Eventually.of_forall hG) (Eventually.of_forall hB)
    hjs hk).add ht
  rw [zero_add] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ => intervalIntegral.integral_nonneg_of_forall zero_le_one
      (fun _ => sq_nonneg _)) (Eventually.of_forall h)

private theorem gap_distance {z : ℕ → ℝ} {i k : ℕ} {x : ℝ}
    (hz : Monotone z) (hi : i < k) (hx : x ∈ Icc (z i) (z (i+1))) :
    Metric.infDist x (z '' Iic k) = min (x-z i) (z (i+1)-x) := by
  have hl : z i ∈ z '' Iic k := ⟨i,hi.le,rfl⟩
  have hr : z (i+1) ∈ z '' Iic k := ⟨i+1,hi,rfl⟩
  refine le_antisymm (le_min ?_ ?_) ((Metric.le_infDist ⟨_,hl⟩).mpr ?_)
  · simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)] using
      (Metric.infDist_le_dist_of_mem (x := x) hl)
  · simpa only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.2),neg_sub] using
      (Metric.infDist_le_dist_of_mem (x := x) hr)
  · rintro _ ⟨j,_,rfl⟩
    rw [Real.dist_eq]
    rcases le_or_gt j i with hj|hj
    · exact (min_le_left _ _).trans (by linarith only [hz hj,le_abs_self (x-z j)])
    · have ha := (abs_le.mp (le_refl |x-z j|)).1
      exact (min_le_right _ _).trans (by linarith only [hz (show i+1 ≤ j from hj),ha])

/-- Any sorted grid containing the last-band midpoints of the given
starts has vanishing rescaled sum of cubed gaps. We may erase all
interior forced boundaries. The knot sequence can be padded by ones. -/
theorem cubic_limit {B k : ℕ → ℕ} {js : ℕ → List ℕ} {z : ℕ → ℕ → ℝ}
    (hjs : ∀ᶠ n in atTop, ∀ j ∈ js n, 0 < j ∧ j ≤ B n)
    (hk : Tendsto (fun n => ((js n).map oddPart).eraseDups.length) atTop atTop)
    (hz : ∀ᶠ n in atTop, z n 0 = 0 ∧ z n (k n) = 1 ∧ Monotone (z n) ∧
      ∀ j ∈ js n, ∀ i < bandCount (B n) j, ∃ t ≤ k n,
        z n t = ((i:ℝ)+1/2)/bandCount (B n) j) :
    Tendsto (fun n => (B n:ℝ)^2 * ∑ i ∈ Finset.range (k n), (z n (i+1)-z n i)^3)
      atTop (𝓝 0) := by
  have hup := (continuum hjs hk).const_mul 12
  rw [mul_zero] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [hz] with n hn
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ =>
      pow_nonneg (sub_nonneg.mpr (hn.2.2.1 (Nat.le_succ i))) _)
  filter_upwards [hz,hjs,hk.eventually_gt_atTop 0] with n hn hj hcount
  obtain ⟨h0,h1,hm,hall⟩ := hn
  have hne : ∃ j ∈ js n, ∃ i, i < bandCount (B n) j := by
    obtain ⟨j,hj'⟩ := List.exists_mem_of_ne_nil (js n) (show js n ≠ [] from by
      intro he
      simp [he] at hcount)
    have := (bandCount_spec (hj j hj').1 (hj j hj').2).2
    exact ⟨j,hj',0,by omega⟩
  let d := fun x => (B n:ℝ) * Metric.infDist x (z n '' Iic (k n))
  have hd : Continuous d := continuous_const.mul (Metric.continuous_infDist_pt _)
  rw [cubic_gaps (B := B n) hd h0 h1 (fun i _ => hm (Nat.le_succ i))
    (fun _ hi _ hx => congrArg (fun a => (B n:ℝ)*a) (gap_distance hm hi hx))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine intervalIntegral.integral_mono_on zero_le_one ((hd.pow 2).intervalIntegrable _ _)
    (((continuous_midpointDistance _ _).pow 2).intervalIntegrable _ _) ?_
  intro x _
  apply pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)
  unfold midpointDistance
  obtain ⟨j,hj',i,hi⟩ := hne
  have hmids : {y : ℝ | ∃ j ∈ js n, ∃ i < bandCount (B n) j,
      y = ((i:ℝ)+1/2) * ((B n:ℝ)/bandCount (B n) j)}.Nonempty := ⟨_,j,hj',i,hi,rfl⟩
  apply (Metric.le_infDist hmids).mpr
  rintro _ ⟨j',hj'',i',hi',rfl⟩
  obtain ⟨t,ht,he⟩ := hall j' hj'' i' hi'
  have hmem : z n t ∈ z n '' Iic (k n) := ⟨t,ht,rfl⟩
  refine (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem (x := x) hmem)
    (Nat.cast_nonneg (B n))).trans_eq ?_
  rw [Real.dist_eq,Real.dist_eq,he]
  have e : ∀ t : ℝ, (B n:ℝ) * |t| = |(B n:ℝ)*t| := fun t => by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (B n) : (0:ℝ) ≤ B n)]
  rw [e]
  congr 1
  ring

end GreedyNominal
