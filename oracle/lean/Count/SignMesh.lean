module

public import Count.Process
public import Count.SignTail

/-! The positive-state indicator can be sampled just before each mesh cell.
A countable set covers all possible threshold hits on all finite paths. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω : Type*} {ε : ℝ} {τ : Ω → Finset ℝ}

def signPolicy (ε : ℝ) (n : ℕ) : Policy :=
  fun i v => if 0 < ε * (∑ l, (v l:ℝ)) - ((i:ℝ)/n)/ε then 1 else 0

def signIntegral (ε : ℝ) (s : Finset ℝ) :=
  realization ε s (fun t => if 0 < preState ε s t then 1 else 0)

def signMesh (ε : ℝ) (τ : Ω → Finset ℝ) (n : ℕ) :=
  compensated (cellRate ε n) (meshPolicy ε (signPolicy ε) n) (cellData τ n) n

private theorem signPolicy_eq {w : Ω} {n i : ℕ} (ht : ∀ t ∈ τ w, t ∈ Ioc (0:ℝ) 1)
    (hi : i < n) (ha : (i:ℝ)/n ∉ τ w) :
    signPolicy ε n i (past (cellData τ n) i w) =
      if 0 < preState ε (τ w) ((i:ℝ)/n) then 1 else 0 := by
  unfold signPolicy past preState
  rw [Fin.sum_univ_eq_sum_range (fun l => (cellData τ n l w : ℝ)),
    cellData_sum (Nat.zero_lt_of_lt hi) ht i]
  have heq : (∑ t ∈ τ w, if t ≤ (i:ℝ)/n then (1:ℝ) else 0) =
      ∑ t ∈ τ w, if t < (i:ℝ)/n then (1:ℝ) else 0 := by
    refine Finset.sum_congr rfl fun t h => ?_
    have hne : t ≠ (i:ℝ)/n := fun h' => ha (h' ▸ h)
    simp only [le_iff_lt_or_eq, or_iff_left hne]
  rw [heq]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem MeshLaws.sign_limit (h : MeshLaws P ε τ) :
    ∀ᵐ w ∂P, Tendsto (fun n => signMesh ε τ n w) atTop (𝓝 (signIntegral ε (τ w))) := by
  let g := fun x : ℝ => if 0 < x then (1:ℝ) else 0
  let S := {t : ℝ | ∃ s : Finset ℝ, ¬ ContinuousAt g (preState ε s t - 0)}
  have hs : S.Countable := (fewBreaks_sign 0).countable_hits h.positive 0
  have htime : ∀ᵐ t ∂volume, t ∉ S := by
    rw [ae_iff]
    simpa using hs.measure_zero volume
  have ha : ∀ᵐ w ∂P, ∀ t ∈ S, t ∉ τ w :=
    (ae_ball_iff hs).mpr fun t _ => cellData_no_fixed_jump h.measurable h.law h.times t
  have hm : ∀ᵐ w ∂P, ∀ n i : ℕ, (i:ℝ)/n ∉ τ w :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ =>
      cellData_no_fixed_jump h.measurable h.law h.times _
  filter_upwards [h.times, ha, hm] with w ht hn hm'
  let H := g ∘ preState ε (τ w)
  have hl (t : ℝ) (ht' : t ∉ S) : Tendsto H (𝓝[<] t) (𝓝 (H t)) := by
    have hc : ContinuousAt g (preState ε (τ w) t - 0) := by
      by_contra h'
      exact ht' ⟨τ w, h'⟩
    rw [sub_zero] at hc
    exact hc.tendsto.comp (preState_left _ _ _)
  have hp : MeshPath (cellData τ) (signPolicy ε) w H (∑ t ∈ τ w, H t) :=
    meshPath_of_finset ht (by intro t; unfold H g; simp only [Function.comp_apply]; split <;> simp)
      (htime.mono fun t h' _ => hl t h') (fun t ht' => hl t (fun h' => hn t h' ht'))
      (fun n i hi => signPolicy_eq ht hi (hm' n i)) (fun _ _ _ => rfl)
  exact (hp.convergence h.positive).1

/-- The total variation of the compensated count dominates all resolutions. -/
theorem MeshLaws.sign_bound (h : MeshLaws P ε τ) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ w ∂P, |signMesh ε τ n w| ≤ |preState ε (τ w) 1| + 2/ε := by
  filter_upwards [h.times, h.interior] with w ht hu
  have he := h.positive
  have hsum : (∑ i ∈ Finset.range n, (cellData τ n i w : ℝ)) =
      ∑ t ∈ τ w, if t < 1 then (1:ℝ) else 0 := by
    rw [cellData_sum hn ht n, div_self (by positivity : (n:ℝ) ≠ 0)]
    refine Finset.sum_congr rfl fun t ht' => ?_
    rw [ite_eq_left (ht t ht').2, ite_eq_left (hu t ht').2]
  calc
    |signMesh ε τ n w| ≤ ε * ∑ i ∈ Finset.range n,
        ((cellData τ n i w:ℝ) + 1 / ((n:ℝ) * ε^2)) := by
      unfold signMesh compensated
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [meshPolicy, cellRate, Real.coe_toNNReal _ (by positivity)]
      unfold signPolicy
      split
      · rw [mul_one, abs_mul, abs_of_pos he]
        apply mul_le_mul_of_nonneg_left _ he.le
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity : 0 ≤ (cellData τ n i w:ℝ)),
          abs_of_nonneg (by positivity : 0 ≤ 1 / ((n:ℝ) * ε^2))])
      · rw [mul_zero, zero_mul, abs_zero]
        positivity
    _ = preState ε (τ w) 1 + 2/ε := by
      rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        preState]
      field_simp
      ring
    _ ≤ _ := add_le_add_left (le_abs_self _) _

end OracleCount
