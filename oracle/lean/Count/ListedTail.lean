module

public import Count.Coding
public import Count.Compensated

/-! Deterministic listed tests on the actual pre-jump Poisson path.
The mesh laws already exclude jumps at any countable family of fixed times. -/

open MeasureTheory Set Filter Real ProbabilityTheory OracleCount.Dyadic
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω : Type*} {ε R y : ℝ} {j k : ℕ} {g g' : ℝ → ℝ}

def preState (ε : ℝ) (τ : Finset ℝ) (t : ℝ) :=
  ε * (∑ s ∈ τ, if s < t then (1 : ℝ) else 0) - t / ε

def cellData (τ : Ω → Finset ℝ) (n k : ℕ) (w : Ω) :=
  meshCounts (jumpTimes (τ w)) n k

theorem preState_left (ε : ℝ) (τ : Finset ℝ) (t : ℝ) :
    Tendsto (preState ε τ) (𝓝[<] t) (𝓝 (preState ε τ t)) := by
  unfold preState
  apply Tendsto.sub _ ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_const ε)
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro s _
  apply tendsto_const_nhds.congr'
  by_cases h : s < t
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with x hx
    simp [h, show s < x from hx]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp [h, show ¬ s < x from fun hs => h (hs.trans hx)]

theorem cellData_sum {τ : Ω → Finset ℝ} {w : Ω} {n : ℕ} (hn : 0 < n)
    (ht : ∀ t ∈ τ w, t ∈ Ioc (0:ℝ) 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, (cellData τ n i w : ℝ) =
      ∑ t ∈ τ w, if t ≤ (k:ℝ)/n then (1:ℝ) else 0 := by
  let U (i : ℕ) (s : ℝ) : ℝ := if s ≤ (i:ℝ)/n then 1 else 0
  let C (i : ℕ) := ∑ s ∈ τ w, U i s
  have hc (i : ℕ) : (cellData τ n i w : ℝ) = C (i+1) - C i := by
    unfold C
    rw [← Finset.sum_sub_distrib, ← Finset.sum_finset_coe]
    refine Eq.trans ?_ ((τ w).equivFin.symm.sum_comp (fun s : ↥(τ w) => U (i+1) s - U i s))
    unfold cellData meshCounts
    rw [← Finset.sum_boole]
    simp only [jumpTimes, U, Nat.cast_add, Nat.cast_one]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hle : (i:ℝ)/n ≤ ((i:ℝ)+1)/n :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    split_ifs <;> grind
  have h0 : C 0 = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    simp [U, not_le.mpr (ht s hs).1]
  simp_rw [hc, Finset.sum_range_sub, h0, sub_zero]
  rfl

/-- The policy at each mesh point uses only counts of preceding cells. -/
def listedPolicy (ε : ℝ) (g g' : ℝ → ℝ) (c : ListCode R y j k) (n : ℕ) : Policy :=
  fun i v => listed g g' c (fun t => ε * (∑ l, (v l:ℝ)) - t / ε) ((i:ℝ)/n)

theorem listed_congr_state (g g' : ℝ → ℝ) (c : ListCode R y j k)
    {Z Z' : ℝ → ℝ} {t : ℝ} (h : Z t = Z' t) :
    listed g g' c Z t = listed g g' c Z' t := by
  simp only [listed, letterTest, h]

theorem listedPolicy_eq {τ : Ω → Finset ℝ} {w : Ω} {n i : ℕ}
    (ht : ∀ t ∈ τ w, t ∈ Ioc (0:ℝ) 1) (hi : i < n)
    (ha : (i:ℝ)/n ∉ τ w) (ε : ℝ) (g g' : ℝ → ℝ) (c : ListCode R y j k) :
    listedPolicy ε g g' c n i (past (cellData τ n) i w) =
    listed g g' c (preState ε (τ w)) ((i:ℝ)/n) := by
  apply listed_congr_state
  unfold preState past
  rw [Fin.sum_univ_eq_sum_range (fun l => (cellData τ n l w : ℝ)),
    cellData_sum (Nat.zero_lt_of_lt hi) ht i]
  congr 2
  apply Finset.sum_congr rfl
  intro t h
  have hne : t ≠ (i:ℝ)/n := fun h' => ha (h' ▸ h)
  simp only [le_iff_lt_or_eq, or_iff_left hne]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → Finset ℝ}

/-- A jump at a deterministic time would require a nonempty cell in
every resolution. The probability of that cell being nonempty tends to zero. -/
theorem cellData_no_fixed_jump
    (hx : ∀ n k, k < n → Measurable (cellData τ n k))
    (hlaw : ∀ n k, k < n → P.map (cellData τ n k) = poissonMeasure (cellRate ε n k))
    (hτ : ∀ᵐ w ∂P, ∀ t ∈ τ w, t ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    ∀ᵐ w ∂P, t ∉ τ w := by
  by_cases ht : t ∈ Ioc (0:ℝ) 1
  · rw [ae_iff, ← measureReal_eq_zero_iff]
    apply le_antisymm _ measureReal_nonneg
    have htend : Tendsto (fun n : ℕ => 1 - exp (-(1 / ((n:ℝ)*ε^2)))) atTop (𝓝 0) := by
      have h := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (ε^2)).neg
      simpa [div_eq_mul_inv, mul_comm, mul_assoc] using
        (tendsto_const_nhds (x := (1:ℝ))).sub ((Real.continuous_exp.tendsto _).comp h)
    apply ge_of_tendsto htend
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨hi, hlo, hhi⟩ := meshTag_spec hn ht
    let i := meshTag n t
    let E := cellData τ n i ⁻¹' {0}
    have hsub : {w | ¬ t ∉ τ w} ⊆ Eᶜ := by
      intro w hw
      have htw : t ∈ τ w := not_not.mp hw
      let a := (τ w).equivFin ⟨t, htw⟩
      have ha : jumpTimes (τ w) a = t := by simp [jumpTimes, a]
      have hp : 0 < cellData τ n i w := by
        refine Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [ha]
        exact ⟨hlo,hhi⟩
      exact hp.ne'
    have hmass : P.real E = exp (-(1 / ((n:ℝ)*ε^2))) := by
      unfold E
      rw [measureReal_def, ← Measure.map_apply (hx n i hi) (measurableSet_singleton _),
        hlaw n i hi, ← measureReal_def, poissonMeasure_real_singleton]
      simp [cellRate]
      positivity
    refine (measureReal_mono hsub).trans ?_
    rw [measureReal_compl ((hx n i hi) (measurableSet_singleton _)), hmass]
    simp
  · exact hτ.mono fun _ h hm => ht (h _ hm)

theorem listed_left_at {Z : ℝ → ℝ} {t : ℝ} (c : ListCode R y j k)
    (hg : ∀ i, ContinuousAt g (Z t - (c i).fine))
    (hg' : ∀ i, ContinuousAt g' (Z t - (c i).coarse))
    (hz : Tendsto Z (𝓝[<] t) (𝓝 (Z t)))
    (ht : ∀ d i, t ≠ left d i) :
    Tendsto (listed g g' c Z) (𝓝[<] t) (𝓝 (listed g g' c Z t)) := by
  unfold listed
  apply Tendsto.max tendsto_const_nhds
  apply Tendsto.min tendsto_const_nhds
  apply tendsto_finsetSum
  intro i _
  let l := c i
  let a := left l.depth l.index
  let b := right l.depth l.index
  have hta : t ≠ a := ht _ _
  have htb : t ≠ b := ht _ _
  change Tendsto (fun x => if a ≤ x ∧ x < b then
      g (Z x - l.fine) - g' (Z x - l.coarse) else (0:ℝ)) _
    (𝓝 (if a ≤ t ∧ t < b then g (Z t - l.fine) - g' (Z t - l.coarse) else (0:ℝ)))
  by_cases h : a ≤ t ∧ t < b
  · rw [ite_eq_left h]
    apply ((((hg i).tendsto).comp (hz.sub_const l.fine)).sub
      (((hg' i).tendsto).comp (hz.sub_const l.coarse))).congr'
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (h.1.lt_of_ne hta.symm)),
      nhdsWithin_le_nhds (Iio_mem_nhds h.2)] with x ha hb
    exact (ite_eq_left (show a ≤ x ∧ x < b from ⟨le_of_lt ha, hb⟩)).symm
  · rw [ite_eq_right h]
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hta with hta' | hta'
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hta')] with x hx
      exact (ite_eq_right (fun hn => (not_le.mpr (show x < a from hx)) hn.1)).symm
    · have hbt : b < t := lt_of_le_of_ne (le_of_not_gt fun h' => h ⟨hta'.le, h'⟩) htb.symm
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hbt)] with x hx
      exact (ite_eq_right (fun hn => (not_lt.mpr (le_of_lt (show b < x from hx))) hn.2)).symm

theorem listed_left {Z : ℝ → ℝ} {t : ℝ}
    (hg : Continuous g) (hg' : Continuous g') (c : ListCode R y j k)
    (hz : Tendsto Z (𝓝[<] t) (𝓝 (Z t)))
    (ht : ∀ d i, t ≠ left d i) :
    Tendsto (listed g g' c Z) (𝓝[<] t) (𝓝 (listed g g' c Z t)) :=
  listed_left_at c (fun _ => hg.continuousAt) (fun _ => hg'.continuousAt) hz ht

omit [MeasurableSpace Ω] in
theorem listed_meshPath {w : Ω} (ε : ℝ) (hg : Continuous g) (hg' : Continuous g')
    (c : ListCode R y j k)
    (ht : ∀ t ∈ τ w, t ∈ Ioc (0:ℝ) 1)
    (ha : ∀ n i : ℕ, (i:ℝ)/n ∉ τ w) :
    MeshPath (cellData τ) (listedPolicy ε g g' c) w (listed g g' c (preState ε (τ w)))
      (∑ t ∈ τ w, listed g g' c (preState ε (τ w)) t) := by
  refine meshPath_of_finset ht (listed_abs _ _ _ _) ?_ ?_
    (fun n i hi => listedPolicy_eq ht hi (ha n i) ε g g' c) (fun _ _ _ => rfl)
  · have hne : ∀ᵐ t ∂volume, ∀ d i, t ≠ left d i := by
      apply ae_all_iff.mpr
      intro d
      apply ae_all_iff.mpr
      intro i
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (left d i))
    exact hne.mono fun t h _ => listed_left hg hg' c (preState_left _ _ _) h
  · intro t hm
    apply listed_left hg hg' c (preState_left _ _ _)
    intro d i he
    apply ha (2^d) i
    rw [he, left, width, one_div_pow, mul_one_div] at hm
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact hm

/-- A fixed code and continuous rules yield a Bernstein tail with the
realized time variance. Only the mesh laws and finite path support are
assumed. No predictability hypothesis is imposed on the caller. -/
theorem listed_bernstein (he : 0 < ε)
    (hx : ∀ n k, k < n → Measurable (cellData τ n k))
    (hlaw : ∀ n k, k < n → P.map (cellData τ n k) = poissonMeasure (cellRate ε n k))
    (hi : ∀ n, iIndepFun (fun k : Fin n => cellData τ n k.val) P)
    (hτ : ∀ᵐ w ∂P, ∀ t ∈ τ w, t ∈ Ioc (0:ℝ) 1)
    (hg : Continuous g) (hg' : Continuous g') (c : ListCode R y j k) :
    ∀ v x : ℝ, 0 < v → 0 < x →
      P.real {w | boundary ε v x < |realization ε (τ w) (listed g g' c (preState ε (τ w)))| ∧
        timeVariance (listed g g' c (preState ε (τ w))) ≤ v} ≤ 2 * exp (-x) := by
  intro v x hv hp
  refine realization_bernstein (H := fun w => listed g g' c (preState ε (τ w)))
    (τ := τ) (A := listedPolicy ε g g' c) he hv hp hx hlaw hi
    (fun n i _ u => listed_abs _ _ _ _ _) ?_
  have ha : ∀ᵐ w ∂P, ∀ n i : ℕ, (i:ℝ)/n ∉ τ w :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => cellData_no_fixed_jump hx hlaw hτ _
  filter_upwards [hτ, ha] with w ht hn using listed_meshPath ε hg hg' c ht hn

end OracleCount
