module

public import GridH1.VisitLeaf
public import GridH1.MarkedLeaves

/-! First moment of a local tube envelope in probability time.
Heights and the tube radius are in counts. -/
open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

def tubeTime (n : ℕ) (w : Batch) (v : ℝ → ℝ) (H a b : ℝ) : ℝ :=
  volume.real (Ioc a (a+b) ∩ {x | |before w x - n*x - √(n:ℝ)*v x| ≤ H})

variable {n : ℕ} {w : Batch} {v : ℝ → ℝ} {a b H : ℝ}

theorem tubeTime_le (hb : 0 ≤ b) : tubeTime n w v H a b ≤ b := by
  refine (measureReal_mono inter_subset_left (measure_Ioc_lt_top.ne)).trans_eq ?_
  rw [Real.volume_real_Ioc_of_le (by linarith),add_sub_cancel_left]

theorem tubeTime_split :
    tubeTime n w v H a b ≤ tubeTime n w v H a (b/2) + tubeTime n w v H (a+b/2) (b/2) := by
  unfold tubeTime
  refine le_trans (measureReal_mono ?_ ?_) (measureReal_union_le _ _)
  · intro x hx
    rcases le_total x (a+b/2) with h|h
    · exact Or.inl ⟨⟨hx.1.1,h⟩,hx.2⟩
    rcases h.eq_or_lt with h|h
    · exact Or.inl ⟨⟨hx.1.1,h.ge⟩,hx.2⟩
    exact Or.inr ⟨⟨h,by linarith [hx.1.2]⟩,hx.2⟩
  · exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top,
        (measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top⟩) |>.ne

private theorem scale_volume (hb : 0 < b) (S : Set ℝ) :
    volume.real ((fun x => (x-a)/b) ⁻¹' S) = b*volume.real S := by
  simp only [div_eq_mul_inv,sub_eq_add_neg]
  change (volume ((fun x => x + -a) ⁻¹' ((fun x => x*b⁻¹) ⁻¹' S))).toReal = _
  rw [measure_preimage_add_right,Real.volume_preimage_mul_right (inv_ne_zero hb.ne'),
    inv_inv,abs_of_pos hb,ENNReal.toReal_mul,ENNReal.toReal_ofReal hb.le]
  rfl

theorem tubeTime_rescale (inj : Function.Injective w.2) (size : w.1 = n)
    (hb : 0 < b) (hnb : 1 ≤ (n:ℝ)*b) (hv : HasEnergyOn v a (a+b) 1) :
    ∃ u, HasEnergyOn u 0 1 1 ∧ tubeTime n w v H a b ≤
      b*volume.real (timeTubeSet (preState (1/√((n:ℝ)*b)) (windowJumps a b w)) u
        (H/√((n:ℝ)*b))) := by
  subst n
  obtain ⟨u,hu,diff⟩ := window_diff inj hb hnb hv
  refine ⟨u,hu,?_⟩
  rw [← scale_volume (a := a) hb]
  refine measureReal_mono ?_ ((measure_mono (t := Ioc a (a+b)) ?_).trans_lt measure_Ioc_lt_top).ne
  · intro x hx
    refine ⟨⟨div_pos (sub_pos.mpr hx.1.1) hb,(div_le_one hb).mpr (by linarith [hx.1.2])⟩,?_⟩
    change |preState _ _ ((x-a)/b) - u ((x-a)/b)| ≤ _
    rw [diff x hx.1,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right hx.2 (sqrt_nonneg _)
  · intro x hx
    have h : (x-a)/b ∈ Ioc (0:ℝ) 1 := hx.1
    exact ⟨sub_pos.mp ((div_pos_iff_of_pos_right hb).mp h.1),by linarith [(div_le_one hb).mp h.2]⟩

def tubeScale (n : ℕ) (H b : ℝ) := H/√(n:ℝ)*√b

theorem local_occupation_mean :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 0 < n → ∀ a b H : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 →
    1 ≤ H → H < √((n:ℝ)*b) →
    ∃ Q : Batch → ℝ, Measurable[regionField (Ioc a (a+b))] Q ∧ (∀ w, 0 ≤ Q w) ∧
      Integrable Q (poissonSample uniformTime n) ∧
      (∫ w, Q w ∂poissonSample uniformTime n) ≤ K ∧
      ∀ᵐ w ∂poissonSample uniformTime n, Function.Injective w.2 → w.1 = n →
        ∀ v, HasEnergyOn v a (a+b) 1 → tubeTime n w v H a b ≤ Q w * tubeScale n H b := by
  refine ⟨max 1 (Tube.momentBound 50 (rareFactor 0) 1),le_max_left _ _,?_⟩
  intro n hn a b H ha hb hab hH big
  let ε := 1/√((n:ℝ)*b)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := (div_le_one (by positivity)).mpr (hH.trans big.le)
  have hnb : 1 ≤ (n:ℝ)*b := Real.one_le_sqrt.mp (hH.trans big.le)
  have hr : (n:ℝ)*b = 1/ε^2 := by
    unfold ε
    rw [div_pow,sq_sqrt (by positivity),one_pow,one_div_one_div]
  have mesh := window_mesh_laws (n:ℝ≥0) ha hb hab he he' (by simpa using hr)
  have le : windowField a b ≤ (inferInstance : MeasurableSpace Batch) :=
    (windowRecord_measurable mesh).comap_le
  have hprob : IsProbabilityMeasure ((poissonSample uniformTime n).trim le) := ⟨by
    rw [trim_measurableSet_eq le (@MeasurableSet.univ _ (windowField a b)),measure_univ]⟩
  obtain ⟨Q,hQ,h1,mom,all⟩ := @MeshLaws.rare_envelope Batch (windowField a b)
    ((poissonSample uniformTime n).trim le) hprob ε 1 0 _ univ
    (mesh.trim le (fun _ _ ht => windowJumps_mem hb ht) (windowField_cells a b))
    le_rfl (by norm_num) (by nlinarith) le_rfl (by simp)
  have h := mom 1
  simp only [pow_one] at h
  refine ⟨Q,hQ.mono (window_region a hb) le_rfl,fun w => zero_le_one.trans (h1 w),
    integrable_of_integrable_trim le h.1,
    (integral_trim le hQ.stronglyMeasurable).trans_le (h.2.trans (le_max_right _ _)),?_⟩
  filter_upwards [ae_of_ae_trim le all] with w hw inj size v hv
  obtain ⟨u,hu,cost⟩ := tubeTime_rescale (H := H) inj size hb hnb hv
  have bound := hw u hu (H/√((n:ℝ)*b))
    ⟨div_le_div_of_nonneg_right hH (sqrt_nonneg _),(div_le_one (by positivity)).mpr big.le⟩
  rw [univ_inter,Real.one_rpow,mul_one] at bound
  refine cost.trans ((mul_le_mul_of_nonneg_left bound hb.le).trans_eq ?_)
  unfold tubeScale
  rw [sqrt_mul (by positivity)]
  field_simp
  rw [sq_sqrt hb.le,mul_comm]

end OracleCount.GridH1
