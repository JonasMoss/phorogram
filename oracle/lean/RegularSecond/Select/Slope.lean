module

public import RegularSecond.Select.Shift

/-! # The slope on the bins

Consequences of the basic estimate for m equal bins: variation inside bins, bin probabilities at
distance l, and the energy of a single bin. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {v f : ℝ → ℝ} {A C : ℝ} {m j k l : ℕ}

/-- Bin j of m equal bins of [0,1]. -/
def ucell (m j : ℕ) : Set ℝ := cell (1 / m) 0 (j : ℤ)

theorem mem_ucell (m j : ℕ) (x : ℝ) : x ∈ ucell m j ↔ (j:ℝ) / m < x ∧ x ≤ (j + 1) / m := by
  simp only [ucell, cell, mem_Ioc, zero_add, Int.cast_natCast, mul_one_div]

theorem ucell_eq (m j : ℕ) : ucell m j = Ioc ((j:ℝ) / m) ((j + 1) / m) := by
  ext x; exact mem_ucell m j x

theorem measurableSet_ucell (m j : ℕ) : MeasurableSet (ucell m j) := measurableSet_cell _ _ _

theorem volume_ucell (hm : 0 < m) (j : ℕ) : volume.real (ucell m j) = 1 / m :=
  volume_cell (by positivity) _

theorem volume_ucell_ne (m j : ℕ) : volume (ucell m j) ≠ ⊤ := volume_cell_ne_top _

theorem ucell_disjoint (hm : 0 < m) : Pairwise (Function.onFun Disjoint (ucell m)) :=
  fun _ _ hij => cell_disjoint (by positivity) (by exact_mod_cast hij)

theorem ucell_subset (hm : 0 < m) (hj : j < m) : ucell m j ⊆ Ioc 0 1 := by
  intro x hx
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hj' : (j:ℝ) + 1 ≤ m := by exact_mod_cast hj
  obtain ⟨h1, h2⟩ := (mem_ucell m j x).mp hx
  exact ⟨lt_of_le_of_lt (by positivity) h1, h2.trans ((div_le_one hm').mpr hj')⟩

theorem ucell_shift (j k : ℕ) (x : ℝ) : x + k / m ∈ ucell m (j + k) ↔ x ∈ ucell m j := by
  rw [mem_ucell, mem_ucell]
  push_cast
  rw [show ((j:ℝ) + k) / m = j / m + k / m by ring,
    show ((j:ℝ) + k + 1) / m = (j + 1) / m + k / m by ring]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem setIntegral_shift (g : ℝ → ℝ) (j k : ℕ) :
    ∫ x in ucell m j, g (x + k / m) = ∫ x in ucell m (j + k), g x := by
  have := (measurePreserving_add_right volume ((k:ℝ) / m)).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) g (ucell m (j + k))
  rw [← this]
  congr 2
  ext x
  exact (ucell_shift j k x).symm

theorem SlopeL2.memLp_ucell (h : SlopeL2 v A) (m j : ℕ) : MemLp v 2 (volume.restrict (ucell m j)) :=
  h.sq.restrict _

theorem SlopeL2.integrableOn (h : SlopeL2 v A) {S : Set ℝ} (hS : volume S ≠ ⊤) : IntegrableOn v S := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS.lt_top⟩
  exact (h.sq.restrict S).integrable one_le_two

/-- The integral of the slope over a bin. -/
def rise (v : ℝ → ℝ) (m j : ℕ) : ℝ := ∫ x in ucell m j, v x

theorem Slope.bin_variation (h : Slope v A C) (hm : 0 < m) (j : ℕ) :
    ∫ x in ucell m j, (v x - m * rise v m j) ^ 2 ≤
      m * ∫ p in {p : ℝ × ℝ | p.1 ∈ ucell m j ∧ p.1 + p.2 ∈ ucell m j ∧ 0 ≤ p.2}, pairSq v p := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set S := ucell m j
  have hS : MeasurableSet S := measurableSet_ucell m j
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using (volume_ucell_ne m j).lt_top⟩
  have i1 := h.integrableOn (volume_ucell_ne m j)
  have i2 : IntegrableOn (fun x => v x ^ 2) S := (h.memLp_ucell m j).integrable_sq
  set c := rise v m j
  have hc : ∫ x in S, v x = c := rfl
  have hv : volume.real S = 1 / m := volume_ucell hm j
  let F : ℝ × ℝ → ℝ := fun p => (v p.2 - v p.1) ^ 2
  have j1 : Integrable (fun p : ℝ × ℝ => v p.1 ^ 2) ((volume.restrict S).prod (volume.restrict S)) :=
    i2.comp_fst _
  have j2 : Integrable (fun p : ℝ × ℝ => v p.2 ^ 2) ((volume.restrict S).prod (volume.restrict S)) :=
    Integrable.comp_snd i2 _
  have j3 : Integrable (fun p : ℝ × ℝ => v p.1 * v p.2)
      ((volume.restrict S).prod (volume.restrict S)) := i1.mul_prod i1
  have eF : F = fun p => (v p.2 ^ 2 + v p.1 ^ 2) - 2 * (v p.1 * v p.2) := by ext p; simp only [F]; ring
  have j4 : IntegrableOn F (S ×ˢ S) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, eF]
    exact (j2.add j1).sub (j3.const_mul 2)
  have e1 : ∫ p in S ×ˢ S, F p = 2 / m * (∫ x in S, v x ^ 2) - 2 * c ^ 2 := by
    have j5 := j2.add j1
    simp only [Pi.add_def] at j5
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, eF, integral_sub j5 (j3.const_mul 2),
      integral_add j2 j1, integral_const_mul, integral_prod_mul, integral_fun_fst fun x => v x ^ 2,
      integral_fun_snd fun x => v x ^ 2]
    simp only [measureReal_restrict_apply .univ, univ_inter, hv, hc, smul_eq_mul]
    ring
  have e2 : ∫ x in S, (v x - m * c) ^ 2 = m / 2 * ∫ p in S ×ˢ S, F p := by
    have i3 : IntegrableOn (fun x => v x ^ 2 - 2 * (m * c) * v x) S := i2.sub (i1.const_mul _)
    calc _ = ∫ x in S, (v x ^ 2 - 2 * (m * c) * v x + (m * c) ^ 2) := by congr 1; ext; ring
      _ = _ := by
        rw [integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _),
          integral_const_mul, hc, setIntegral_const, hv, e1, smul_eq_mul]
        field_simp; ring
  let U : Set (ℝ × ℝ) := {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2}
  have hU : MeasurableSet U := (measurable_fst hS).inter
    ((measurable_snd hS).inter (measurableSet_le measurable_fst measurable_snd))
  have hUs : U ⊆ S ×ˢ S := fun p hp => ⟨hp.1, hp.2.1⟩
  have hUs' : Prod.swap ⁻¹' U ⊆ S ×ˢ S := fun p hp => ⟨hp.2.1, hp.1⟩
  have hF0 (p : ℝ × ℝ) : 0 ≤ F p := sq_nonneg _
  have e3 : ∫ p in S ×ˢ S, F p ≤ 2 * ∫ p in U, F p := by
    have hcov : S ×ˢ S ⊆ U ∪ Prod.swap ⁻¹' U := by
      rintro p ⟨h1, h2⟩
      rcases le_total p.1 p.2 with h3 | h3
      · exact .inl ⟨h1, h2, h3⟩
      · exact .inr ⟨h2, h1, h3⟩
    have hsw : ∫ p in Prod.swap ⁻¹' U, F p = ∫ p in U, F p := by
      rw [Measure.volume_eq_prod, ← (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).setIntegral_preimage_emb
        MeasurableEquiv.prodComm.measurableEmbedding F U]
      refine setIntegral_congr_fun (measurable_swap hU) fun p _ => ?_
      simp only [F, Prod.fst_swap, Prod.snd_swap]; ring
    have h4 : ∫ p in U ∪ Prod.swap ⁻¹' U, F p ≤ (∫ p in U, F p) + ∫ p in Prod.swap ⁻¹' U, F p := by
      have k1 : IntegrableOn F U := j4.mono_set hUs
      have k2 : IntegrableOn F (Prod.swap ⁻¹' U) := j4.mono_set hUs'
      rw [← integral_add_measure k1 k2]
      exact integral_mono_measure (Measure.restrict_union_le _ _) (.of_forall hF0)
        (Integrable.add_measure k1 k2)
    calc _ ≤ ∫ p in U ∪ Prod.swap ⁻¹' U, F p :=
          setIntegral_mono_set ((j4.mono_set hUs).union (j4.mono_set hUs'))
            (.of_forall hF0) hcov.eventuallySubset
      _ ≤ _ := h4
      _ = _ := by rw [hsw]; ring
  have e4 : ∫ p in U, F p = ∫ p in {p : ℝ × ℝ | p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ 0 ≤ p.2}, pairSq v p := by
    rw [Measure.volume_eq_prod, ← (measurePreserving_prod_add (volume : Measure ℝ)
      (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding F U]
    congr 2
    ext p
    simp [U]
  rw [e2, ← e4]
  calc _ ≤ m / 2 * (2 * ∫ p in U, F p) := by gcongr
    _ = _ := by ring

/-- **Variation inside bins** is O(1/m). -/
theorem Slope.variation (h : Slope v A C) (hm : 0 < m) :
    ∑ j ∈ Finset.range m, ∫ x in ucell m j, (v x - m * rise v m j) ^ 2 ≤ C / m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine (Finset.sum_le_sum fun j _ => h.bin_variation hm j).trans ?_
  rw [← Finset.mul_sum]
  have := h.sum_pairs_le (T := 1 / m) (by positivity) (Finset.range m)
    (S := fun j => {p : ℝ × ℝ | p.1 ∈ ucell m j ∧ p.1 + p.2 ∈ ucell m j ∧ 0 ≤ p.2}) (fun j _ => ?_)
    (fun j hj p hp => ?_) fun i _ j _ hij => ?_
  · calc _ ≤ m * (C * (1 / m) ^ 2) := by gcongr
      _ = _ := by field_simp
  · exact (measurable_fst (measurableSet_ucell m j)).inter
      (((measurable_fst.add measurable_snd) (measurableSet_ucell m j)).inter
      (measurableSet_le measurable_const measurable_snd))
  · obtain ⟨h1, h2, h3⟩ := hp
    have h4 := ucell_subset hm (Finset.mem_range.mp hj)
    have h5 := ((mem_ucell m j _).mp h1).1
    have h6 := ((mem_ucell m j _).mp h2).2
    rw [add_div] at h6
    exact ⟨h3, by linarith, (h4 h1).1, (h4 h2).2⟩
  · exact Set.disjoint_left.mpr fun p hp hq =>
      Set.disjoint_left.mp (ucell_disjoint hm hij) hp.1 hq.1

end OracleCount.RegularSecond
