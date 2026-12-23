module

public import SharpCount.UnitLevels

/-! Tests against all coarse roundings at once. A rounding at a fixed scale m is constant on a
fixed number of dyadic cells and takes finitely many values. So one event controls the
compensated sums of g(z - v) over all such v. The bound is the Bernstein boundary for one cell
times the number of cells. -/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

/-- Off its frontier an indicator is continuous. -/
theorem weight_ind {D : Set ℝ} (h : (frontier D).Countable) : Weight (ind D) := by
  refine ⟨fun t => ?_, h.mono fun t ht => ?_⟩
  · by_cases h : t ∈ D <;> simp [ind, h]
  · by_contra hn
    refine ht ?_
    rw [← closure_sdiff_interior, Set.mem_sdiff, not_and_or, not_not] at hn
    rcases hn with hn | hn
    · have : ind D =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with x hx
        exact indicator_of_notMem (fun h => hx (subset_closure h)) _
      exact this.continuousAt
    · have : ind D =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [isOpen_interior.mem_nhds hn] with x hx
        exact indicator_of_mem (interior_subset hx) _
      exact this.continuousAt

theorem weight_inter {D E : Set ℝ} (hD : Weight (ind D)) (hE : Weight (ind E)) :
    Weight (ind (D ∩ E)) := by
  have h : ind (D ∩ E) = fun t => ind D t * ind E t := by
    funext t; by_cases h1 : t ∈ D <;> by_cases h2 : t ∈ E <;> simp [ind, h1, h2]
  refine ⟨fun t => ?_, (hD.breaks.union hE.breaks).mono fun t ht => ?_⟩
  · by_cases h : t ∈ D ∩ E <;> simp [ind, h]
  · by_contra hn
    simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hn
    exact ht (h ▸ hn.1.mul hn.2)

theorem weight_Ico (a b : ℝ) : Weight (ind (Ico a b)) :=
  weight_ind ((((countable_singleton b).insert a)).mono fun x hx => by
    have h1 := closure_minimal Ico_subset_Icc_self isClosed_Icc (frontier_subset_closure hx)
    by_contra hn
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
    exact hx.2 (interior_maximal Ioo_subset_Ico_self isOpen_Ioo
      ⟨h1.1.lt_of_ne (Ne.symm hn.1), h1.2.lt_of_ne hn.2⟩))

variable {ε δ x : ℝ} {m : ℕ} {u v g : ℝ → ℝ}

/-- Below the depth 2m+5 a rounding at scale m is constant on each cell. -/
theorem rounded_cell (hu : HasEnergyOn u 0 1 1) (hv : Rounded u m v) {k : ℕ}
    (hk : k < 2^(2*m+5)) :
    ∃ a : ℤ, ∀ t ∈ Ico (left (2*m+5) k) (right (2*m+5) k), v t = (a:ℝ) * width m / 8 := by
  obtain ⟨e, i, hl, -, h1, h2⟩ := passing_ancestor (show m ≤ 2*m+5 by omega) hk
    (passes_at_depth hu hk le_rfl)
  obtain ⟨a, ha⟩ := hv.code hl
  exact ⟨a, fun t ht => ha t ⟨h1.trans ht.1, ht.2.trans_le h2⟩⟩

theorem state_integrable (hg : Measurable g) (h1 : ∀ t, |g t| ≤ 1) (ε : ℝ) (s : Finset ℝ)
    (c : ℝ) : IntervalIntegrable (fun t => g (preState ε s t - c)) volume 0 1 := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    (hg.comp ((measurable_preState ε s).sub_const c)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_one]; exact h1 _

theorem realization_sum {ι : Type*} (S : Finset ι) {H : ι → ℝ → ℝ} (ε : ℝ) (s : Finset ℝ)
    (h : ∀ i ∈ S, IntervalIntegrable (H i) volume 0 1) :
    realization ε s (fun t => ∑ i ∈ S, H i t) = ∑ i ∈ S, realization ε s (H i) := by
  unfold realization
  rw [intervalIntegral.integral_finsetSum h, Finset.sum_comm, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_div]

/-- A test against a rounding is a sum of tests against constants on the cells. -/
theorem cell_decomposition {s : Finset ℝ} (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1) {D : Set ℝ}
    (hD : Weight (ind D)) (hg : Measurable g) (h1 : ∀ t, |g t| ≤ 1) {a : ℕ → ℤ}
    (ha : ∀ k < 2^(2*m+5), ∀ t ∈ Ico (left (2*m+5) k) (right (2*m+5) k),
      v t = (a k:ℝ) * width m / 8) :
    realization ε s (fun t => ind D t * g (preState ε s t - v t)) =
      ∑ k ∈ Finset.range (2^(2*m+5)), realization ε s (fun t =>
        ind (D ∩ Ico (left (2*m+5) k) (right (2*m+5) k)) t *
          g (preState ε s t - (a k:ℝ) * width m / 8)) := by
  rw [← realization_sum _ _ _ fun k _ =>
    (weight_inter hD (weight_Ico _ _)).integrable (state_integrable hg h1 ε s _)]
  refine realization_congr hs fun t ht => ?_
  obtain ⟨k, hk, hkt⟩ := level_covers (2*m+5) ht
  change _ = ∑ k ∈ Finset.range (2^(2*m+5)), _
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · simp only [ha k hk t hkt]
    congr 1
    by_cases h : t ∈ D <;> simp only [ind, indicator, mem_inter_iff, h, hkt, and_self, false_and]
  · intro i _ hi
    have : t ∉ D ∩ Ico (left (2*m+5) i) (right (2*m+5) i) := by
      rintro ⟨-, h2⟩
      rcases lt_or_gt_of_ne hi with h | h
      · exact h2.2.not_ge (((left_mono _).monotone h).trans hkt.1)
      · exact hkt.2.not_ge (((left_mono _).monotone h).trans h2.1)
    rw [ind, indicator_of_notMem this, zero_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {τ : Ω → Finset ℝ} {D : Set ℝ}

/-- The null set where a jump leaves [0,1) is dropped once. -/
theorem interior_event (h : MeshLaws P ε τ) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ = 0 ∧ ∀ w ∈ G, ∀ t ∈ τ w, t ∈ Ico (0:ℝ) 1 := by
  let bad := {w | ¬ ∀ t ∈ τ w, t ∈ Ico (0:ℝ) 1}
  have hn : P bad = 0 := ae_iff.mp h.interior
  refine ⟨(toMeasurable P bad)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun w hw => ?_⟩
  · rw [compl_compl, measureReal_def, measure_toMeasurable, hn, ENNReal.toReal_zero]
  · exact Classical.byContradiction fun hb => hw (subset_toMeasurable P bad hb)

/-- One event for all roundings at scale m with values at most K w/8. -/
theorem cell_event (h : MeshLaws P ε τ) (hW : Weight (ind D)) (hD : MeasurableSet D)
    (hδ0 : 0 < δ) (hδ : volume.real (D ∩ Ico 0 1) ≤ δ) (hx : 0 < x)
    (hg : FewBreaks g) (hgm : Measurable g) (hg1 : ∀ t, |g t| ≤ 1) (m K : ℕ) :
    ∃ G : Set Ω, MeasurableSet G ∧
      P.real Gᶜ ≤ 2^(2*m+5) * ((2*K+1) * (2 * exp (-x))) ∧ ∀ w ∈ G,
      (∀ t ∈ τ w, t ∈ Ico (0:ℝ) 1) ∧ ∀ u v, HasEnergyOn u 0 1 1 → Rounded u m v →
      (∀ t ∈ Ico (0:ℝ) 1, |v t| ≤ K * width m / 8) →
      |realization ε (τ w) (fun t => ind D t * g (preState ε (τ w) t - v t))| ≤
        2^(2*m+5) * boundary ε δ x := by
  let I (k : ℕ) := Ico (left (2*m+5) k) (right (2*m+5) k)
  have hsub (k : ℕ) : volume.real (D ∩ I k ∩ Ico 0 1) ≤ δ :=
    (measureReal_mono (by gcongr; exact inter_subset_left)
      ((measure_mono inter_subset_right).trans_lt (by simp)).ne).trans hδ
  choose G h1 h2 h3 using fun (k : ℕ) (a : ℤ) =>
    const_test h (weight_inter hW (weight_Ico _ _)) (hD.inter measurableSet_Ico) hδ0 (hsub k)
      hx hg hg1 m a
  let J := Finset.Icc (-(K:ℤ)) K
  let N := Finset.range (2^(2*m+5))
  obtain ⟨G₀, g1, g2, g3⟩ := interior_event h
  refine ⟨G₀ ∩ ⋂ k ∈ N, ⋂ a ∈ J, G k a, g1.inter (MeasurableSet.biInter N.countable_toSet
    fun k _ => MeasurableSet.biInter J.countable_toSet fun a _ => h1 k a), ?_, ?_⟩
  · have hJ : (J.card : ℝ) = 2*K+1 := by
      simp only [J, Int.card_Icc]
      rw [show ((K:ℤ) + 1 - -(K:ℤ)).toNat = 2*K+1 by omega]
      push_cast; ring
    rw [compl_inter]
    refine (measureReal_union_le _ _).trans ?_
    rw [g2, zero_add, compl_iInter₂]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul N _ ((2*K+1) * (2 * exp (-x))) fun k _ => ?_).trans ?_
    · rw [compl_iInter₂]
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul J _ _ fun a _ => h2 k a).trans (le_of_eq ?_)
      rw [nsmul_eq_mul, hJ]
    · simp [N, nsmul_eq_mul]
  · rintro w ⟨hw0, hw⟩
    have hτ := g3 w hw0
    refine ⟨hτ, fun u v hu hv hb => ?_⟩
    choose a ha using fun k (hk : k < 2^(2*m+5)) => rounded_cell hu hv hk
    let a' (k : ℕ) := if hk : k < 2^(2*m+5) then a k hk else 0
    have ha' (k : ℕ) (hk : k < 2^(2*m+5)) (t : ℝ) (ht : t ∈ I k) :
        v t = (a' k:ℝ) * width m / 8 := by
      simp only [a', hk, dite_true]; exact ha k hk t ht
    rw [cell_decomposition hτ hW hgm hg1 ha']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul N _ (boundary ε δ x) fun k hk => ?_).trans ?_
    · have hk' := Finset.mem_range.mp hk
      refine h3 k (a' k) w (mem_iInter₂.mp (mem_iInter₂.mp hw k hk) (a' k) ?_)
      refine Finset.mem_Icc.mpr (abs_le.mp ?_)
      have hl : left (2*m+5) k ∈ I k := ⟨le_rfl, left_lt_right _ _⟩
      have h4 := hb _ ⟨left_nonneg _ _, (left_lt_right _ _).trans_le (right_le hk')⟩
      have hw := width_pos m
      rw [ha' k hk' _ hl, abs_div, abs_mul, abs_of_pos hw, abs_of_pos (by norm_num : (0:ℝ) < 8)]
        at h4
      have h5 : |(a' k:ℝ)| ≤ K := by
        have := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 8)).mp h4
        exact le_of_mul_le_mul_right this hw
      exact_mod_cast h5
    · simp [N, nsmul_eq_mul]

end OracleCount.SharpCount
