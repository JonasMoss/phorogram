module

public import RegularSecond.Select.Bias

/-! # The bias for every slope in L²

$m^2\|f-f_m\|^2\to A/12$ without a rate. The variation of the slope inside the bins tends to zero,
since continuous functions are dense in L². -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' v : ℝ → ℝ} {A : ℝ} {m j : ℕ}

theorem SlopeL2.sum_wobble_le (h : SlopeL2 v A) (hm : 0 < m) :
    ∑ j ∈ Finset.range m, wobble v m j ≤ A := by
  have h1 := h.sum_sq hm
  have : 0 ≤ (m:ℝ) * ∑ j ∈ Finset.range m, rise v m j ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- The mean is the best constant. -/
theorem SlopeL2.wobble_le (h : SlopeL2 v A) (hm : 0 < m) (j : ℕ) (c : ℝ) :
    wobble v m j ≤ ∫ x in ucell m j, (v x - c) ^ 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have : IsFiniteMeasure (volume.restrict (ucell m j)) :=
    ⟨by simpa using (volume_ucell_ne m j).lt_top⟩
  have i1 := h.integrableOn (volume_ucell_ne m j)
  have i2 : IntegrableOn (fun x => v x ^ 2) (ucell m j) := (h.memLp_ucell m j).integrable_sq
  have i3 : IntegrableOn (fun x => v x ^ 2 - 2 * c * v x) (ucell m j) := i2.sub (i1.const_mul _)
  have e : ∫ x in ucell m j, (v x - c) ^ 2 =
      (∫ x in ucell m j, v x ^ 2) - 2 * c * rise v m j + 1 / m * c ^ 2 := by
    calc _ = ∫ x in ucell m j, (v x ^ 2 - 2 * c * v x + c ^ 2) := by congr 1; ext; ring
      _ = _ := by
        rw [integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _),
          integral_const_mul, setIntegral_const, volume_ucell hm, smul_eq_mul]
        rfl
  rw [h.wobble_eq hm, e]
  have : 0 ≤ 1 / (m:ℝ) * (c - m * rise v m j) ^ 2 := by positivity
  have e2 : 1 / (m:ℝ) * (c - m * rise v m j) ^ 2 =
      1 / m * c ^ 2 - 2 * c * rise v m j + m * rise v m j ^ 2 := by field_simp; ring
  linarith

theorem SlopeL2.wobble_small (h : SlopeL2 v A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∑ j ∈ Finset.range m, wobble v m j ≤ ε := by
  obtain ⟨g, hgs, hg, hgc, hg2⟩ := MemLp.exists_hasCompactSupport_integral_rpow_sub_le
    (p := 2) (by norm_num) (f := v) (μ := volume) (by simpa using h.sq) (ε := ε / 4) (by positivity)
  have hg2' : MemLp g 2 volume := by simpa using hg2
  have hgi : ∫ x, (v x - g x) ^ 2 ≤ ε / 4 := by simpa using hg
  have hu := hgs.uniformContinuous_of_continuous hgc
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp hu (√(ε / 4)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with m hm hm1
  have hm' : (0:ℝ) < m := by exact_mod_cast hm1
  have hmδ : 1 / (m:ℝ) < δ := by
    have : 1 / δ < m := hN.trans_le (by exact_mod_cast hm)
    rw [div_lt_iff₀ hδ] at this
    rw [div_lt_iff₀ hm']; linarith
  have i0 : Integrable (fun x => (v x - g x) ^ 2) := (h.sq.sub hg2').integrable_sq
  have one (j : ℕ) : wobble v m j ≤ 2 * (∫ x in ucell m j, (v x - g x) ^ 2) + 1 / m * (ε / 2) := by
    have : IsFiniteMeasure (volume.restrict (ucell m j)) :=
      ⟨by simpa using (volume_ucell_ne m j).lt_top⟩
    refine (h.wobble_le hm1 j (g (j / m))).trans ?_
    have hle : ∀ x ∈ ucell m j, (v x - g (j / m)) ^ 2 ≤ 2 * (v x - g x) ^ 2 + ε / 2 := by
      intro x hx
      obtain ⟨x1, x2⟩ := (mem_ucell m j x).mp hx
      have hd : dist x (j / m) < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        rw [add_div] at x2; linarith
      have h1 := (hu hd).le
      rw [Real.dist_eq] at h1
      have h2 : (g x - g (j / m)) ^ 2 ≤ ε / 4 := by
        rw [← sq_abs]
        calc _ ≤ √(ε / 4) ^ 2 := by gcongr
          _ = _ := sq_sqrt (by positivity)
      nlinarith [sq_nonneg ((v x - g x) - (g x - g (j / m)))]
    have i1 : IntegrableOn (fun x => 2 * (v x - g x) ^ 2 + ε / 2) (ucell m j) :=
      (i0.integrableOn.const_mul 2).add (integrable_const _)
    calc _ ≤ ∫ x in ucell m j, (2 * (v x - g x) ^ 2 + ε / 2) :=
          setIntegral_mono_on (((h.memLp_ucell m j).sub (memLp_const _)).integrable_sq) i1
            (measurableSet_ucell m j) hle
      _ = _ := by
          rw [integral_add (i0.integrableOn.const_mul 2) (integrable_const _), integral_const_mul,
            setIntegral_const, volume_ucell hm1, smul_eq_mul]
  refine (Finset.sum_le_sum fun j _ => one j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← integral_biUnion_finset _ (fun j _ => measurableSet_ucell m j)
      (fun i _ j _ hij => ucell_disjoint hm1 hij) fun j _ => i0.integrableOn]
  have k1 := (setIntegral_le_integral (s := ⋃ j ∈ Finset.range m, ucell m j) i0
    (.of_forall fun _ => sq_nonneg _)).trans hgi
  have k2 : (m:ℝ) * (1 / m * (ε / 2)) = ε / 2 := by field_simp
  rw [k2]; linarith

/-- The bin masses have total variation O(1/m). -/
theorem SlopeL2.sum_jump (h : SlopeL2 v A) (hp : Prim f v) (m : ℕ) :
    ∑ j ∈ Finset.range m, |pr f (m + 1) (j + 1) - pr f (m + 1) j| ≤ 2 * (1 + A) / (m + 1 : ℕ) := by
  set M := m + 1 with hM
  have hM0 : 0 < M := m.succ_pos
  have hM' : (0:ℝ) < M := by exact_mod_cast hM0
  let w (j : ℕ) : ℝ := ∫ x in ucell M j, |v x|
  have hw (j) : 0 ≤ w j := integral_nonneg fun _ => abs_nonneg _
  have hvi (S : Set ℝ) (hS : volume S ≠ ⊤) : IntegrableOn (fun x => |v x|) S :=
    (h.integrableOn hS).abs
  have one (j : ℕ) (hj : j ∈ Finset.range m) :
      |pr f M (j + 1) - pr f M j| ≤ (w j + w (j + 1)) / M := by
    have hj' : j + 1 < M := by have := Finset.mem_range.mp hj; omega
    have hfi (k) (hk : k < M) : IntegrableOn f (ucell M k) :=
      (hp.integrableOn h).mono_set ((ucell_subset hM0 hk).trans Ioc_subset_Icc_self)
    have hsh := setIntegral_shift (m := M) f j 1
    rw [Nat.cast_one] at hsh
    have hfs : IntegrableOn (fun x => f (x + 1 / M)) (ucell M j) := by
      have k := (measurePreserving_add_right volume (1 / (M:ℝ))).integrableOn_comp_preimage
        (MeasurableEquiv.addRight (1 / (M:ℝ))).measurableEmbedding (f := f) (s := ucell M (j + 1))
      have e : (fun x => x + 1 / (M:ℝ)) ⁻¹' ucell M (j + 1) = ucell M j := by
        ext x
        have := ucell_shift (m := M) j 1 x
        rwa [Nat.cast_one] at this
      rw [e] at k
      exact k.mpr (hfi _ hj')
    rw [pr_eq, pr_eq, ← hsh, ← integral_sub hfs (hfi j (by omega))]
    have hb : ∀ x ∈ ucell M j, ‖f (x + 1 / M) - f x‖ ≤ w j + w (j + 1) := by
      intro x hx
      obtain ⟨x1, x2⟩ := (mem_ucell M j x).mp hx
      have hxI := Ioc_subset_Icc_self (ucell_subset hM0 (by omega : j < M) hx)
      have hx2 : x + 1 / M ∈ ucell M (j + 1) := by
        have := (ucell_shift (m := M) j 1 x).mpr hx
        rwa [Nat.cast_one] at this
      have hle : x ≤ x + 1 / M := by have : 0 < 1 / (M:ℝ) := by positivity
                                     linarith
      have hyI := Ioc_subset_Icc_self (ucell_subset hM0 hj' hx2)
      have e : f (x + 1 / M) - f x = ∫ t in Ioc x (x + 1 / M), v t := by
        rw [hp x hxI, hp _ hyI, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
          (h.intervalIntegrable _ _) (h.intervalIntegrable _ _), intervalIntegral.integral_of_le hle]
      have hsub : Ioc x (x + 1 / M) ⊆ ucell M j ∪ ucell M (j + 1) := by
        intro t ht
        have h2 := ((mem_ucell M (j + 1) _).mp hx2).2
        rcases le_or_gt t ((j + 1) / M) with h3 | h3
        · exact .inl ((mem_ucell M j t).mpr ⟨x1.trans ht.1, h3⟩)
        · exact .inr ((mem_ucell M (j + 1) t).mpr ⟨by push_cast; exact h3, ht.2.trans h2⟩)
      rw [e]
      refine (norm_integral_le_integral_norm _).trans ?_
      have k1 := hvi _ (volume_ucell_ne M j)
      have k2 := hvi _ (volume_ucell_ne M (j + 1))
      refine (setIntegral_mono_set (k1.union k2) (.of_forall fun _ => abs_nonneg _)
        hsub.eventuallySubset).trans (le_of_eq ?_)
      exact setIntegral_union (ucell_disjoint hM0 (by omega)) (measurableSet_ucell _ _) k1 k2
    have := norm_setIntegral_le_of_norm_le_const (volume_ucell_ne M j).lt_top hb
    rw [volume_ucell hM0, Real.norm_eq_abs] at this
    rwa [mul_one_div] at this
  have hsum {I : Finset ℕ} (hI : I ⊆ Finset.range M) : ∑ j ∈ I, w j ≤ 1 + A := by
    have hw1 (j) : w j ≤ 1 / M + ∫ x in ucell M j, v x ^ 2 := by
      have : IsFiniteMeasure (volume.restrict (ucell M j)) :=
        ⟨by simpa using (volume_ucell_ne M j).lt_top⟩
      have i2 : IntegrableOn (fun x => v x ^ 2) (ucell M j) := (h.memLp_ucell M j).integrable_sq
      calc _ ≤ ∫ x in ucell M j, (1 + v x ^ 2) := by
            refine integral_mono (hvi _ (volume_ucell_ne M j)) ((integrable_const _).add i2) fun x => ?_
            change |v x| ≤ 1 + v x ^ 2
            rw [← sq_abs]; nlinarith [sq_nonneg (|v x| - 1)]
        _ = _ := by
            rw [integral_add (integrable_const _) i2, setIntegral_const, volume_ucell hM0, smul_eq_mul,
              mul_one]
    refine (Finset.sum_le_sum fun j _ => hw1 j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have k1 := h.sum_energy hM0 hI
    have k2 : (I.card : ℝ) * (1 / M) ≤ 1 := by
      have : (I.card : ℝ) ≤ M := by exact_mod_cast (Finset.card_le_card hI).trans_eq (by simp)
      rw [mul_one_div]; exact (div_le_one hM').mpr this
    linarith
  refine (Finset.sum_le_sum one).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  gcongr
  have a1 := hsum (I := Finset.range m) (Finset.range_mono (by omega))
  have a2 : ∑ j ∈ Finset.range m, w (j + 1) ≤ 1 + A := by
    refine le_trans ?_ (hsum (Finset.Subset.refl _))
    rw [hM, Finset.sum_range_succ']
    linarith [hw 0]
  linarith

/-- The bias with the variation of the slope as error, for each s > 0. -/
theorem UnitH1.bias_free (hf : UnitH1 f f') (h : SlopeL2 v (slopeEnergy f')) (hp : Prim f v)
    (hm : 0 < m) {s : ℝ} (hs : 0 < s) : |bias f (1 / m) 0 - slopeEnergy f' / (12 * m ^ 2)| ≤
      (slopeEnergy f' / s + (s + 2) * ∑ j ∈ Finset.range m, wobble v m j) / m ^ 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 := h.sum_sq hm
  set A := slopeEnergy f'
  set R := ∑ j ∈ Finset.range m, rise v m j ^ 2
  set V := ∑ j ∈ Finset.range m, wobble v m j
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => wobble_nonneg _ _ _
  have h3 : |bias f (1 / m) 0 - R / (12 * m)| ≤ R / (m * s) + (s + 1) * V / m ^ 2 := by
    rw [bias_eq_bins hf hm, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj =>
      bin_bias_free h hp hm (Finset.mem_range.mp hj) hs).trans (le_of_eq ?_))
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
  have hR : R = (A - V) / m := by rw [← h1]; field_simp
  have h4 : |R / (12 * m) - A / (12 * m ^ 2)| ≤ V / m ^ 2 := by
    have e : R / (12 * m) - A / (12 * (m:ℝ) ^ 2) = -(V / (12 * m ^ 2)) := by
      rw [hR]; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    gcongr; nlinarith [sq_nonneg (m:ℝ)]
  have h5 : R / (m * s) ≤ A / s / m ^ 2 := by
    rw [hR, div_div, div_div, show (m:ℝ) * (m * s) = s * m ^ 2 by ring]
    gcongr; linarith
  calc _ ≤ |bias f (1 / m) 0 - R / (12 * m)| + |R / (12 * m) - A / (12 * m ^ 2)| := abs_sub_le _ _ _
    _ ≤ A / s / m ^ 2 + (s + 1) * V / m ^ 2 + V / m ^ 2 := by linarith
    _ = _ := by ring

/-- **P1 for every density in H¹[0,1].** -/
theorem UnitH1.bias_limit (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop,
    |bias f (1 / m) 0 - slopeEnergy f' / (12 * m ^ 2)| ≤ ε / m ^ 2 := by
  obtain ⟨v, h, hp⟩ := hf.slopeData
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  set A := slopeEnergy f'
  have hs : 0 < 2 * A / ε := by positivity
  filter_upwards [h.wobble_small (show 0 < ε / 2 / (2 * A / ε + 2) by positivity),
    eventually_ge_atTop 1] with m h1 hm
  refine (hf.bias_free h hp hm hs).trans ?_
  gcongr
  rw [le_div_iff₀ (by positivity)] at h1
  have : A / (2 * A / ε) = ε / 2 := by field_simp
  change A / (2 * A / ε) + _ ≤ _
  linarith

theorem UnitH1.bias_upper (hf : UnitH1 f f') : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    0 ≤ bias f (1 / m) 0 ∧ bias f (1 / m) 0 ≤ C / m ^ 2 := by
  obtain ⟨v, h, hp⟩ := hf.slopeData
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  refine ⟨5 * slopeEnergy f', by positivity, fun m hm => ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 := (abs_le.mp (hf.bias_free h hp hm one_pos)).2
  have h2 := h.sum_wobble_le hm
  set A := slopeEnergy f'
  have h3 : A / (12 * (m:ℝ) ^ 2) ≤ A / m ^ 2 := by gcongr; nlinarith [sq_nonneg (m:ℝ)]
  have h4 : (A / 1 + (1 + 2) * ∑ j ∈ Finset.range m, wobble v m j) / (m:ℝ) ^ 2 ≤ 4 * A / m ^ 2 := by
    gcongr; linarith
  have e : 5 * A / (m:ℝ) ^ 2 = 4 * A / m ^ 2 + A / m ^ 2 := by ring
  linarith

end OracleCount.RegularSecond
