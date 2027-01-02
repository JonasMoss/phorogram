module

public import RegularSecond.Select.Slope

/-! # Bin probabilities at distance l

$p_{j+l}-p_j$ is $lh\int_{I_j}f'$ up to an error whose squares sum to $O(h^4)$, and
$\int_If'^2\le C\sqrt h$ for each bin. The latter replaces (F1) of the paper proof. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {v f : ℝ → ℝ} {A C : ℝ} {m j k l : ℕ}

/-- f is a primitive of v on [0,1]. -/
def Prim (f v : ℝ → ℝ) : Prop := ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, v t

theorem SlopeL2.intervalIntegrable (h : SlopeL2 v A) (a b : ℝ) : IntervalIntegrable v volume a b :=
  ⟨h.integrableOn measure_Ioc_lt_top.ne, h.integrableOn measure_Ioc_lt_top.ne⟩

theorem Prim.continuousOn (hp : Prim f v) (h : SlopeL2 v A) : ContinuousOn f (Icc 0 1) :=
  (continuous_const.add (intervalIntegral.continuous_primitive h.intervalIntegrable 0)).continuousOn.congr hp

theorem Prim.integrableOn (hp : Prim f v) (h : SlopeL2 v A) : IntegrableOn f (Icc 0 1) :=
  (hp.continuousOn h).integrableOn_Icc

theorem Prim.sub (hp : Prim f v) (h : SlopeL2 v A) {x T : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hT : 0 ≤ T) (hxT : x + T ≤ 1) : f (x + T) - f x = ∫ s in Icc 0 T, v (x + s) := by
  rw [hp x hx, hp (x + T) ⟨by linarith [hx.1], hxT⟩, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (h.intervalIntegrable _ _) (h.intervalIntegrable _ _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_add_left (fun s => v s) x, add_zero]

theorem Slope.memLp_box (h : Slope v A C) (S : Set ℝ) (T : ℝ) :
    MemLp (fun p : ℝ × ℝ => v (p.1 + p.2) - v p.1) 2 (volume.restrict (S ×ˢ Icc 0 T)) := by
  refine (h.memLp_pair T).mono_measure ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact Measure.prod_mono Measure.restrict_le_self le_rfl

/-- The error of the approximation by the slope on the same bin. -/
def slip (f v : ℝ → ℝ) (m l j : ℕ) : ℝ := pr f m (j + l) - pr f m j - l / m * rise v m j

theorem slip_eq (h : Slope v A C) (hp : Prim f v) (hm : 0 < m) (hj : j + l < m) :
    slip f v m l j = ∫ p in ucell m j ×ˢ Icc (0:ℝ) (l / m), (v (p.1 + p.2) - v p.1) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set S := ucell m j
  have hT : (0:ℝ) ≤ l / m := by positivity
  have hfin : volume (S ×ˢ Icc (0:ℝ) (l / m)) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (volume_ucell_ne m j) (by simp)
  have : IsFiniteMeasure (volume.restrict (S ×ˢ Icc (0:ℝ) (l / m))) := ⟨by simpa using hfin.lt_top⟩
  have hi := (h.memLp_box S (l / m)).integrable one_le_two
  have hsub (x : ℝ) (hx : x ∈ S) : x ∈ Icc (0:ℝ) 1 ∧ x + l / m ≤ 1 :=
    ⟨Ioc_subset_Icc_self (ucell_subset hm (by omega) hx),
      (ucell_subset hm hj ((ucell_shift j l x).mpr hx)).2⟩
  have i1 : IntegrableOn f S := (hp.integrableOn h.toSlopeL2).mono_set fun x hx => (hsub x hx).1
  have i2 : IntegrableOn (fun x => f (x + l / m)) S := by
    have h1 : IntegrableOn f (ucell m (j + l)) := (hp.integrableOn h.toSlopeL2).mono_set
      ((ucell_subset hm hj).trans Ioc_subset_Icc_self)
    have h2 := ((measurePreserving_add_right volume ((l:ℝ) / m)).integrableOn_comp_preimage
      (measurableEmbedding_addRight _)).mpr h1
    refine h2.mono_set fun x hx => (ucell_shift j l x).mpr hx
  have i3 := h.integrableOn (volume_ucell_ne m j)
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [Measure.volume_eq_prod] at hi)]
  calc _ = ∫ x in S, (f (x + l / m) - f x - l / m * v x) := by
        have i4 := i2.sub i1
        simp only [Pi.sub_def] at i4
        rw [integral_sub i4 (i3.const_mul _), integral_sub i2 i1, integral_const_mul]
        simp only [S]
        rw [setIntegral_shift f j l]
        rfl
    _ = _ := by
        refine setIntegral_congr_fun (measurableSet_ucell m j) fun x hx => ?_
        obtain ⟨h1, h2⟩ := hsub x hx
        have h3 : IntegrableOn (fun s => v (x + s)) (Icc 0 (l / m)) := by
          rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hT]
          have := (h.intervalIntegrable x (x + l / m)).comp_add_left (c := x)
          simpa using this
        have h4 : ∫ s in Icc (0:ℝ) (l / m), (v (x + s) - v x) =
            (∫ s in Icc (0:ℝ) (l / m), v (x + s)) - l / m * v x := by
          rw [integral_sub h3 (integrableOn_const (by simp)), setIntegral_const,
            Real.volume_real_Icc_of_le hT, sub_zero, smul_eq_mul]
        simp only
        rw [h4, hp.sub h.toSlopeL2 h1 hT h2]

theorem Slope.sum_slip (h : Slope v A C) (hp : Prim f v) (hm : 0 < m) (l : ℕ) :
    ∑ j ∈ Finset.range (m - l), slip f v m l j ^ 2 ≤ C * l ^ 3 / m ^ 4 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hT : (0:ℝ) ≤ l / m := by positivity
  have h1 (j : ℕ) (hj : j ∈ Finset.range (m - l)) : slip f v m l j ^ 2 ≤
      l / m ^ 2 * ∫ p in ucell m j ×ˢ Icc (0:ℝ) (l / m), pairSq v p := by
    have hj' := Finset.mem_range.mp hj
    rw [slip_eq h hp hm (by omega)]
    have hfin : volume (ucell m j ×ˢ Icc (0:ℝ) (l / m)) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (volume_ucell_ne m j) (by simp)
    refine (sq_setIntegral_le hfin (h.memLp_box _ _)).trans (le_of_eq ?_)
    rw [Measure.volume_eq_prod, measureReal_prod_prod, volume_ucell hm, Real.volume_real_Icc_of_le hT]
    congr 1
    field_simp; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have := h.sum_pairs_le hT (Finset.range (m - l))
    (S := fun j => ucell m j ×ˢ Icc (0:ℝ) (l / m))
    (fun j _ => (measurableSet_ucell m j).prod measurableSet_Icc) (fun j hj p hp => ?_)
    fun i _ j _ hij => ?_
  · calc _ ≤ l / (m:ℝ) ^ 2 * (C * (l / m) ^ 2) := by gcongr
      _ = _ := by field_simp
  · have hj' := Finset.mem_range.mp hj
    have h2 := ucell_subset hm (by omega : j < m) hp.1
    have h3 := (ucell_subset hm (by omega : j + l < m) ((ucell_shift j l p.1).mpr hp.1)).2
    exact ⟨hp.2.1, hp.2.2, h2.1, by linarith [hp.2.2]⟩
  · exact Set.disjoint_left.mpr fun p hp hq =>
      Set.disjoint_left.mp (ucell_disjoint hm hij) hp.1 hq.1

/-- Shift differences over bins that stay inside [0,1]. -/
theorem Slope.shift_bins (h : Slope v A C) (hm : 0 < m) (hl : 0 < l) (hlm : l ≤ m) :
    ∑ j ∈ Finset.range (m - l), ∫ x in ucell m j, (v (x + l / m) - v x) ^ 2 ≤ C * (l / m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hT : (l:ℝ) / m ∈ Ioc (0:ℝ) 1 := ⟨by positivity, (div_le_one hm').mpr (by exact_mod_cast hlm)⟩
  have hi : Integrable fun x => (v (x + l / m) - v x) ^ 2 :=
    ((h.sq.comp_measurePreserving (measurePreserving_add_right volume ((l:ℝ) / m))).sub
      h.sq).integrable_sq
  rw [← integral_biUnion_finset _ (fun j _ => measurableSet_ucell m j)
    (fun i _ j _ hij => ucell_disjoint hm hij) fun j _ => hi.integrableOn]
  refine (setIntegral_mono_set hi.integrableOn (.of_forall fun _ => sq_nonneg _)
    (iUnion₂_subset fun j hj x hx => ?_).eventuallySubset).trans (h.shift _ hT)
  have hj' := Finset.mem_range.mp hj
  exact ⟨(ucell_subset hm (by omega) hx).1, by
    linarith [(ucell_subset hm (by omega : j + l < m) ((ucell_shift j l x).mpr hx)).2]⟩

theorem SlopeL2.rise_sq (h : SlopeL2 v A) (hm : 0 < m) (j : ℕ) :
    rise v m j ^ 2 ≤ 1 / m * ∫ x in ucell m j, v x ^ 2 := by
  have := sq_setIntegral_le (volume_ucell_ne m j) (h.memLp_ucell m j)
  rwa [volume_ucell hm] at this

theorem Slope.sum_rise (h : Slope v A C) (hm : 0 < m) (l : ℕ) :
    ∑ j ∈ Finset.range (m - l), (rise v m (j + l) - rise v m j) ^ 2 ≤ C * l / m ^ 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  rcases le_or_gt l m with hlm | hlm
  swap
  · rw [Nat.sub_eq_zero_of_le hlm.le]; simpa using div_nonneg (mul_nonneg h.pos (Nat.cast_nonneg l)) (sq_nonneg (m:ℝ))
  have h1 (j : ℕ) : (rise v m (j + l) - rise v m j) ^ 2 ≤
      1 / m * ∫ x in ucell m j, (v (x + l / m) - v x) ^ 2 := by
    have k1 : MemLp (fun x => v (x + l / m)) 2 volume :=
      h.sq.comp_measurePreserving (measurePreserving_add_right volume ((l:ℝ) / m))
    have k2 := (k1.sub h.sq).restrict (ucell m j)
    have k3 := sq_setIntegral_le (volume_ucell_ne m j) k2
    have : IsFiniteMeasure (volume.restrict (ucell m j)) :=
      ⟨by simpa using (volume_ucell_ne m j).lt_top⟩
    have e : ∫ x in ucell m j, ((fun x => v (x + l / m)) - v) x = rise v m (j + l) - rise v m j := by
      simp only [Pi.sub_apply]
      rw [integral_sub ((k1.restrict _).integrable one_le_two) (h.integrableOn (volume_ucell_ne m j)),
        setIntegral_shift v j l]
      rfl
    rw [e, volume_ucell hm] at k3
    exact k3
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [← Finset.mul_sum]
  calc _ ≤ 1 / (m:ℝ) * (C * (l / m)) := by gcongr; exact h.shift_bins hm hl hlm
    _ = _ := by field_simp

theorem SlopeL2.energy_nonneg (h : SlopeL2 v A) : 0 ≤ A :=
  h.energy ▸ integral_nonneg fun _ => sq_nonneg _

theorem SlopeL2.sum_energy (h : SlopeL2 v A) (hm : 0 < m) {I : Finset ℕ} (hI : I ⊆ Finset.range m) :
    ∑ j ∈ I, ∫ x in ucell m j, v x ^ 2 ≤ A := by
  rw [← integral_biUnion_finset _ (fun j _ => measurableSet_ucell m j)
    (fun i _ j _ hij => ucell_disjoint hm hij) fun j _ => h.sq.integrable_sq.integrableOn,
    ← h.energy]
  exact setIntegral_mono_set h.sq.integrable_sq.integrableOn (.of_forall fun _ => sq_nonneg _)
    (show ⋃ j ∈ I, ucell m j ⊆ Ioc 0 1 from
      iUnion₂_subset fun j hj => ucell_subset hm (Finset.mem_range.mp (hI hj))).eventuallySubset

theorem Slope.neighbour (h : Slope v A C) (hm : 0 < m) (hk : 0 < k) (hj : j + k < m) :
    (∫ x in ucell m j, v x ^ 2) ≤ 2 * (C * (k / m)) + 2 * ∫ x in ucell m (j + k), v x ^ 2 ∧
    (∫ x in ucell m (j + k), v x ^ 2) ≤ 2 * (C * (k / m)) + 2 * ∫ x in ucell m j, v x ^ 2 := by
  have k1 : MemLp (fun x => v (x + k / m)) 2 volume :=
    h.sq.comp_measurePreserving (measurePreserving_add_right volume ((k:ℝ) / m))
  have i1 : IntegrableOn (fun x => v (x + k / m) ^ 2) (ucell m j) := k1.integrable_sq.integrableOn
  have i2 : IntegrableOn (fun x => (v (x + k / m) - v x) ^ 2) (ucell m j) :=
    (k1.sub h.sq).integrable_sq.integrableOn
  have i3 : IntegrableOn (fun x => v x ^ 2) (ucell m j) := h.sq.integrable_sq.integrableOn
  have h1 : ∫ x in ucell m j, (v (x + k / m) - v x) ^ 2 ≤ C * (k / m) :=
    (Finset.single_le_sum (f := fun j => ∫ x in ucell m j, (v (x + k / m) - v x) ^ 2)
      (fun i _ => integral_nonneg fun _ => sq_nonneg _)
      (Finset.mem_range.mpr (by omega : j < m - k))).trans (h.shift_bins hm hk (by omega))
  rw [← setIntegral_shift (fun x => v x ^ 2) j k]
  constructor
  · calc _ ≤ ∫ x in ucell m j, (2 * (v (x + k / m) - v x) ^ 2 + 2 * v (x + k / m) ^ 2) :=
          integral_mono i3 ((i2.const_mul 2).add (i1.const_mul 2)) fun x => by
            simp only; nlinarith [sq_nonneg (v (x + k / m) - v x + v (x + k / m))]
      _ ≤ _ := by
        rw [integral_add (i2.const_mul 2) (i1.const_mul 2), integral_const_mul, integral_const_mul]
        linarith
  · calc _ ≤ ∫ x in ucell m j, (2 * (v (x + k / m) - v x) ^ 2 + 2 * v x ^ 2) :=
          integral_mono i1 ((i2.const_mul 2).add (i3.const_mul 2)) fun x => by
            simp only; nlinarith [sq_nonneg (v (x + k / m) - v x - v x)]
      _ ≤ _ := by
        rw [integral_add (i2.const_mul 2) (i3.const_mul 2), integral_const_mul, integral_const_mul]
        linarith

/-- **One bin** has energy $O(\sqrt h)$: average over $\sqrt m$ neighbours. -/
theorem Slope.bin_energy (h : Slope v A C) (hm : 0 < m) (hj : j < m) :
    ∫ x in ucell m j, v x ^ 2 ≤ 4 * (A + C) / √m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hA := h.energy_nonneg
  have hC := h.pos
  have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hm'
  set y := fun i => ∫ x in ucell m i, v x ^ 2
  have hy (i : ℕ) : 0 ≤ y i := integral_nonneg fun _ => sq_nonneg _
  change y j ≤ _
  rcases lt_or_ge m 4 with h4 | h4
  · have h1 : y j ≤ A := by
      simpa using h.sum_energy hm (I := {j}) (by simpa using hj)
    have h2 : √(m:ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : (m:ℝ) < 4 := by exact_mod_cast h4
      linarith
    rw [le_div_iff₀ hs]
    nlinarith [hy j]
  set N := Nat.sqrt m
  have n1 : N * N ≤ m := Nat.sqrt_le m
  have n2 : 2 ≤ N := by
    rw [Nat.le_sqrt]; omega
  have n3 : √(m:ℝ) ≤ 2 * N := by
    have h1 : m < (N + 1) * (N + 1) := Nat.lt_succ_sqrt m
    have h2 : (m:ℝ) ≤ ((N:ℝ) + 1) ^ 2 := by
      have : (m:ℝ) < ((N:ℝ) + 1) * (N + 1) := by exact_mod_cast h1
      nlinarith
    have h3 : (2:ℝ) ≤ N := by exact_mod_cast n2
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩).trans (by linarith)
  have n4 : 2 * N ≤ m := by nlinarith
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have key : N * y j ≤ 2 * C + 2 * A := by
    have hb : ∃ g : ℕ → ℕ, Set.InjOn g (Finset.Icc 1 N) ∧ (∀ k ∈ Finset.Icc 1 N, g k < m) ∧
        ∀ k ∈ Finset.Icc 1 N, y j ≤ 2 * (C * (k / m)) + 2 * y (g k) := by
      by_cases hc : j + N < m
      · refine ⟨fun k => j + k, fun a _ b _ hab => by simpa using hab, fun k hk => ?_,
          fun k hk => ?_⟩
        · have := Finset.mem_Icc.mp hk; dsimp only; omega
        · have := Finset.mem_Icc.mp hk
          exact (h.neighbour hm (by omega) (by omega)).1
      · refine ⟨fun k => j - k, fun a ha b hb hab => ?_, fun k hk => by dsimp only; omega,
          fun k hk => ?_⟩
        · have h1 := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
          have h2 := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
          dsimp only at hab; omega
        · have := Finset.mem_Icc.mp hk
          have h1 := (h.neighbour (j := j - k) hm (by omega : 0 < k) (by omega)).2
          rwa [Nat.sub_add_cancel (by omega)] at h1
    obtain ⟨g, g1, g2, g3⟩ := hb
    have s1 := Finset.sum_le_sum g3
    have s2 : ∑ k ∈ Finset.Icc 1 N, y (g k) ≤ A := by
      rw [← Finset.sum_image g1]
      refine h.sum_energy hm fun i hi => ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (g2 k hk)
    have s3 : ∑ k ∈ Finset.Icc 1 N, 2 * (C * ((k:ℝ) / m)) ≤ 2 * C := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 N, 2 * (C * ((N:ℝ) / m)) := Finset.sum_le_sum fun k hk => by
            have : (k:ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hk).2
            gcongr
        _ = 2 * C * ((N:ℝ) * N / m) := by simp; ring
        _ ≤ 2 * C * 1 := by
            gcongr
            exact (div_le_one hm').mpr (by exact_mod_cast n1)
        _ = _ := mul_one _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum (a := 2) (f := fun k => y (g k))] at s1
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at s1
    linarith
  rw [le_div_iff₀ hs]
  calc _ ≤ y j * (2 * N) := by gcongr
    _ ≤ _ := by linarith

end OracleCount.RegularSecond
