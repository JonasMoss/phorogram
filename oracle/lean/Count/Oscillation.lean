module

public import Count.Mesh

/-! Oscillation of a compensated Poisson process on a window of length d.
Time in this file is the fraction of the window elapsed, in [0,1]. -/

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω : Type*} {ε d : ℝ} {X : ℕ → ℕ → Ω → ℕ}

def windowRate (ε d : ℝ) (n : ℕ) (_ : ℕ) : ℝ≥0 := (d / ((n : ℝ) * ε ^ 2)).toNNReal

def constantJump (ε : ℝ) : Policy := fun _ _ => ε

/-- At every mesh point the raw count sum equals the count path exactly. -/
lemma window_mesh {n k : ℕ} {N : ℝ → ℝ} {w : Ω} (hn : 0 < n) (hk : k ≤ n)
    (he : 0 < ε) (hd : 0 < d) (h0 : N 0 = 0)
    (hX : ∀ i < n, (X n i w : ℝ) = N (((i + 1 : ℕ) : ℝ) / n) - N ((i:ℝ)/n)) :
    compensated (windowRate ε d n) (constantJump ε) (X n) k w =
      ε * N ((k:ℝ)/n) - d * ((k:ℝ)/n) / ε ∧
    varianceSum (windowRate ε d n) (constantJump ε) (X n) k w ≤ d := by
  have hr (i : ℕ) : (windowRate ε d n i : ℝ) = d / ((n:ℝ) * ε ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  have hs : ∑ i ∈ Finset.range k, (X n i w : ℝ) = N ((k:ℝ)/n) := by
    refine Eq.trans (Finset.sum_congr rfl (fun i hi => hX i
      ((Finset.mem_range.mp hi).trans_le hk))) ?_
    simpa [h0] using Finset.sum_range_sub (fun i : ℕ => N ((i:ℝ)/n)) k
  constructor
  · unfold compensated constantJump
    simp_rw [hr, ← Finset.mul_sum, Finset.sum_sub_distrib, hs, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp
  · unfold varianceSum constantJump
    simp_rw [hr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    exact_mod_cast hk

lemma mesh_detects {N : ℝ → ℝ} {z : ℝ} (he : 0 < ε) (hd : 0 < d)
    (hN : MonotoneOn N (Icc (0:ℝ) 1)) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (h : z < |ε * N t - d * t / ε|) :
    ∀ᶠ n : ℕ in atTop, ∃ k ≤ n, z ≤ |ε * N ((k:ℝ)/n) - d * ((k:ℝ)/n) / ε| := by
  have hlim : Tendsto (fun n : ℕ => z + d * (1 / (n:ℝ)) / ε) atTop (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add
      (((tendsto_one_div_atTop_nhds_zero_nat).const_mul d).div_const ε)
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_lt_const h] with n hn hgap
  let j := meshTag n t
  obtain ⟨hj, hl, hu⟩ := meshTag_spec hn ht
  let l := (j:ℝ) / n
  let u := ((j:ℝ) + 1) / n
  have hu1 : u ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℝ) < n)).mpr
    exact_mod_cast hj
  have hl0 : 0 ≤ l := by unfold l; positivity
  have hdiff : d * u / ε = d * l / ε + d * (1 / (n:ℝ)) / ε := by unfold u l; ring
  have htu := mul_le_mul_of_nonneg_left (hN (Ioc_subset_Icc_self ht)
    ⟨ht.1.le.trans hu, hu1⟩ hu) he.le
  have hlt := mul_le_mul_of_nonneg_left (hN ⟨hl0, hl.le.trans ht.2⟩
    (Ioc_subset_Icc_self ht) hl.le) he.le
  have hdu := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hd.le) he.le
  have hdl := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl.le hd.le) he.le
  rw [lt_abs] at hgap
  rcases hgap with hpos | hneg
  · refine ⟨j+1, hj, ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    apply le_trans _ (le_abs_self _)
    linarith only [hpos, htu, hdl, hdiff]
  · refine ⟨j, hj.le, ?_⟩
    apply le_trans _ (neg_le_abs _)
    linarith only [hneg, hlt, hdu, hdiff]

/-- A continuous-time maximal bound, with no measurability requirement on
the supremum. The count path may be evaluated in either time direction
provided it is cumulative in that direction and has the stated mesh laws. -/
theorem poisson_window_oscillation [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → ℝ → ℝ} {x : ℝ}
    (he : 0 < ε) (hd : 0 < d) (hp : 0 < x)
    (hx : ∀ n k, k < n → Measurable (X n k))
    (hlaw : ∀ n k, k < n → P.map (X n k) = poissonMeasure (windowRate ε d n k))
    (hi : ∀ n, iIndepFun (fun k : Fin n => X n k.val) P)
    (hpath : ∀ᵐ w ∂P, N w 0 = 0 ∧ MonotoneOn (N w) (Icc (0:ℝ) 1) ∧
      ∀ n i, i < n → (X n i w : ℝ) = N w (((i + 1 : ℕ) : ℝ) / n) - N w ((i:ℝ)/n)) :
    P.real {w | ∃ t ∈ Icc (0:ℝ) 1, √(2 * d * x) + 2 * ε * x / 3 <
      |ε * N w t - d * t / ε|} ≤ 2 * exp (-x) := by
  have hb (n i : ℕ) (_ : i < n) (u : Fin i → ℕ) : |constantJump ε i u| ≤ ε :=
    (abs_of_pos he).le
  refine measureReal_eventually_le _ (by positivity) (fun n =>
    poisson_max_bernstein (hx n) (hlaw n) (hi n) (hb n) he.le hd hp) ?_
  filter_upwards [hpath] with w hw
  rintro ⟨t, ht, h⟩
  have ht' : 0 < t := by
    refine ht.1.lt_of_ne fun h0 => ?_
    rw [← h0, hw.1, mul_zero, mul_zero, zero_div, sub_zero, abs_zero] at h
    exact h.not_ge (by positivity)
  filter_upwards [eventually_gt_atTop 0, mesh_detects he hd hw.2.1 ⟨ht', ht.2⟩ h] with n hn hmesh
  obtain ⟨k, hk, hk'⟩ := hmesh
  obtain ⟨heq, hv⟩ := window_mesh hn hk he hd hw.1 (hw.2.2 n)
  exact ⟨k, hk, heq.symm ▸ hk', hv⟩

end OracleCount
