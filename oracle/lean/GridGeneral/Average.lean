module

public import GridGeneral.CellLimit

/-! # The average over the blocks of m cells

`cell_average` is Lemma A2(b) of the note. The blocks have width w = m D and there are ⌊1/w⌋ of
them in [0,1]. One bin per block gives a dominating function whose integrals converge, so Pratt's
lemma applies. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n m : ℕ} {x w : ℝ}

/-! ### Step functions on blocks of width w -/

/-- The function with value F J on the block J < N of width w, and zero after the last block. -/
def stepFn (F : ℕ → ℝ) (w : ℝ) (N : ℕ) (x : ℝ) : ℝ := if ⌊x / w⌋₊ < N then F ⌊x / w⌋₊ else 0

theorem stepFn_measurable (F : ℕ → ℝ) (w : ℝ) (N : ℕ) : Measurable (stepFn F w N) :=
  (measurable_from_nat (f := fun J => if J < N then F J else 0)).comp
    (Nat.measurable_floor.comp (measurable_id.div_const _))

theorem stepFn_integrable (F : ℕ → ℝ) (w : ℝ) (N : ℕ) : Integrable (stepFn F w N) unitVol := by
  refine Integrable.of_bound (stepFn_measurable F w N).aestronglyMeasurable
    (∑ J ∈ Finset.range N, |F J|) (Eventually.of_forall fun x => ?_)
  unfold stepFn
  split_ifs with h
  · exact Finset.single_le_sum (f := fun J => |F J|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr h)
  · rw [norm_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The integral of a step function is w times the sum of its values. -/
theorem stepFn_integral (F : ℕ → ℝ) (hw : 0 < w) {N : ℕ} (hN : N * w ≤ 1) :
    ∫ x, stepFn F w N x ∂unitVol = w * ∑ J ∈ Finset.range N, F J := by
  let z (J : ℕ) : ℝ := J * w
  have hz (J : ℕ) : z J ≤ z (J+1) := by simp only [z]; push_cast; nlinarith
  have hc (J : ℕ) (hJ : J < N) :
      ∀ᵐ x, x ∈ uIoc (z J) (z (J+1)) → stepFn F w N x = F J := by
    filter_upwards [Measure.ae_ne volume (z (J+1))] with x hne hx
    rw [uIoc_of_le (hz J)] at hx
    have h2 := hx.2.lt_of_ne hne
    simp only [z] at hx h2
    push_cast at h2
    have h3 : ⌊x / w⌋₊ = J := by
      rw [Nat.floor_eq_iff (div_nonneg ((by positivity : 0 ≤ (J:ℝ) * w).trans hx.1.le) hw.le),
        le_div_iff₀ hw, div_lt_iff₀ hw]
      exact ⟨hx.1.le, h2⟩
    rw [stepFn, h3, ite_eq_left hJ]
  have hi (J : ℕ) (hJ : J < N) : IntervalIntegrable (stepFn F w N) volume (z J) (z (J+1)) := by
    refine (intervalIntegrable_const (c := F J)).congr_ae ?_
    exact (ae_restrict_iff' measurableSet_uIoc).mpr ((hc J hJ).mono fun x h hx => (h hx).symm)
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (n := N) fun J hJ => hi J hJ
  have h2 (J : ℕ) (hJ : J ∈ Finset.range N) : ∫ x in z J..z (J+1), stepFn F w N x = w * F J := by
    rw [intervalIntegral.integral_congr_ae (hc J (Finset.mem_range.mp hJ)),
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [z]; push_cast; ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum] at h1
  have h3 : z 0 = 0 := by simp [z]
  have hs : ∀ x ∈ uIoc (z N) 1, stepFn F w N x = 0 := by
    intro x hx
    rw [uIoc_of_le hN] at hx
    have : N ≤ ⌊x / w⌋₊ := Nat.le_floor (by rw [le_div_iff₀ hw]; exact hx.1.le)
    rw [stepFn, ite_eq_right this.not_gt]
  have h4 : ∫ x in z N..1, stepFn F w N x = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) (ae_of_all _ hs),
      intervalIntegral.integral_zero]
  have hu : Integrable (stepFn F w N) (volume.restrict (Ioc (0:ℝ) 1)) := stepFn_integrable F w N
  have h5 (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable (stepFn F w N) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact IntegrableOn.mono_set hu (Ioc_subset_Ioc ha hb)
  have hz0 : 0 ≤ z N := by positivity
  rw [h1, h3, unitVol, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (h5 0 (z N) le_rfl hz0 hN)
      (h5 (z N) 1 hz0 hN le_rfl), h4, add_zero]

/-! ### The number of blocks -/

theorem floor_mul_le (hw : 0 < w) : (⌊1 / w⌋₊:ℝ) * w ≤ 1 := by
  rw [← le_div_iff₀ hw]; exact Nat.floor_le (by positivity)

/-- The blocks fill [0,1] in the limit. -/
theorem floor_mul_tendsto {w : ℕ → ℝ} (hw0 : ∀ᶠ n in atTop, 0 < w n)
    (hw : Tendsto w atTop (𝓝 0)) : Tendsto (fun n => (⌊1 / w n⌋₊:ℝ) * w n) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => 1 - w n) (h := fun _ => 1)
    (by simpa using hw.const_sub 1) tendsto_const_nhds ?_ (hw0.mono fun n h => floor_mul_le h)
  filter_upwards [hw0] with n h
  have h1 := (Nat.lt_floor_add_one (1 / w n)).le
  rw [div_le_iff₀ h] at h1
  linarith

/-- Every x < 1 lies in a complete block for large n. -/
theorem floor_lt_blocks (hw : 0 < w) (hx : 0 ≤ x) (h : w < 1 - x) : ⌊x / w⌋₊ < ⌊1 / w⌋₊ := by
  refine Nat.lt_of_succ_le (Nat.le_floor ?_)
  rw [le_div_iff₀ hw]
  have := (floor_block hw hx).1
  push_cast; linarith

/-! ### The dominating function -/

/-- Mean loss of one bin on the block J of width w, bounded with the energy of the slope. -/
def oneCell (f g : ℝ → ℝ) (w : ℝ) (n J : ℕ) : ℝ :=
  n * w^2 * (∫ x in J*w..(J+1)*w, g x ^ 2) + (prim f ((J+1)*w) - prim f (J*w)) / w

theorem oneCell_tendsto (hD : Dens f g) {w : ℕ → ℝ} {c : ℝ} (hw0 : ∀ᶠ n in atTop, 0 < w n)
    (hw : Tendsto w atTop (𝓝 0)) (h : Tendsto (fun n : ℕ => (n:ℝ) * w n ^ 3) atTop (𝓝 c))
    (hx : x ∈ Ico (0:ℝ) 1)
    (hd : HasDerivAt (fun y => ∫ u in (0:ℝ)..y, g u ^ 2) (g x ^ 2) x) :
    Tendsto (fun n : ℕ => stepFn (oneCell f g (w n) n) (w n) ⌊1 / w n⌋₊ x) atTop
      (𝓝 (c * g x ^ 2 + f x)) := by
  let l (n : ℕ) : ℝ := ⌊x / w n⌋₊ * w n
  let r (n : ℕ) : ℝ := (⌊x / w n⌋₊ + 1) * w n
  have hb : ∀ᶠ n in atTop, l n ≤ x ∧ x < r n := by
    filter_upwards [hw0] with n hn
    have := floor_block hn hx.1
    exact ⟨this.1, by simp only [r]; linarith [this.2]⟩
  have hl : Tendsto l atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => x - w n) (h := fun _ => x)
      (by simpa using hw.const_sub x) tendsto_const_nhds ?_ (hb.mono fun n h => h.1)
    filter_upwards [hb] with n h1
    simp only [r] at h1; simp only [l]; linarith [h1.2]
  have hr : Tendsto r atTop (𝓝 x) := by
    have := hl.add hw
    rw [add_zero] at this
    exact this.congr fun n => by simp only [l, r]; ring
  have h1 := straddle hd hb hl hr
  have h2 := straddle (prim_deriv hD.cont x) hb hl hr
  refine ((h.mul h1).add h2).congr' ?_
  filter_upwards [hw0, hw.eventually_lt_const (sub_pos.2 hx.2)] with n hn hn1
  have e : r n - l n = w n := by simp only [l, r]; ring
  rw [e, intervalIntegral.integral_interval_sub_left (hD.sq _ _) (hD.sq _ _), stepFn,
    ite_eq_left (floor_lt_blocks hn hx.1 hn1), oneCell]
  simp only [l, r]
  field_simp

/-- The integral of the dominating function telescopes. -/
theorem oneCell_integral (hD : Dens f g) (hw : 0 < w) {N : ℕ} (hN : N * w ≤ 1) (n : ℕ) :
    ∫ x, stepFn (oneCell f g w n) w N x ∂unitVol =
      n * w^3 * (∫ x in (0:ℝ)..N*w, g x ^ 2) + prim f (N*w) := by
  have h1 : ∑ J ∈ Finset.range N, ∫ x in (J:ℝ)*w..((J:ℝ)+1)*w, g x ^ 2 =
      ∫ x in (0:ℝ)..N*w, g x ^ 2 := by
    have := intervalIntegral.sum_integral_adjacent_intervals (n := N) (μ := volume)
      (a := fun J : ℕ => (J:ℝ)*w) (f := fun x => g x ^ 2) fun J _ => hD.sq _ _
    simpa using this
  have h2 : ∑ J ∈ Finset.range N, (prim f (((J:ℝ)+1)*w) - prim f ((J:ℝ)*w)) = prim f (N*w) := by
    have := Finset.sum_range_sub (fun J : ℕ => prim f ((J:ℝ)*w)) N
    simpa [prim_zero] using this
  rw [stepFn_integral _ hw hN]
  simp only [oneCell]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, h1, h2]
  field_simp

/-- The mean of the optimum is at most the mean loss of one bin on the block. -/
theorem cellOpt_mean_at (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) {D z : ℝ} (hD0 : 0 < D)
    (h0 : 0 ≤ z) (h1 : z + m*D ≤ 1) :
    ∫ X, opt (cellCost f X z D) m ∂iidLaw (densLaw f) n ≤
      n * (m*D)^2 * (∫ x in z..z + m*D, g x ^ 2) + (prim f (z + m*D) - prim f z) / (m*D) := by
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw : 0 < (m:ℝ)*D := by have : (0:ℝ) < m := by exact_mod_cast hm
                              positivity
  have e : pt z D m = z + m*D := rfl
  have hlr : z < z + m*D := by linarith
  obtain ⟨i1, h2⟩ := hD.mass_var hn h0 hlr.le h1
  set I := ∫ x in z..z + m*D, g x ^ 2 with hI
  have h3 := (integrable_const (μ := iidLaw (densLaw f) n) (n * (m*D)^2 * I)).add
    (i1.const_mul (n / (m*D)))
  refine (integral_mono (cellOpt_integrable hD hn hD0 h0 hm (by rwa [e])) h3 fun X => ?_).trans ?_
  · refine (cellOpt_le f X _ D hm).trans ?_
    rw [e]
    have h4 := mul_le_mul_of_nonneg_left (hD.loss_le (X := X) hlr) hn'.le
    rw [add_sub_cancel_left] at h4
    refine h4.trans_eq ?_
    simp only [Pi.add_apply, ← hI]
    ring
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (i1.const_mul _), integral_const, integral_const_mul]
    simp only [probReal_univ, one_smul]
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ n / (m*D))
    refine (add_le_add le_rfl h5).trans_eq ?_
    congr 1; field_simp

theorem cellOpt_mean_le (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) {D : ℝ} (hD0 : 0 < D) {J : ℕ}
    (hJ : (J+1) * (m*D) ≤ 1) :
    ∫ X, opt (cellCost f X (J * (m*D)) D) m ∂iidLaw (densLaw f) n ≤ oneCell f g (m*D) n J := by
  have e : (J:ℝ) * (m*D) + m*D = (J+1) * (m*D) := by ring
  have h := cellOpt_mean_at hD hn hm hD0 (z := J * (m*D)) (by positivity) (by rwa [e])
  rwa [e] at h

/-! ### The limit -/

/-- Lemma A2(b): the scaled sum over the blocks. -/
theorem cell_average (hD : Dens f g) (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) {D : ℕ → ℝ}
    (hD0 : ∀ᶠ n in atTop, 0 < D n) (h : Tendsto (fun n : ℕ => (n:ℝ) * D n ^ 3) atTop (𝓝 (δ^3))) :
    Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ) * ∑ J ∈ Finset.range ⌊1 / (m * D n)⌋₊,
      ∫ X, opt (cellCost f X (J * (m * D n)) (D n)) m ∂iidLaw (densLaw f) n) atTop
      (𝓝 (∫ x in (0:ℝ)..1, modelRisk |g x| (f x) δ m / (m * δ))) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let w (n : ℕ) : ℝ := m * D n
  have hw0 : ∀ᶠ n in atTop, 0 < w n := hD0.mono fun n hn => mul_pos hm' hn
  have hw : Tendsto w atTop (𝓝 0) := by simpa using (width_tendsto hD0 h).const_mul (m:ℝ)
  have hw3 : Tendsto (fun n : ℕ => (n:ℝ) * w n ^ 3) atTop (𝓝 ((m*δ)^3)) := by
    have := h.const_mul ((m:ℝ)^3)
    rw [← mul_pow] at this
    exact this.congr fun n => by simp only [w]; ring
  let V (n J : ℕ) : ℝ := ∫ X, opt (cellCost f X (J * w n) (D n)) m ∂iidLaw (densLaw f) n
  let N (n : ℕ) : ℕ := ⌊1 / w n⌋₊
  have hf : Integrable f unitVol :=
    ((hD.cont.intervalIntegrable 0 1).1 : IntegrableOn f (Ioc 0 1) volume)
  have hg : Integrable (fun x => g x ^ 2) unitVol :=
    ((hD.sq 0 1).1 : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) volume)
  have hG : ∫ x, ((m*δ)^3 * g x ^ 2 + f x) ∂unitVol =
      (m*δ)^3 * (∫ x in (0:ℝ)..1, g x ^ 2) + 1 := by
    have h1 := hD.mass
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    rw [integral_add (hg.const_mul _) hf, integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one]
    exact congrArg _ h1
  obtain ⟨M, hM⟩ := ((eventually_gt_atTop 0).and (hD0.and hw0)).exists_forall_of_atTop
  have hM' (n : ℕ) := hM (n + (M+1)) (by omega)
  have hs := tendsto_add_atTop_nat (M+1)
  have hNw := floor_mul_tendsto hw0 hw
  have hE : Tendsto (fun n : ℕ => (n:ℝ) * w n ^ 3 * (∫ x in (0:ℝ)..N n * w n, g x ^ 2) +
      prim f (N n * w n)) atTop (𝓝 ((m*δ)^3 * (∫ x in (0:ℝ)..1, g x ^ 2) + 1)) := by
    have c1 : Continuous fun y => ∫ x in (0:ℝ)..y, g x ^ 2 :=
      intervalIntegral.continuous_primitive (fun a b => hD.sq a b) 0
    have h2 := ((prim_cont hD.cont).tendsto 1).comp hNw
    rw [hD.prim_one] at h2
    exact (hw3.mul ((c1.tendsto 1).comp hNw)).add h2
  have hp := pratt (μ := unitVol)
    (φ := fun n => stepFn (V (n+(M+1))) (w (n+(M+1))) (N (n+(M+1))))
    (G := fun n => stepFn (oneCell f g (w (n+(M+1))) (n+(M+1))) (w (n+(M+1))) (N (n+(M+1))))
    (φ' := fun x => modelRisk |g x| (f x) δ m) (G' := fun x => (m*δ)^3 * g x ^ 2 + f x)
    (fun n => (stepFn_measurable _ _ _).aestronglyMeasurable) (fun n => stepFn_integrable _ _ _)
    ((hg.const_mul _).add hf)
    (fun n => ae_of_all _ fun x => by
      unfold stepFn; split_ifs
      · exact integral_nonneg fun X => cellOpt_nonneg f X _ (hM' n).2.1.le m
      · exact le_rfl)
    (fun n => ae_of_all _ fun x => by
      unfold stepFn; split_ifs with h1
      · refine cellOpt_mean_le hD (hM' n).1 hm (hM' n).2.1 ?_
        refine le_trans ?_ (floor_mul_le (hM' n).2.2)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (hM' n).2.2.le
      · exact le_rfl)
    ((ae_hasDeriv hD).mono fun x hx => by
      refine Tendsto.comp (g := fun n => stepFn (V n) (w n) (N n) x) ?_ hs
      refine (cell_limit hD hm hδ hx.1 hx.2.1 hD0 h).congr' ?_
      filter_upwards [hw0, hw.eventually_lt_const (sub_pos.2 hx.1.2)] with n h1 h2
      rw [stepFn, ite_eq_left (floor_lt_blocks h1 hx.1.1 h2)])
    ((ae_hasDeriv hD).mono fun x hx => (oneCell_tendsto hD hw0 hw hw3 hx.1 hx.2.2).comp hs) (by
      rw [hG]
      refine (hE.comp hs).congr fun n => ?_
      exact (oneCell_integral hD (hM' n).2.2 (floor_mul_le (hM' n).2.2) _).symm)
  -- the factor 1/(m D n^{1/3})
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ) / w n) atTop (𝓝 (1/(m*δ))) := by
    have h1 := (hw3.rpow_const (p := -(1/3)) (Or.inl (by positivity)))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    rw [Real.rpow_neg_one] at h1
    rw [show 1/((m:ℝ)*δ) = (m*δ)⁻¹ from one_div _]
    refine h1.congr' ?_
    filter_upwards [hw0] with n hn
    rw [Real.mul_rpow (Nat.cast_nonneg n) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hn.le, show ((3:ℕ):ℝ) * -(1/3) = -1 by norm_num, Real.rpow_neg_one,
      ← div_eq_mul_inv]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_of_le zero_le_one,
    show ∀ c : ℝ, c / (m*δ) = 1/(m*δ) * c from fun c => by ring]
  refine (tendsto_add_atTop_iff_nat (M+1)).mp (((hr.comp hs).mul hp).congr fun n => ?_)
  rw [stepFn_integral _ (hM' n).2.2 (floor_mul_le (hM' n).2.2)]
  change (_ / w (n+(M+1))) * (w (n+(M+1)) * _) = _ * _
  rw [← mul_assoc, div_mul_cancel₀ _ (hM' n).2.2.ne']

end OracleCount.GridGeneral
