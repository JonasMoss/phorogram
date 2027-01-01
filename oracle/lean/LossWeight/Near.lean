import LossWeight.Lower

/-! # The priced weighted loss is close to its limit

The pinned block values with the weight at the left end of each block depend on separate blocks, so
their sum concentrates. It is close to the priced weighted loss by cutting and joining. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.LossWeight
open GeneralPilot SharpRisk SharpCount AlmostSure Budget Threshold

variable {v f g : ℝ → ℝ} {a b t δ : ℝ} {n : ℕ}

/-- The weighted pinned value of block J. -/
def pinW (v f : ℝ → ℝ) (t : ℝ) (n J : ℕ) (w : Batch) : ℝ :=
  v (ends n J) * pinBlock f (t / v (ends n J)) n J w

theorem pinVal_mono {f : ℝ → ℝ} {l r s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') (hlr : l < r)
    (w : Batch) : pinVal f n s l r w ≤ pinVal f n s' l r w := by
  have : Nonempty {P : Bins // PartOn l r P} := ⟨⟨_, .single hlr⟩⟩
  exact le_ciInf fun P => (pinVal_le f n hs w P.2).trans
    (Finset.sum_le_sum fun e _ => by linarith)

/-- The sum of the weighted pinned values is close to a number. -/
theorem pinW_concentrate (hv : Weight v a b) (h : H1Density f) (ht : 0 ≤ t) :
    ∃ c : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → Sure f fun n X =>
      |∑ J ∈ Finset.range (blockNum n), pinW v f t n J (draw n X) - c n| ≤
        ε * (n:ℝ)^(1/3:ℝ) := by
  have hta : 0 ≤ t/a := div_nonneg ht hv.pos.le
  refine concentrate h (C := b*(4+t/a)) ?_ ?_
  · filter_upwards [ends_eventually, eventually_gt_atTop 0] with n hz hn J hJ
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    exact (pinVal_measurable h.dens.cont hn (hv.div_nonneg ht _)
      (hz.lt (by positivity) hJ)).const_mul _
  · refine (pinBlock_sure h hta).mono ?_
    filter_upwards [ends_eventually, eventually_gt_atTop 0] with n hz hn X h1 J hJ
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hlt := hz.lt (by positivity) hJ
    have h2 : pinBlock f (t / v (ends n J)) n J (draw n X) ≤ pinBlock f (t/a) n J (draw n X) :=
      pinVal_mono (hv.div_nonneg ht _) (hv.div_le ht _) hlt _
    have h0 : 0 ≤ pinBlock f (t / v (ends n J)) n J (draw n X) :=
      pinVal_nonneg _ n (hv.div_nonneg ht _) hlt _
    rw [pinW, abs_of_nonneg (mul_nonneg (hv.pos' _).le h0), mul_assoc]
    exact mul_le_mul (hv.le _) (h2.trans ((le_abs_self _).trans (h1 J hJ))) h0 hv.b_pos.le

/-- The blocks are short. -/
theorem ends_near {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ n : ℕ in atTop, ∀ J < blockNum n,
    ∀ x ∈ Icc (ends n J) (ends n (J+1)), x ∈ Icc (0:ℝ) 1 ∧ ends n J ∈ Icc (0:ℝ) 1 ∧
      |x - ends n J| ≤ ρ := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/15:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop (1/ρ+1), eventually_gt_atTop 0] with n h2 hn J hJ x hx
  have hK : 0 < blockNum n := blockNum_pos hn
  have hK' : (0:ℝ) < blockNum n := by exact_mod_cast hK
  obtain ⟨m1, m2, m3⟩ := block_mem hK hJ (x := x) hx
  refine ⟨m1, m2, m3.trans ?_⟩
  have h3 := lt_blockNum n
  rw [div_le_iff₀ hK']
  have h4 : 1/ρ ≤ blockNum n := by linarith
  rwa [div_le_iff₀' hρ] at h4

/-- The pinned sum is at least the priced weighted loss, up to the factor 1+δ. -/
theorem pinW_join (hv : Weight v a b) (h : H1Density f) (ht : 0 ≤ t) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, pricedW v f t X ≤
      (1+δ) * (∑ J ∈ Finset.range (blockNum n), pinW v f t n J (draw n X)) := by
  obtain ⟨ρ, hρ, hw⟩ := hv.near hδ
  filter_upwards [ends_near hρ, eventually_gt_atTop 0] with n h1 hn X
  have hK : (0:ℝ) < blockNum n := by exact_mod_cast blockNum_pos hn
  have hlt (J : ℕ) : ends n J < ends n (J+1) := by
    unfold ends; push_cast; gcongr; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set e := ε / ((1+δ) * blockNum n) with he
  have he0 : 0 < e := by positivity
  have hex (J : ℕ) : ∃ P, PartOn (ends n J) (ends n (J+1)) P ∧
      ∑ d ∈ P, (binCost (ext f) n (draw n X) d + t / v (ends n J)) <
        pinBlock f (t / v (ends n J)) n J (draw n X) + e / v (ends n J) := by
    have : Nonempty {P : Bins // PartOn (ends n J) (ends n (J+1)) P} := ⟨⟨_, .single (hlt J)⟩⟩
    obtain ⟨P, h1⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right
      (pinBlock f (t / v (ends n J)) n J (draw n X)) (div_pos he0 (hv.pos' (ends n J))))
    exact ⟨P.1, P.2, h1⟩
  choose P p1 p2 using hex
  obtain ⟨B, hB, h3⟩ := join_blocks hv h.dens.cont hn X ht hδ.le (K := blockNum n) (ends_mono n)
    (by simp [ends]) (div_self hK.ne') (P := P) (w := fun J => v (ends n J)) (fun J _ => p1 J)
    fun J hJ x hx => by
      obtain ⟨m1, m2, m3⟩ := h1 J hJ x hx
      exact hw x m1 _ m2 m3
  rw [lossW_ext] at h3
  refine (pricedW_le hv f ht X hB).trans (h3.trans ?_)
  have h4 : ∑ J ∈ Finset.range (blockNum n), ∑ d ∈ P J,
      (v (ends n J) * binCost (ext f) n (draw n X) d + t) ≤
      ∑ J ∈ Finset.range (blockNum n), (pinW v f t n J (draw n X) + e) := by
    refine Finset.sum_le_sum fun J _ => ?_
    have hp := hv.pos' (ends n J)
    have h5 := mul_le_mul_of_nonneg_left (p2 J).le hp.le
    rw [mul_add, mul_div_cancel₀ _ hp.ne', Finset.mul_sum] at h5
    refine le_of_eq_of_le (Finset.sum_congr rfl fun d _ => ?_) h5
    rw [mul_add, mul_div_cancel₀ _ hp.ne']
  refine (mul_le_mul_of_nonneg_left h4 (by linarith)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, he]
  field_simp

/-- On the regular event the pinned sum is at most the priced value of every partition, up to the
factor 1+δ and a remainder that depends on n only. -/
theorem pinW_cut (hv : Weight v a b) (h : H1Density f) (ht : 0 ≤ t) (hδ : 0 < δ) : ∃ r : ℕ → ℝ,
    Tendsto (fun n : ℕ => r n / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, RegSample f n (draw n X) → ∀ B : Bins, FreePartition B →
      ∑ J ∈ Finset.range (blockNum n), pinW v f t n J (draw n X) ≤
        (1+δ) * (n * lossW v f X B + t * B.card) + r n := by
  have hD := h.dens
  have hb0 := hv.b_pos
  set F := ext f
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  let I (n : ℕ) := ∫ x in Ioc 0 1 ∩ allEdges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ)), g x ^ 2
  refine ⟨fun n => 4 * b * blockNum n * (n:ℝ)^(1/75:ℝ) + 3 * blockNum n * t +
    4 * b * (n:ℝ)^(1/3:ℝ) * I n, ?_, ?_⟩
  · have h1 := (((blockNum_mul_tendsto (a := 1/75-1/3) (by norm_num)).const_mul (4*b)).add
      ((blockNum_mul_tendsto (a := -(1/3)) (by norm_num)).const_mul (3*t))).add
      ((allEdges_tendsto hD).const_mul (4*b))
    simp only [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
    change 4 * b * (blockNum n * (n:ℝ)^(1/75-1/3:ℝ)) + 3 * t * (blockNum n * (n:ℝ)^(-(1/3):ℝ)) +
      4 * b * I n = _
    generalize I n = i
    rw [Real.rpow_sub hn', Real.rpow_neg hn'.le]
    field_simp
  obtain ⟨ρ, hρ, hw⟩ := hv.near hδ
  filter_upwards [ends_near hρ, ends_eventually, eventually_gt_atTop 0] with n hnear hz hn X hR B hB
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hu : 0 < (n:ℝ)^(-(1/3):ℝ) := by positivity
  set u := (n:ℝ)^(-(1/3):ℝ)
  set q := (n:ℝ)^(1/75:ℝ)
  have hR' := RegAt.ext hu.le hR
  set E := allEdges (blockNum n) (ends n) (2*u) with hEdef
  have hE : MeasurableSet E := allEdges_measurable _ _ _
  have hu4 : 0 < 4*u := by linarith
  have hin {J : ℕ} (hJ : J ≤ blockNum n) : Icc (ends n J - 2*u) (ends n J + 2*u) ⊆ E :=
    subset_biUnion_of_mem (u := fun J => Icc (ends n J - 2*u) (ends n J + 2*u))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hJ)))
  have hm := ends_mono n
  have h1 : ∀ J ∈ Finset.range (blockNum n), pinW v f t n J (draw n X) ≤
      (1+δ) * (n * ∫ x in ends n J..ends n (J+1), v x * (histogram X B x - F x)^2) +
        4*b*n*u^2 * (∫ x in ends n J..ends n (J+1), E.indicator (fun x => g x ^ 2) x) +
        t * (B.filter fun e => ends n J ≤ e.1 ∧ e.1 < ends n (J+1)).card + (4*b*q + 3*t) := by
    intro J hJ
    have hJ := Finset.mem_range.mp hJ
    have hJ0 := (hz.mem hu4 hJ.le).1
    have hJ1 := (hz.mem hu4 hJ).2
    obtain ⟨P, p1, p2, p3⟩ := pin_cut_block hD hn hu hR' hB hJ0 hJ1
      (hz.gap J hJ) hE ((Icc_subset_Icc_left (by linarith)).trans (hin hJ.le))
      ((Icc_subset_Icc_right (by linarith)).trans (hin hJ))
    set w := v (ends n J)
    have hp : 0 < w := hv.pos' _
    have k1 : pinBlock f (t/w) n J (draw n X) ≤
        ∑ e ∈ P, binCost F n (draw n X) e + P.card * (t/w) := by
      refine (pinVal_le F n (hv.div_nonneg ht _) _ p1).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have p4 : (P.card : ℝ) ≤ (B.filter fun e => ends n J ≤ e.1 ∧ e.1 < ends n (J+1)).card + 3 := by
      exact_mod_cast p2
    have k2 := mul_le_mul_of_nonneg_left (k1.trans (add_le_add p3 le_rfl)) hp.le
    have k3 : w * (P.card * (t/w)) = P.card * t := by field_simp
    have k4 := err_block hv hD.cont X hB (c := w) (ε := δ) hJ0 (hm J.le_succ) hJ1 fun x hx => by
      obtain ⟨m1, m2, m3⟩ := hnear J hJ x hx
      exact hw _ m2 x m1 (by rwa [abs_sub_comm])
    have k5 := mul_le_mul_of_nonneg_left k4 hn'.le
    have k6 : 0 ≤ 4*q + 4*n*u^2 * ∫ x in ends n J..ends n (J+1), E.indicator (fun x => g x ^ 2) x :=
      add_nonneg (by positivity) (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg_of_forall (hm J.le_succ) fun x =>
          indicator_nonneg (fun _ _ => sq_nonneg _) x))
    have k7 := mul_le_mul_of_nonneg_right (hv.le (ends n J)) k6
    have k8 := mul_le_mul_of_nonneg_right p4 ht
    rw [mul_add, k3] at k2
    rw [pinW]
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  have s1 : ∑ J ∈ Finset.range (blockNum n), ∫ x in ends n J..ends n (J+1),
      v x * (histogram X B x - F x)^2 = lossW v f X B := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun J hJ => errW_int hv hD.cont X hB
      (hz.mem hu4 (Nat.le_of_lt hJ)).1 (hm J.le_succ) (hz.mem hu4 hJ).2, hz.zero, hz.one,
      ← lossW_ext, lossW]
  have s2 : ∑ J ∈ Finset.range (blockNum n), ∫ x in ends n J..ends n (J+1),
      E.indicator (fun x => g x ^ 2) x = I n := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun J _ => by
      rw [intervalIntegrable_iff]
      exact ((intervalIntegrable_iff.mp (hD.sq _ _)).indicator hE), hz.zero, hz.one,
      intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hE]
  have s3 : (∑ J ∈ Finset.range (blockNum n),
      ((B.filter fun e => ends n J ≤ e.1 ∧ e.1 < ends n (J+1)).card : ℝ)) ≤ B.card := by
    exact_mod_cast sum_starts hm (blockNum n) B
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, s1, s2, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_assoc (4*b) (n:ℝ), mul_sq_third hn]
  have h5 : 0 ≤ δ*(t*(B.card:ℝ)) := by positivity
  linarith [mul_le_mul_of_nonneg_left s3 ht]

/-- Numbers close to the pinned sums are at most K n^{1/3}. -/
theorem center_le (hv : Weight v a b) (h : H1Density f) (ht : 0 ≤ t) {c : ℕ → ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → Sure f fun n X =>
      |∑ J ∈ Finset.range (blockNum n), pinW v f t n J (draw n X) - c n| ≤ ε * (n:ℝ)^(1/3:ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, c n ≤ K * (n:ℝ)^(1/3:ℝ) := by
  have : IsProbabilityMeasure (densLaw f) := h.prob
  set G := priceW v f t
  have hG : 0 ≤ G := priceW_nonneg hv h ht
  obtain ⟨r, hr, hcut⟩ := pinW_cut hv h ht one_pos
  obtain ⟨C, hC⟩ := (hc 1 one_pos).and (AlmostSure.reg_sample h)
  have t2 : Tendsto (fun n : ℕ => C / (n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  refine ⟨2*(2*(G+1))+2, by positivity, ?_⟩
  filter_upwards [hC, hcut, hr.eventually_le_const one_pos,
    t2.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    pricedW_upper hv h ht one_pos, eventually_gt_atTop 0] with n ⟨E, h1, h2, h3⟩ h4 h5 h6 h7 hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  set T := (n:ℝ)^(1/3:ℝ)
  rw [div_le_iff₀ hT] at h5 h7
  obtain ⟨X, hX, hXP⟩ : ∃ X ∈ E, pricedW v f t X ≤ 2*(G+1)*T := by
    by_contra! hno
    have k1 := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all (sampleLaw f n) fun X => pricedW_nonneg hv f ht X)
      (integrable_pricedW hv h ht hn) (2*(G+1)*T)
    have k2 : (sampleLaw f n).real E ≤ (sampleLaw f n).real {X | 2*(G+1)*T ≤ pricedW v f t X} :=
      measureReal_mono fun X hX => (hno X hX).le
    have k3 : (sampleLaw f n).real E = 1 - (sampleLaw f n).real Eᶜ := by
      rw [probReal_compl_eq_one_sub h1]; ring
    have k4 : 1/2 < (sampleLaw f n).real {X | 2*(G+1)*T ≤ pricedW v f t X} := by linarith
    have k5 := mul_lt_mul_of_pos_left k4 (show 0 < 2*(G+1)*T by positivity)
    linarith
  obtain ⟨h8, h9⟩ := h3 X hX
  have h10 : (∑ J ∈ Finset.range (blockNum n), pinW v f t n J (draw n X) - r n) / (1+1) ≤
      pricedW v f t X := le_ciInf fun B => by
    rw [div_le_iff₀ (by norm_num)]
    linarith [h4 X h9 B.1 B.2]
  rw [div_le_iff₀ (by norm_num)] at h10
  linarith [(abs_le.mp h8).1]

/-- The priced weighted loss is close to a sequence of numbers. -/
theorem pricedW_near_num (hv : Weight v a b) (h : H1Density f) (ht : 0 ≤ t) :
    ∃ c : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → Sure f fun n X =>
      |pricedW v f t X - c n| ≤ ε * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨c, hc⟩ := pinW_concentrate hv h ht
  obtain ⟨K, hK0, hK⟩ := center_le hv h ht hc
  refine ⟨c, fun ε hε => ?_⟩
  set δ := min 1 (ε/(6*(K+1+ε)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : 6*(δ*(K+1+ε)) ≤ ε := by
    have h1 : δ ≤ ε/(6*(K+1+ε)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨r, hr, hcut⟩ := pinW_cut hv h ht hδ
  refine ((hc (ε/6) (by positivity)).and (AlmostSure.reg_sample h)).mono ?_
  filter_upwards [hcut, pinW_join hv h ht hδ, hr.eventually_le_const (show 0 < ε/6 by positivity),
    hK, eventually_gt_atTop 0] with n h1 h2 h3 h4 hn X ⟨h5, h6⟩
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  set T := (n:ℝ)^(1/3:ℝ)
  rw [div_le_iff₀ hT] at h3
  set Z := ∑ J ∈ Finset.range (blockNum n), pinW v f t n J (draw n X)
  have h7 := h2 X
  have h8 : (Z - r n) / (1+δ) ≤ pricedW v f t X := le_ciInf fun B => by
    rw [div_le_iff₀ (by positivity)]
    linarith [h1 X h6 B.1 B.2]
  rw [div_le_iff₀ (by positivity)] at h8
  rw [abs_le] at h5
  have hZ : Z ≤ (K+1+ε)*T := by nlinarith [h5.2]
  have hP : pricedW v f t X ≤ 2*((K+1+ε)*T) := by
    have k1 : δ*Z ≤ δ*((K+1+ε)*T) := mul_le_mul_of_nonneg_left hZ hδ.le
    have k2 : δ*((K+1+ε)*T) ≤ 1*((K+1+ε)*T) := mul_le_mul_of_nonneg_right hδ1 (by positivity)
    linarith
  have h9 := mul_le_mul_of_nonneg_left hZ hδ.le
  have h10 := mul_le_mul_of_nonneg_left hP hδ.le
  have h11 := mul_le_mul_of_nonneg_right hδ2 hT.le
  have h12 : 0 < ε*T := by positivity
  rw [abs_le]
  constructor <;> linarith [h5.1, h5.2]

/-- **The priced limit** outside events of probability O(n^{-2}). -/
theorem pricedW_sure (hv : Weight v a b) (h : H1Density f) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    Sure f fun n X => |pricedW v f t X - priceW v f t * (n:ℝ)^(1/3:ℝ)| ≤
      ε * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨c, hc⟩ := pricedW_near_num hv h ht
  obtain ⟨D, hD0, hD⟩ := pricedW_bdd hv h ht
  refine sure_of_mean (Z := fun n X => pricedW v f t X) hc (fun δ hδ => ?_)
    (pricedW_mean hv h ht) hε
  filter_upwards [mean_of_sure h (Z := fun n X => pricedW v f t X) hD0
    (fun n hn => measurable_pricedW hv h hn ht)
    (fun n X => pricedW_nonneg hv f ht X) hD (half_pos hδ) (hc _ (half_pos hδ))] with n h1
  linarith

end OracleCount.LossWeight
