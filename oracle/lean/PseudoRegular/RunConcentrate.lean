module

public import PseudoRegular.RunClip
public import PseudoRegular.RunDual
public import PseudoRegular.RunMean
public import Budget.PriceMean
public import PseudoRegular.RunUpper
import Mathlib.Tactic

/-! Concentration of the run-priced block sum by clipping only the noise excess. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk AlmostSure SharpCount

variable {n N m J T : ℕ} {f : ℝ → ℝ} {t : ℝ}

theorem grid_concentrate (h : H1Density f) (hT : 0 < T) (hm : 0 < m)
    {V : ℕ → ℕ → Batch → ℝ}
    (hmeas : ∀ n (J : ℕ), Measurable[AlmostSure.regionField ((J:ℝ)/blocks T n)
      (((J:ℝ)+1)/blocks T n)] (V n J))
    (hV : ∀ n J w, |V n J w| ≤ m * (n:ℝ)^(1/75:ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Sure f fun n X => |∑ J ∈ Finset.range (blocks T n), V n J (draw n X) -
      ∑ J ∈ Finset.range (blocks T n), ∫ w, V n J w ∂poissonSample (densLaw f) n| ≤
      ε * scale n := by
  have := h.prob
  obtain ⟨C₀, hC₀, htr⟩ := iid_transfer (densLaw f)
  obtain ⟨B, hB0, hB⟩ := cube_exp_bdd (c := ε^2 / (4 * (m:ℝ)^2)) (by positivity)
  refine ⟨2 * C₀ * B, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht := scale_pos hn
  let G := Finset.range (blocks T n)
  let c := ∑ J ∈ G, ∫ w, V n J w ∂poissonSample (densLaw f) n
  let F : Set Batch := {w | ε * scale n ≤ |∑ J ∈ G, V n J w - c|}
  have hF : MeasurableSet F := measurableSet_le measurable_const
    (continuous_abs.measurable.comp
      ((Finset.measurable_sum _ fun J _ => region_measurable (hmeas n J)).sub_const c))
  refine ⟨(draw n ⁻¹' F)ᶜ, (measurable_draw n hF).compl, ?_, fun X hX => (not_le.mp hX).le⟩
  rw [compl_compl]
  have h1 : ∑ _J ∈ G, ((m:ℝ) * (n:ℝ)^(1/75:ℝ))^2 ≤
      2*(m:ℝ)^2 * scale n^2 * (n:ℝ)^(-(1/50):ℝ) := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,mul_pow]
    have hle : ((n:ℝ)^(1/75:ℝ))^2 ≤ scale n * (n:ℝ)^(-(1/50):ℝ) := by
      unfold scale
      rw [← Real.rpow_natCast,← Real.rpow_mul hn'.le,← Real.rpow_add hn']
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    calc
      _ ≤ 2*scale n * ((m:ℝ)^2 * (scale n * (n:ℝ)^(-(1/50):ℝ))) := by
        gcongr; exact blocks_le_twice hT hn
      _ = _ := by ring
  let z (J : ℕ) := (J:ℝ)/blocks T n
  have hz : Monotone z := by intro i j hij; unfold z; gcongr
  have hzm (J) : Measurable[AlmostSure.regionField (z J) (z (J+1))] (V n J) := by
    unfold z; rw [Nat.cast_add,Nat.cast_one]; exact hmeas n J
  have h2 := region_hoeffding (densLaw f) n hz hzm (hV n) G h1
    (t := ε * scale n) (by positivity)
  have h3 : -(ε * scale n)^2 / (2 * (2*(m:ℝ)^2 * scale n^2 * (n:ℝ)^(-(1/50):ℝ))) =
      -(ε^2 / (4 * (m:ℝ)^2)) * (n:ℝ)^(1/50:ℝ) := by
    rw [Real.rpow_neg hn'.le]; field_simp; norm_num
  rw [h3] at h2
  have h4 := (htr n hn).1 F hF
  have h5 : √(n:ℝ) ≤ n := Real.sqrt_le_iff.mpr ⟨hn'.le, by nlinarith⟩
  refine h4.trans ?_
  rw [le_div_iff₀ (by positivity)]
  set e := Real.exp (-(ε^2 / (4 * (m:ℝ)^2)) * (n:ℝ)^(1/50:ℝ))
  calc _ ≤ C₀ * n * (2 * e) * (n:ℝ)^2 := by gcongr
       _ = 2 * C₀ * ((n:ℝ)^3 * e) := by ring
       _ ≤ _ := by gcongr; simpa only [e,neg_mul] using hB n


theorem blockU_near (h : H1Density f) (ht : 0 ≤ t) (hT : 0 < T) (hm : 0 < m) :
    ∃ c : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → Sure f fun n X =>
      |∑ J ∈ Finset.range (blocks T n), blockU t (ext f) X (blocks T n) m J - c n| ≤ ε * scale n := by
  let D (n J : ℕ) := biasU t (ext f) n (blocks T n) m J
  let V (n J : ℕ) (w : Batch) := clip (m * (n:ℝ)^(1/75:ℝ))
    (batchU t (ext f) n (blocks T n) m J w - D n J)
  have hmeas (n J : ℕ) : Measurable[AlmostSure.regionField ((J:ℝ)/blocks T n)
      (((J:ℝ)+1)/blocks T n)] (V n J) := by
    let := AlmostSure.regionField ((J:ℝ)/blocks T n) (((J:ℝ)+1)/blocks T n)
    have hB := batchU_measurable t (ext f) n (blocks T n) J hm
    unfold V clip
    exact measurable_const.max (measurable_const.min (hB.sub_const _))
  refine ⟨fun n => (∑ J ∈ Finset.range (blocks T n), ∫ w, V n J w ∂poissonSample (densLaw f) n)
    + ∑ J ∈ Finset.range (blocks T n), D n J,fun ε hε => ?_⟩
  refine ((grid_concentrate h hT hm hmeas (fun _ _ _ => abs_clip (by positivity) _) hε).and
    (grid_sure h hT hm)).mono ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X hX
  have he (J) (hJ : J ∈ Finset.range (blocks T n)) :
      V n J (draw n X) = blockU t (ext f) X (blocks T n) m J - D n J := by
    unfold V
    rw [clip_eq (batchU_near ht h.dens.cont hn hm (Finset.mem_range.mp hJ) (by positivity) hX.2),
      batchU_draw _ _ _ hn]
  have h1 := hX.1
  rw [Finset.sum_congr rfl he,Finset.sum_sub_distrib,sub_sub,add_comm (∑ J ∈ _, D n J)] at h1
  exact h1

private theorem upper_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {E : Set Ω} {G ε c T : ℝ} (hi : Integrable Y P) (hn : ∀ w, 0 ≤ Y w)
    (hE : MeasurableSet E) (hε : 0 < ε) (hT : 0 < T)
    (hp : P.real Eᶜ * (G+ε) ≤ ε/4)
    (hm : (∫ w, Y w ∂P) ≤ (G+ε/4)*T)
    (hc : ∀ w ∈ E, |Y w - c| ≤ ε/8*T) :
    ∀ w ∈ E, Y w ≤ (G+ε)*T := by
  intro w hw
  by_contra! hh
  let R := (G+ε)*T
  have ha : Integrable (Eᶜ.indicator (fun _ : Ω => R)) P := (integrable_const _).indicator hE.compl
  have h1 : ∀ v, (G+2*ε/3)*T ≤ Y v + Eᶜ.indicator (fun _ => R) v := by
    intro v
    by_cases hv : v ∈ E
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hv)]
      linarith [(abs_le.mp (hc w hw)).2,(abs_le.mp (hc v hv)).1,mul_pos hε hT]
    · rw [indicator_of_mem (mem_compl hv)]
      unfold R
      linarith [hn v,mul_pos hε hT]
  have h2 := integral_mono (integrable_const _) (hi.add ha) h1
  rw [integral_const,probReal_univ,one_smul,integral_add' hi ha,integral_indicator_const _ hE.compl,
    smul_eq_mul] at h2
  unfold R at h2
  linarith only [h2,mul_le_mul_of_nonneg_right hp hT.le,hm,mul_pos hε hT]

theorem runPriced_sure_upper (h : H1Density f) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    Sure f fun n X => runPricedLoss f t X ≤ (runG f t + ε) * scale n := by
  have := h.prob
  have hε4 : 0 < ε/4 := by positivity
  have hlim := mesh_limitU h.dens ht
  rw [runG_ext] at hlim
  obtain ⟨q,h1,hq⟩ := ((hlim.eventually_lt_const
    (lt_add_of_pos_right _ hε4)).and (eventually_gt_atTop 0)).exists
  have hm := Nat.mul_pos hq hq
  obtain ⟨c,hc⟩ := blockU_near h ht hq hm
  obtain ⟨C,hC⟩ := hc (ε/8) (by positivity)
  have hsmall : Tendsto (fun n : ℕ => C / (n:ℝ)^2 * (runG f t + ε)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C) |>.div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)).mul_const (runG f t + ε)
  refine ⟨C,?_⟩
  filter_upwards [hC,hsmall.eventually_le_const hε4,
    (blockSumU_tendsto ht h.dens hq hq).eventually_lt_const h1,eventually_gt_atTop 0]
    with n ⟨E,hE,hp,hnear⟩ hs hb hn
  have hI : ∀ J ∈ Finset.range (blocks q n), Integrable
      (fun X => blockU t (ext f) X (blocks q n) (q*q) J) (sampleLaw f n) := by
    intro J hJ
    have hi := integrable_blockU ht h.dens hn hm (Finset.mem_range.mp hJ)
    rwa [h.law_ext] at hi
  rw [h.law_ext] at hb
  have h2 := (div_lt_iff₀ (scale_pos hn)).mp hb
  rw [← integral_finsetSum _ hI] at h2
  have h3 := upper_event (integrable_finsetSum _ hI)
    (fun X => Finset.sum_nonneg fun J _ => blockU_nonneg ht _ _ _ _ _) hE hε (scale_pos hn)
    ((mul_le_mul_of_nonneg_right hp (add_nonneg (runG_nonneg h ht) hε.le)).trans hs) h2.le hnear
  refine ⟨E,hE,hp,fun X hX => ?_⟩
  rw [← runPricedLoss_ext]
  exact (runPriced_le_blocks ht h.dens X (blocks_pos hq hn) hm).trans (h3 X hX)

theorem runPricedLoss_meas (h : H1Density f) (ht : 0 ≤ t) (n : ℕ) :
    Measurable (runPricedLoss (n := n) f t) := by
  have hh := runPriced_measurable (n := n) h.dens.cont ht
  rwa [show runPricedLoss (n := n) (ext f) t = runPricedLoss f t from
    funext fun X => runPricedLoss_ext f t X] at hh

theorem runPricedLoss_int (h : H1Density f) (ht : 0 ≤ t) (hn : 0 < n) :
    Integrable (runPricedLoss (n := n) f t) (sampleLaw f n) := by
  have hh := integrable_runPriced ht h.dens hn
  rwa [show runPricedLoss (n := n) (ext f) t = runPricedLoss f t from
    funext fun X => runPricedLoss_ext f t X,h.law_ext] at hh

theorem runPricedLoss_bdd (h : H1Density f) (ht : 0 ≤ t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 0 < n → ∀ X : Fin n → ℝ, runPricedLoss f t X ≤ D*n := by
  obtain ⟨D,hD0,hD⟩ := Budget.one_bin_bdd h
  refine ⟨D+t,by positivity,fun n hn X => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := runPricedLoss_le f ht X (PartOn.free.mp (.single one_pos))
  have h2 := mul_le_mul_of_nonneg_left (hD n hn X) (zero_le_one.trans hn1)
  have h3 : (runs {((0:ℝ),(1:ℝ))}:ℝ) ≤ n := by
    exact_mod_cast (runs_le_card _).trans ((Finset.card_singleton _).le.trans hn)
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 ht]

/-- Once the lower bound on the mean holds, upper concentration gives L¹. -/
theorem runPriced_l1 (h : H1Density f) (ht : 0 ≤ t) (hl : RunLower f t) :
    Tendsto (fun n : ℕ => ∫ X, |runPricedLoss f t X / scale n - runG f t| ∂sampleLaw f n)
      atTop (𝓝 0) := by
  have := h.prob
  let Z (n : ℕ) (X : Fin n → ℝ) := max 0 (runPricedLoss f t X - runG f t * scale n)
  obtain ⟨D,hD,hb⟩ := runPricedLoss_bdd h ht
  have hnn (n : ℕ) (X : Fin n → ℝ) : 0 ≤ Z n X := le_max_left _ _
  have hz (n : ℕ) (_ : 0 < n) : Measurable (Z n) :=
    measurable_const.max ((runPricedLoss_meas h ht n).sub_const _)
  have hbd (n : ℕ) (hn : 0 < n) (X : Fin n → ℝ) : Z n X ≤ D*n :=
    max_le (by positivity) ((sub_le_self _ (mul_nonneg (runG_nonneg h ht) (scale_pos hn).le)).trans
      (hb n hn X))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε/8 := by positivity
  have hs : Sure f fun n X => |Z n X - 0| ≤ ε/8 * (n:ℝ)^(1/3:ℝ) := by
    refine (runPriced_sure_upper h ht hp).mono ?_
    filter_upwards [eventually_gt_atTop 0] with n hn X hX
    rw [sub_zero,abs_of_nonneg (hnn _ _)]
    change Z n X ≤ ε/8 * scale n
    exact max_le (mul_pos hp (scale_pos hn)).le (by linarith)
  filter_upwards [Budget.mean_of_sure h hD hz hnn hbd (c := fun _ => 0) hp hs,
    hl _ hp,eventually_gt_atTop 0] with n hm hlow hn
  have hT := scale_pos hn
  have hi := runPricedLoss_int h ht hn
  have hiZ : Integrable (Z n) (sampleLaw f n) :=
    (integrable_const _).sup (hi.sub (integrable_const _))
  have he (X : Fin n → ℝ) :
      |runPricedLoss f t X / scale n - runG f t| =
      2 * Z n X / scale n - (runPricedLoss f t X / scale n - runG f t) := by
    unfold Z
    rw [show runPricedLoss f t X / scale n - runG f t =
      (runPricedLoss f t X - runG f t * scale n) / scale n by field_simp,abs_div,abs_of_pos hT,← sub_div]
    congr 1
    generalize runPricedLoss f t X - runG f t * scale n = y
    rcases le_total 0 y with h | h
    · rw [max_eq_right h,abs_of_nonneg h]; ring
    · rw [max_eq_left h,abs_of_nonpos h]; ring
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun X => abs_nonneg _))]
  simp_rw [he]
  have hr : Integrable (fun X => runPricedLoss f t X / scale n - runG f t) (sampleLaw f n) :=
    (hi.div_const _).sub (integrable_const _)
  rw [integral_sub ((hiZ.const_mul _).div_const _)
      hr,integral_div,integral_const_mul,
    integral_sub (hi.div_const _) (integrable_const _),integral_div,integral_const,probReal_univ,one_smul]
  have hx : (∫ X, Z n X ∂sampleLaw f n) / scale n ≤ 2*(ε/8) := by
    rw [div_le_iff₀ hT]
    simpa only [sub_zero,scale] using (abs_le.mp hm).2
  rw [mul_div_assoc]
  linarith

end OracleCount.PseudoRegular
