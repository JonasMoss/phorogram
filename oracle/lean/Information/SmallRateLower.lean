module

public import Information.PoissonFloor
public import Information.Laplace
public import Information.SmallRate
public import HaarRisk.Condition
import Mathlib.Tactic

@[expose] public section

/-! # No description gains more than order √r

`lower_rate`: if f ≤ F then D f r ≥ B - √(25/2 · F · B · r), where B is the classical constant.
With `small_rate` this gives the exact order √r of both profiles at zero, `exact_rate`.

The entropy inequality compares the joint law of data and partition with the product of its
marginals. Under the product law the partition is independent of the data. Replacing the sample
by a Poisson sample costs a factor of order √n, which is negligible against exp(n^(1/3)). Counts
in different bins are then independent, and `laplace_clip` applies to each bin. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal
noncomputable section
namespace OracleCount.Information
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n : ℕ} {M l r F θ : ℝ} {B : Bins}

theorem h1_cont (hf : H1Density f) : ContinuousOn f (Icc 0 1) := by
  have := hf.ac.continuousOn
  rwa [uIcc_of_le zero_le_one] at this

/-- The clipped score is a sum of costs, each a function of one count. -/
theorem score_counts (hf : H1Density f) (hb : PartitionOn (fun _ => True) B) (X : Fin n → ℝ) :
    score f (widthScale n) M X B =
      ∑ e ∈ B, (e.2-e.1) * countCost f n M e.1 e.2 (countIn (Ico e.1 e.2) (draw n X)) := by
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h0,hw,h1⟩ := hb.proper e he
  have hh := sub_pos.mpr hw
  have hs : sampleMass X e.1 e.2 = (countIn (Ico e.1 e.2) (draw n X) : ℝ)/n := by
    rw [sampleMass_card]
    simp [countIn,draw,Finset.sum_boole]
    congr 3
  rw [countCost, mul_min_of_nonneg _ _ hh.le, mul_comm M, loss_eq (h1_cont hf) X h0 hw h1]
  congr 1
  rw [massErr, hs, ext_mass hf h0 hw h1, binBias, countErr]
  field_simp

theorem bin_laplace (hf : H1Density f) (hn : 0 < n) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F)
    (hM : 0 < M) (hθ : 0 ≤ θ) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    ∫ k, exp (-(θ*(widthScale n*(r-l))*countCost f n M l r k)) ∂poissonMeasure (binRate f n l r) ≤
      exp (-(θ*(widthScale n*(r-l))*(1-25/8*F*θ)*poisMean f n M l r) + θ^2/2*(M*√M*(r-l))) := by
  obtain ⟨i2,i4,e2,e4⟩ := countErr_moments hf hn hl hlr hr
  have hh := sub_pos.mpr hlr
  have hm : 0 < widthScale n := by unfold widthScale; positivity
  have hsub : Icc l r ⊆ Icc 0 1 := Icc_subset_Icc hl hr
  have hp0 : 0 ≤ ∫ x in l..r, f x :=
    intervalIntegral.integral_nonneg hlr.le fun x hx => hf.nonneg x (hsub hx)
  have hpF : (∫ x in l..r, f x) ≤ F*(r-l) := by
    have := intervalIntegral.integral_mono_on hlr.le (μ := volume)
      (((h1_cont hf).mono hsub).intervalIntegrable_of_Icc hlr.le)
      (intervalIntegrable_const (c := F)) fun x hx => hF x (hsub hx)
    simpa [mul_comm] using this
  have e (k : ℕ) : (countErr f n l r k^2)^2 = countErr f n l r k^4 := by ring
  refine laplace_clip (W := fun k => countErr f n l r k^2) i2 (by simpa only [e] using i4)
    (fun _ => sq_nonneg _) hM e2 (mul_pos hm hh) hθ hh.le ?_ ?_ (binBias_nonneg f n hlr.le)
  · rw [show widthScale n*(r-l)*((∫ x in l..r, f x)/(widthScale n*(r-l)^2)) =
      (∫ x in l..r, f x)/(r-l) by field_simp]
    exact (div_le_iff₀ hh).mpr hpF
  rcases le_total (1/2) ((n:ℝ)*(∫ x in l..r, f x)) with h | h
  · exact Or.inl (by simpa only [e] using e4 h)
  right
  set p := ∫ x in l..r, f x
  have h1 : (widthScale n^2*(r-l))^2*(p/(widthScale n*(r-l)^2)) = n*p := by
    rw [← scale_cube n]; field_simp
  have h2 : widthScale n^2*(r-l)*√(p/(widthScale n*(r-l)^2)) ≤ 1 := by
    rw [← Real.sqrt_sq (show 0 ≤ widthScale n^2*(r-l) by positivity),
      ← Real.sqrt_mul (sq_nonneg _), h1]
    exact Real.sqrt_le_one.mpr (by linarith)
  calc _ = (widthScale n^2*(r-l)*√(p/(widthScale n*(r-l)^2)))*(r-l) := by ring
    _ ≤ 1*(r-l) := by gcongr
    _ = _ := one_mul _

/-- Exponential moment of the score for a fixed partition. -/
theorem score_laplace (hf : H1Density f) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ (M θ : ℝ) (B : Bins), 0 < M → 0 ≤ θ →
      PartitionOn (fun _ => True) B →
      ∫ X, exp (-(θ*widthScale n)*score f (widthScale n) M X B) ∂sampleLaw f n ≤
        C*√n*exp (-(θ*widthScale n*(1-25/8*F*θ)*∑ e ∈ B, (e.2-e.1)*poisMean f n M e.1 e.2) +
          θ^2/2*(M*√M)) := by
  have := hf.prob
  obtain ⟨C,hC,h⟩ := HaarRisk.iid_count_transfer (densLaw f)
  refine ⟨C,hC,fun n hn M θ B hM hθ hb => ?_⟩
  have hm : 0 < widthScale n := by unfold widthScale; positivity
  let S := fun e : ↥B => Ico e.val.1 e.val.2
  have hdj : Pairwise (fun i j => Disjoint (S i) (S j)) :=
    fun i j hij => hb.disjoint i.2 j.2 (fun eq => hij (Subtype.ext eq))
  let G := fun (e : ↥B) (k : ℕ) =>
    exp (-(θ*(widthScale n*(e.val.2-e.val.1))*countCost f n M e.val.1 e.val.2 k))
  have hG (e : ↥B) (k : ℕ) : G e k ≤ 1 := by
    have h1 := (hb.proper e e.2).2.1
    refine exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hθ (mul_nonneg hm.le
      (sub_nonneg.mpr h1.le))) (countCost_nonneg f n hM.le h1.le k)))
  have h1 := h n hn (fun _ => measurableSet_Ico) hdj (fun k => ∏ e, G e (k e))
    (fun k => Finset.prod_nonneg fun e _ => (exp_pos _).le)
    ⟨1, fun k => Finset.prod_le_one₀ (fun e _ => (exp_pos _).le) fun e _ => hG e _⟩
  have e1 (X : Fin n → ℝ) : exp (-(θ*widthScale n)*score f (widthScale n) M X B) =
      ∏ e : ↥B, G e (countIn (S e) (draw n X)) := by
    rw [score_counts hf hb, ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_coe_sort B]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    change _ = -(θ*(widthScale n*(e.val.2-e.val.1))*
      countCost f n M e.val.1 e.val.2 (countIn (Ico e.val.1 e.val.2) (draw n X)))
    ring
  simp only [e1]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [integral_fintype_prod_eq_prod]
  have hsum : ∑ e ∈ B, (e.2-e.1) = (1:ℝ) := by
    simpa [intervalIntegral.integral_const] using
      (hb.integrate (fun i : Fin 0 => (0:ℝ)) (fun _ _ => (1 : ℝ)) (fun _ => continuous_const)).2.symm
  refine (Finset.prod_le_prod₀ (fun (e : ↥B) _ => integral_nonneg fun k => (exp_pos _).le)
    fun (e : ↥B) _ => bin_laplace hf hn hF hM hθ (hb.proper e e.2).1 (hb.proper e e.2).2.1
      (hb.proper e e.2).2.2).trans_eq ?_
  rw [← Real.exp_sum, Finset.sum_coe_sort B (fun e =>
    -(θ*(widthScale n*(e.2-e.1))*(1-25/8*F*θ)*poisMean f n M e.1 e.2) + θ^2/2*(M*√M*(e.2-e.1))),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one,
    Finset.sum_neg_distrib, Finset.mul_sum]
  congr 3
  exact Finset.sum_congr rfl fun e _ => by ring

/-- Finite sample form: the risk of any description with b nats. -/
theorem fits_lower (hf : H1Density f) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ M θ a b L : ℝ, 0 < M → 0 < θ → 0 ≤ 1-25/8*F*θ →
      (∀ B : Bins, PartitionOn (fun _ => True) B →
        a ≤ ∑ e ∈ B, (e.2-e.1)*poisMean f n M e.1 e.2) →
      fits f n b L →
      θ*widthScale n*((1-25/8*F*θ)*a) ≤
        θ*widthScale n*L + b + Real.log (C*√n) + θ^2/2*(M*√M) := by
  obtain ⟨C,hC,h⟩ := score_laplace hf hF
  refine ⟨C,hC,?_⟩
  rintro n hn M θ a b L hM hθ hκ ha ⟨Y,mY,ρ,hρ,bins,hx,hk,hb,hs,hi,hc,hL⟩
  have := hf.prob
  have hm : 0 < widthScale n := by unfold widthScale; positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let S := fun z : (Fin n → ℝ) × Y => score f (widthScale n) M z.1 (bins z.2)
  have hS : Measurable S := hs M hM
  have mem (z) : S z ∈ Icc 0 M := ⟨score_nonneg (hb _) hM.le, score_le_cap (hb _)⟩
  have hSi : Integrable S ρ := Integrable.of_mem_Icc 0 M hS.aemeasurable (ae_of_all _ mem)
  have hex : Integrable (fun z => exp (-(θ*widthScale n)*S z)) (ρ.fst.prod ρ.snd) :=
    integrable_exp_mul_of_mem_Icc hS.aemeasurable (ae_of_all _ mem)
  let β := Real.log (C*√n) + (-(θ*widthScale n*((1-25/8*F*θ)*a)) + θ^2/2*(M*√M))
  have hmgf : ∫ z, exp (-(θ*widthScale n)*S z) ∂(ρ.fst.prod ρ.snd) ≤ exp β := by
    rw [integral_prod_symm _ hex]
    refine (integral_mono hex.integral_prod_right (integrable_const (exp β)) fun y => ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    simp only
    rw [hx]
    refine (h n hn M θ (bins y) hM hθ.le (hb y)).trans ?_
    unfold β
    rw [exp_add (Real.log _), exp_log (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (ha _ (hb y))
      (show 0 ≤ θ*widthScale n*(1-25/8*F*θ) by positivity)
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    linarith
  have h1 := entropy_mgf (Q := ρ.fst.prod ρ.snd) hk (hSi.const_mul _) hex hmgf
  rw [integral_const_mul] at h1
  have h2 : ∫ z, S z ∂ρ ≤ L := (integral_mono hSi hi fun z => score_le_loss _ _ _ _ _).trans hL
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos hθ hm).le
  have h4 : (mutualInfo ρ).toReal ≤ b := hc
  unfold mutualInfo at h4
  unfold β at h1
  linarith

theorem log_scale {C : ℝ} (hC : 1 ≤ C) :
    Tendsto (fun n : ℕ => Real.log (C*√n)/widthScale n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log (widthScale n)/widthScale n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp scale_top
  have h2 := (scale_top.const_div_atTop (Real.log C)).add (h1.const_mul (3/2))
  simp only [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt hn'.le]
  have h3 : Real.log n = 3 * Real.log (widthScale n) := by
    conv_lhs => rw [← scale_cube n, Real.log_pow]
    norm_num
  rw [h3]
  ring

/-- The bound before optimizing the tilt. -/
theorem tilted_lower (hf : H1Density f) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) {s L : ℝ}
    (hθ : 0 < θ) (hκ : 0 ≤ 1-25/8*F*θ) (hL : L ∈ attainable (fits f) s) :
    (1-25/8*F*θ)*baseline f - s/θ ≤ L := by
  obtain ⟨C,hC,h⟩ := fits_lower hf hF
  set κ := 1-25/8*F*θ
  have key (ε : ℝ) (he : 0 < ε) : κ*(baseline f - ε) - (s+ε)/θ ≤ L+ε := by
    obtain ⟨M,hM,hfl⟩ := poisson_floor hf he
    have hlim : Tendsto (fun n : ℕ => L+ε + (s+ε)/θ +
        (1/θ)*(Real.log (C*√n)/widthScale n) + (θ/2*(M*√M))/widthScale n) atTop
        (𝓝 (L+ε+(s+ε)/θ + (1/θ)*0 + 0)) :=
      ((tendsto_const_nhds.add ((log_scale hC).const_mul _))).add
        (scale_top.const_div_atTop _)
    have hle := ge_of_tendsto hlim (b := κ*(baseline f - ε)) (by
      filter_upwards [hfl, hL ε he, eventually_gt_atTop 0] with n h1 h2 hn
      have hm : 0 < widthScale n := by unfold widthScale; positivity
      have h3 : θ*widthScale n*(κ*(baseline f - ε)) ≤ _ := h n hn M θ (baseline f - ε) _ _ hM hθ hκ h1 h2
      have h4 : κ*(baseline f-ε) ≤ (θ*widthScale n*(L+ε) + widthScale n*(s+ε) +
          Real.log (C*√n) + θ^2/2*(M*√M))/(θ*widthScale n) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      refine h4.trans_eq ?_
      field_simp)
    linarith
  have hc : Tendsto (fun ε : ℝ => L+ε - (κ*(baseline f - ε) - (s+ε)/θ)) (𝓝[>] 0)
      (𝓝 (L+0 - (κ*(baseline f - 0) - (s+0)/θ))) :=
    ((by fun_prop : Continuous fun ε : ℝ =>
      L+ε - (κ*(baseline f - ε) - (s+ε)/θ)).tendsto 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hc (eventually_mem_nhdsWithin.mono fun ε he => sub_nonneg.mpr (key ε he))
  simp only [add_zero, sub_zero] at this
  linarith

/-- No description with n^(1/3) r nats gains more than √(25/2 · F · B · r) over the classical
constant B, for any bound F on the density. This holds for every r. -/
theorem lower_rate (hf : H1Density f) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) {s : ℝ} (hs : 0 ≤ s) :
    baseline f - √(25/2*F*baseline f*s) ≤ D f s := by
  have hF1 : 1 ≤ F := by
    have := intervalIntegral.integral_mono_on zero_le_one (μ := volume)
      ((h1_cont hf).intervalIntegrable_of_Icc zero_le_one)
      (intervalIntegrable_const (c := F)) hF
    rw [hf.mass] at this
    simpa using this
  have hF0 := zero_lt_one.trans_le hF1
  have hD : 0 ≤ D f s := le_trans (mul_nonneg sharpC_nonneg (intervalIntegral.integral_nonneg
    zero_le_one fun x hx => Real.rpow_nonneg (mul_nonneg (hf.nonneg x hx) (abs_nonneg _)) _)) (sandwich hf hs).1
  rcases le_or_gt (baseline f) 0 with hb | hb
  · linarith [Real.sqrt_nonneg (25/2*F*baseline f*s)]
  rcases hs.eq_or_lt with rfl | hs'
  · simp [(zero_profiles hf).1]
  set S := √(25/2*F*baseline f*s)
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS2 : S^2 = 25/2*F*baseline f*s := Real.sq_sqrt (by positivity)
  rcases lt_or_ge (2*baseline f) S with h | h
  · linarith
  let θ := 4*S/(25*F*baseline f)
  have hθ : 0 < θ := by unfold θ; positivity
  have e1 : 25/8*F*θ*baseline f = S/2 := by unfold θ; field_simp; norm_num
  have e2 : s/θ = S/2 := by
    unfold θ
    rw [div_div_eq_mul_div, div_eq_div_iff (by positivity) two_ne_zero]
    linarith
  have hκ : 0 ≤ 1-25/8*F*θ := by
    by_contra! h'
    nlinarith
  refine le_csInf ⟨_,menu_subset hf (baseline_mem hf hs)⟩ fun L hL => ?_
  have := tilted_lower hf hF hθ hκ hL
  rw [e2, sub_mul, e1] at this
  linarith

/-- Both profiles leave the classical constant at the exact order √r. The lower bound holds
for every r, the upper one near zero. -/
theorem exact_rate (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c > 0, ∃ C > 0, ∃ r₀ > 0,
      (∀ r, 0 ≤ r → baseline f - C*√r ≤ D f r ∧ baseline f - C*√r ≤ Dmenu f r) ∧
      ∀ r, 0 < r → r < r₀ → D f r ≤ baseline f - c*√r ∧ Dmenu f r ≤ baseline f - c*√r := by
  obtain ⟨c,hc,r₀,hr₀,h⟩ := small_rate hf hne
  obtain ⟨F,hF⟩ := (isCompact_Icc.image_of_continuousOn (h1_cont hf)).bddAbove
  have hF' : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F := fun x hx => hF (mem_image_of_mem f hx)
  refine ⟨c,hc,√(25/2*F*baseline f)+1,by positivity,r₀,hr₀,fun r hr => ?_,h⟩
  have h1 := lower_rate hf hF' hr
  rw [Real.sqrt_mul' _ hr] at h1
  have h2 : baseline f - (√(25/2*F*baseline f)+1)*√r ≤ D f r := by
    linarith [Real.sqrt_nonneg r]
  exact ⟨h2, h2.trans (sandwich hf hr).2.1⟩

end OracleCount.Information
