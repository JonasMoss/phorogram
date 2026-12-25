module

public import Information.SharpLowLocal
public import Information.SharpLowTune
public import Information.SmallRateLower
public import CountClt.Transfer
import Mathlib.Tactic

@[expose] public section

/-! # From block bounds to a bound for every description

`Good` says that some bounded statistic g of the data in the block makes the exponential moment of
loss minus g small for every partition. The statistic does not depend on the partition, so its mean
under the joint law is known. The entropy inequality then bounds the risk of any description. -/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace OracleCount.Information
open GeneralPilot SharpRisk OracleCount.CLT

variable {f : ℝ → ℝ} {n : ℕ} {θ K l r v F : ℝ} {B P : Bins}

/-- Loss of a partition in the block [l,r), in units of 1/n. -/
abbrev bloss (f : ℝ → ℝ) (n : ℕ) (B : Bins) (l r : ℝ) (w : Batch) : ℝ :=
  bl (densLaw f) (fun u v => bias (ext f) u v) n B l r w

/-- The block has cost at least v per unit of scaled length. -/
def Good (f : ℝ → ℝ) (θ K : ℝ) (n : ℕ) (l r v : ℝ) : Prop :=
  ∃ g : Batch → ℝ, Measurable[countField (Ico l r)] g ∧ (∀ w, 0 ≤ g w ∧ g w ≤ K) ∧
    ∀ B : Bins, PartitionOn (fun _ => True) B →
      ∫ w, exp (-(θ*(bloss f n B l r w - g w))) ∂poissonSample (densLaw f) n ≤
        exp (-(θ*(widthScale n*(r-l)*v - ∫ w, g w ∂poissonSample (densLaw f) n)))

theorem bias1_nonneg (f : ℝ → ℝ) (n : ℕ) (B : Bins) (l r : ℝ) :
    0 ≤ bias1 (fun u v => bias (ext f) u v) n B l r := by
  refine Finset.sum_nonneg fun e _ => ?_
  split_ifs with h
  · exact mul_nonneg (Nat.cast_nonneg _) (bias_nonneg h.le)
  · exact le_rfl

theorem bloss_nonneg (f : ℝ → ℝ) (n : ℕ) (hb : PartitionOn (fun _ => True) B) (l r : ℝ) (w : Batch) :
    0 ≤ bloss f n B l r w :=
  add_nonneg (Finset.sum_nonneg fun e he => nz_nonneg (hb.proper e (Finset.mem_filter.mp he).1).2.1 w)
    (bias1_nonneg f n B l r)

theorem good_zero (hf : H1Density f) (hθ : 0 ≤ θ) (hK : 0 ≤ K) (n : ℕ) (l r : ℝ) :
    Good f θ K n l r 0 := by
  have := hf.prob
  refine ⟨fun _ => 0, measurable_const, fun _ => ⟨le_rfl,hK⟩, fun B hb => ?_⟩
  simp only [sub_zero, mul_zero, integral_zero, neg_zero, exp_zero]
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => (exp_pos _).le) (integrable_const (1:ℝ))
    (ae_of_all _ fun w => ?_)).trans_eq (by simp)
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ (bloss_nonneg f n hb l r w)))

theorem bloss_field (f : ℝ → ℝ) (n : ℕ) (B : Bins) (l r : ℝ) :
    Measurable[countField (Ico l r)] (bloss f n B l r) := by
  have h (e) (he : e ∈ ins B l r) : Measurable[countField (Ico l r)] (nz (densLaw f) n e) :=
    nz_field e (Ico_subset_Ico (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp he).2.2)
  let _ : MeasurableSpace Batch := countField (Ico l r)
  exact (Finset.measurable_sum _ h).add_const _

/-- The biases of the common parts of one bin with disjoint blocks add up to at most its bias. -/
theorem pb_sum (hf : H1Density f) (hP : PartitionOn (fun _ => True) P) (n : ℕ) {e : ℝ × ℝ}
    (he : e.1 < e.2) :
    ∑ β ∈ P, pb (fun u v => bias (ext f) u v) n β.1 β.2 e ≤ n*bias (ext f) e.1 e.2 := by
  have hc := hf.dens.cont
  let c := (prim (ext f) e.2 - prim (ext f) e.1)/(e.2-e.1)
  let h (x : ℝ) : ℝ := (c - ext f x)^2
  have hh : Continuous h := (continuous_const.sub hc).pow 2
  have hi (S : Set ℝ) (hS : S ⊆ Icc e.1 e.2) : IntegrableOn h S :=
    (hh.continuousOn.integrableOn_compact isCompact_Icc).mono_set hS
  have e1 : bias (ext f) e.1 e.2 = ∫ x in Ico e.1 e.2, h x := by
    unfold SharpRisk.bias
    rw [intervalIntegral.integral_of_le he.le, ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun x _ => ?_
    change _ = (c - ext f x)^2
    unfold c; ring
  have one (β : ℝ × ℝ) : pb (fun u v => bias (ext f) u v) n β.1 β.2 e ≤
      n*∫ x in Ico e.1 e.2 ∩ Ico β.1 β.2, h x := by
    unfold pb
    split_ifs with hl
    · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine (bias_le hc hl.le c).trans_eq ?_
      rw [intervalIntegral.integral_of_le hl.le, ← integral_Ico_eq_integral_Ioc, Ico_inter_Ico]
    · exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun x => sq_nonneg _)
  refine (Finset.sum_le_sum fun β _ => one β).trans ?_
  rw [← Finset.mul_sum, e1]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← integral_biUnion_finset P (fun β _ => measurableSet_Ico.inter measurableSet_Ico)
    (fun a ha b hb hab => (hP.disjoint ha hb hab).mono inter_subset_right inter_subset_right)
    (fun β _ => hi _ (inter_subset_left.trans Ico_subset_Icc_self))]
  have hsub : (⋃ β ∈ P, Ico e.1 e.2 ∩ Ico β.1 β.2) ⊆ Ico e.1 e.2 :=
    iUnion₂_subset fun β _ => inter_subset_left
  exact setIntegral_mono_set (hi _ Ico_subset_Icc_self) (ae_of_all _ fun x => sq_nonneg _)
    (ae_of_all _ fun x hx => hsub hx)

/-- The loss of the histogram is at least the sum of the losses in the blocks. -/
theorem loss_blocks (hf : H1Density f) (hn : 0 < n) (hB : PartitionOn (fun _ => True) B)
    (hP : PartitionOn (fun _ => True) P) (X : Fin n → ℝ) :
    ∑ β ∈ P, bloss f n B β.1 β.2 (draw n X) ≤ n*lossOf f X B := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e1 : n*lossOf f X B = ∑ e ∈ B, (nz (densLaw f) n e (draw n X) + n*bias (ext f) e.1 e.2) := by
    rw [lossOf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨h0,hw,h1⟩ := hB.proper e he
    have hh := sub_pos.mpr hw
    have hs : sampleMass X e.1 e.2 = (countIn (Ico e.1 e.2) (draw n X) : ℝ)/n := by
      rw [sampleMass_card]
      simp [countIn,draw,Finset.sum_boole]
      congr 3
    rw [loss_eq (h1_cont hf) X h0 hw h1, massErr, hs, ← dens_mass hf h0 hw.le h1]
    unfold nz CLT.cen
    field_simp
    ring
  rw [e1]
  simp only [bloss, bl, bias1_pb]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · unfold qn ins
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e he => ?_
    have hl := (hB.proper e he).2.1
    have h0 := nz_nonneg (μ := densLaw f) (n := n) hl (draw n X)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (P.filter fun β => β.1 ≤ e.1 ∧ e.2 ≤ β.2).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun β hβ γ hγ => ?_
      obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hβ
      obtain ⟨h4,h5,h6⟩ := Finset.mem_filter.mp hγ
      rcases hP.sep β h1 γ h4 with h | h | h
      · exact h
      · linarith
      · linarith
    exact mul_le_of_le_one_left h0 (by exact_mod_cast this)
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun e he => pb_sum hf hP n (hB.proper e he).2.1

/-- Replacing the sample by a Poisson sample, for a bounded nonnegative statistic. -/
theorem iid_le (μ : Measure ℝ) [IsProbabilityMeasure μ] : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
    ∀ Φ : Batch → ℝ, Measurable Φ → (∀ w, 0 ≤ Φ w) → (∃ M : ℝ, ∀ w, Φ w ≤ M) →
      ∫ X, Φ (draw n X) ∂iidLaw μ n ≤ C*√n*∫ w, Φ w ∂poissonSample μ n := by
  obtain ⟨C,hC,h⟩ := iid_transfer μ
  refine ⟨C,hC,?_⟩
  rintro n hn Φ hΦ h0 ⟨M,hM⟩
  have hc : 0 ≤ C * √n := mul_nonneg (zero_le_one.trans hC) (sqrt_nonneg _)
  have hle : (iidLaw μ n).map (draw n) ≤ ENNReal.ofReal (C * √n) • poissonSample μ n := by
    refine Measure.le_iff.mpr fun E hE => ?_
    rw [Measure.map_apply (measurable_draw n) hE,smul_apply,smul_eq_mul,
      ← ofReal_measureReal,← ofReal_measureReal,← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal ((h n hn).1 E hE)
  have hi : Integrable Φ (poissonSample μ n) :=
    Integrable.of_mem_Icc 0 M hΦ.aemeasurable (ae_of_all _ fun w => ⟨h0 w,hM w⟩)
  have hi' := integral_mono_measure hle (ae_of_all _ h0) (hi.smul_measure ENNReal.ofReal_ne_top)
  erw [integral_map (measurable_draw n).aemeasurable hΦ.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul] at hi'
  exact hi'

/-- **The risk of any description from the costs of the blocks.** -/
theorem fits_blocks (hf : H1Density f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ θ K b L τ : ℝ, 0 < θ → 0 ≤ K → ∀ P : Bins,
      PartitionOn (fun _ => True) P → (∀ e ∈ P, (densLaw f).real (Ico e.1 e.2) ≤ τ) → τ ≤ 1/2 →
      ∀ v : ℝ × ℝ → ℝ, (∀ e ∈ P, Good f θ K n e.1 e.2 (v e)) → fits f n b L →
      θ*widthScale n*∑ e ∈ P, (e.2-e.1)*v e ≤
        θ*widthScale n*L + b + Real.log (C*√n) + θ*P.card*√(2*(τ+1/n)*K^2) := by
  have := hf.prob
  obtain ⟨C,hC,htr⟩ := iid_le (densLaw f)
  refine ⟨C,hC,?_⟩
  rintro n hn4 θ K b L τ hθ hK P hP hτ hτ2 v hv ⟨Y,mY,ρ,hρ,bins,hx,hk,hb,hs,hi,hc,hL⟩
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm : 0 < widthScale n := by unfold widthScale; positivity
  set m := widthScale n
  have hm3 : m^3 = n := scale_cube n
  choose! g hgm hgb hgE using hv
  set Q := poissonSample (densLaw f) (n:ℝ≥0)
  have hgm' (e) (he : e ∈ P) : Measurable (g e) := (hgm e he).mono (countField_le _) le_rfl
  -- measurability
  have hsm : Measurable (scaledLoss (n := n) f bins) := by
    refine measurable_of_tendsto_metrizable (f := fun (k:ℕ) z =>
      score f (widthScale n) ((k:ℝ)+1) z.1 (bins z.2)) (fun k => hs ((k:ℝ)+1) (by positivity)) ?_
    rw [tendsto_pi_nhds]
    intro z
    unfold score scaledLoss lossOf
    rw [Finset.mul_sum]
    refine tendsto_finsetSum _ fun e he => ?_
    have hh := sub_pos.mpr ((hb z.2).proper e he).2.1
    refine tendsto_const_nhds.congr' ?_
    have ht : Tendsto (fun k : ℕ => ((k:ℝ)+1)*(e.2-e.1)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds).atTop_mul_const hh
    filter_upwards [ht.eventually_ge_atTop (widthScale n^2*binLossOf f z.1 e.1 e.2)] with k hk
    exact (min_eq_left hk).symm
  have hl0 (z) : 0 ≤ scaledLoss (n := n) f bins z := by
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e he => binLossOf_nonneg
      ((hb z.2).proper e he).2.1.le)
  let A (X : Fin n → ℝ) : ℝ := ∑ e ∈ P, g e (draw n X)
  have hAm : Measurable A := Finset.measurable_sum _ fun e he => (hgm' e he).comp (measurable_draw n)
  have hAb (X) : 0 ≤ A X ∧ A X ≤ P.card*K := by
    refine ⟨Finset.sum_nonneg fun e he => (hgb e he _).1, ?_⟩
    refine (Finset.sum_le_sum fun e he => (hgb e he _).2).trans_eq (by simp)
  let Φ (z : (Fin n → ℝ) × Y) : ℝ := θ*(A z.1 - m*scaledLoss f bins z)
  have hΦm : Measurable Φ := ((hAm.comp measurable_fst).sub (hsm.const_mul m)).const_mul θ
  have hΦb (z) : Φ z ≤ θ*(P.card*K) := by
    refine mul_le_mul_of_nonneg_left ?_ hθ.le
    linarith [(hAb z.1).2, mul_nonneg hm.le (hl0 z)]
  have iA : Integrable (fun z : (Fin n → ℝ) × Y => A z.1) ρ :=
    Integrable.of_mem_Icc 0 (P.card*K) (hAm.comp measurable_fst).aemeasurable
      (ae_of_all _ fun z => hAb z.1)
  have hΦi : Integrable Φ ρ := (iA.sub (hi.const_mul m)).const_mul θ
  have hex : Integrable (fun z => exp (Φ z)) (ρ.fst.prod ρ.snd) := exp_int_of_bdd hΦm hΦb
  -- the exponential moment for a fixed partition
  let E (e : ℝ × ℝ) : ℝ := ∫ w, g e w ∂Q
  let V := θ*(m*∑ e ∈ P, (e.2-e.1)*v e - ∑ e ∈ P, E e)
  have fixed (B : Bins) (hB : PartitionOn (fun _ => True) B) :
      ∫ X, exp (θ*(A X - n*lossOf f X B)) ∂iidLaw (densLaw f) n ≤ C*√n*exp (-V) := by
    let Ψ (w : Batch) : ℝ := ∏ e : ↥P, exp (-(θ*(bloss f n B e.val.1 e.val.2 w - g e.val w)))
    have hψm (e : ↥P) : Measurable[countField (Ico e.val.1 e.val.2)]
        (fun w => exp (-(θ*(bloss f n B e.val.1 e.val.2 w - g e.val w)))) := by
      have h1 := bloss_field f n B e.val.1 e.val.2
      have h2 := hgm e.val e.2
      let _ : MeasurableSpace Batch := countField (Ico e.val.1 e.val.2)
      exact measurable_exp.comp ((h1.sub h2).const_mul θ).neg
    have hΨm : Measurable Ψ := Finset.measurable_prod _ fun e _ => (hψm e).mono (countField_le _) le_rfl
    have hψb (e : ↥P) (w) : exp (-(θ*(bloss f n B e.val.1 e.val.2 w - g e.val w))) ≤ exp (θ*K) := by
      refine exp_le_exp.mpr ?_
      have h1 := bloss_nonneg f n hB e.val.1 e.val.2 w
      have h2 := (hgb e e.2 w).2
      nlinarith
    have pt (X : Fin n → ℝ) : exp (θ*(A X - n*lossOf f X B)) ≤ Ψ (draw n X) := by
      unfold Ψ
      rw [← Real.exp_sum, Finset.sum_coe_sort P (fun e =>
        -(θ*(bloss f n B e.1 e.2 (draw n X) - g e (draw n X)))), Finset.sum_neg_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib]
      refine exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (loss_blocks hf hn hB hP X) hθ.le
      change θ*((∑ e ∈ P, g e (draw n X)) - _) ≤ _
      linarith
    have hΨb (w) : Ψ w ≤ ∏ _e : ↥P, exp (θ*K) :=
      Finset.prod_le_prod₀ (fun e _ => (exp_pos _).le) fun e _ => hψb e w
    have hΨ0 (w) : 0 ≤ Ψ w := Finset.prod_nonneg fun e _ => (exp_pos _).le
    refine (integral_mono_of_nonneg (ae_of_all _ fun X => (exp_pos _).le)
      (Integrable.of_mem_Icc 0 _ (hΨm.comp (measurable_draw n)).aemeasurable
        (ae_of_all _ fun X => ⟨hΨ0 _,hΨb _⟩)) (ae_of_all _ pt)).trans ?_
    refine (htr n hn Ψ hΨm hΨ0 ⟨_,hΨb⟩).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have ind : iIndepFun (fun (e : ↥P) w =>
        exp (-(θ*(bloss f n B e.val.1 e.val.2 w - g e.val w)))) Q := by
      refine iIndep_of_iIndep_of_le (field_iIndep (densLaw f) (n:ℝ≥0)
        (A := fun e : ↥P => Ico e.val.1 e.val.2)
        (fun i j hij => hP.disjoint i.2 j.2 (fun h => hij (Subtype.ext h)))) fun e => ?_
      exact measurable_iff_comap_le.mp (hψm e)
    have hprod := ind.integral_prod_eq_prod_integral fun e =>
      ((hψm e).mono (countField_le _) le_rfl).aestronglyMeasurable
    have hprod' : ∫ w, Ψ w ∂Q = ∏ e : ↥P, ∫ w,
        exp (-(θ*(bloss f n B e.val.1 e.val.2 w - g e.val w))) ∂Q := by
      simpa only [Finset.prod_apply] using hprod
    rw [hprod']
    refine (Finset.prod_le_prod₀ (fun e _ => integral_nonneg fun w => (exp_pos _).le)
      fun e _ => hgE e.val e.2 B hB).trans_eq ?_
    rw [← Real.exp_sum, Finset.sum_coe_sort P (fun e =>
      -(θ*(widthScale n*(e.2-e.1)*v e - ∫ w, g e w ∂poissonSample (densLaw f) n))),
      Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    unfold V E
    rw [Finset.mul_sum]
    congr 4
    funext e; ring
  let γ := Real.log (C*√n) + -V
  have hCn : 0 < C*√n := by positivity
  have hmgf : ∫ z, exp (Φ z) ∂(ρ.fst.prod ρ.snd) ≤ exp γ := by
    rw [integral_prod_symm _ hex]
    refine (integral_mono hex.integral_prod_right (integrable_const (exp γ)) fun y => ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    simp only
    rw [hx]
    unfold γ
    rw [exp_add (Real.log _), exp_log hCn]
    refine le_trans (le_of_eq ?_) (fixed (bins y) (hb y))
    change ∫ X, exp (θ*(A X - m*(m^2*lossOf f X (bins y)))) ∂iidLaw (densLaw f) n = _
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [← hm3]; ring_nf
  have h1 := entropy_mgf (Q := ρ.fst.prod ρ.snd) hk hΦi hex hmgf
  have h2 : ∫ z, Φ z ∂ρ = θ*((∫ X, A X ∂iidLaw (densLaw f) n) - m*∫ z, scaledLoss f bins z ∂ρ) := by
    unfold Φ
    rw [integral_const_mul, integral_sub iA (hi.const_mul m), integral_const_mul]
    congr 2
    have : ∫ X, A X ∂ρ.fst = ∫ z, A z.1 ∂ρ :=
      integral_map measurable_fst.aemeasurable hAm.aestronglyMeasurable
    rw [← this, hx]
  have h3 : ∑ e ∈ P, E e - P.card*√(2*(τ+1/n)*K^2) ≤ ∫ X, A X ∂iidLaw (densLaw f) n := by
    have iG (e) (he : e ∈ P) : MemLp (g e) 2 Q :=
      MemLp.of_bound (hgm' e he).aestronglyMeasurable K (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (hgb e he w).1]; exact (hgb e he w).2)
    unfold A
    rw [integral_finsetSum _ fun e he => integrable_iid ((iG e he).integrable one_le_two),
      ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have h4 := window_tv (densLaw f) (measurableSet_Ico (a := e.1) (b := e.2)) ((hτ e he).trans hτ2)
      hn4 (hgm e he) (iG e he)
    have h5 : √(2*((densLaw f).real (Ico e.1 e.2) + 1/n)*∫ w, g e w^2 ∂Q) ≤ √(2*(τ+1/n)*K^2) := by
      refine Real.sqrt_le_sqrt ?_
      have h6 : ∫ w, g e w^2 ∂Q ≤ K^2 := by
        refine (integral_mono (iG e he).integrable_sq (integrable_const (K^2)) fun w =>
          pow_le_pow_left₀ (hgb e he w).1 (hgb e he w).2 2).trans_eq (by simp)
      have h7 : 0 ≤ (densLaw f).real (Ico e.1 e.2) := measureReal_nonneg
      have h8 : 0 ≤ ∫ w, g e w^2 ∂Q := integral_nonneg fun w => sq_nonneg _
      have h9 := hτ e he
      have : 0 ≤ τ := h7.trans h9
      gcongr
    linarith [(abs_le.mp h4).1]
  have h4 : (mutualInfo ρ).toReal ≤ b := hc
  unfold mutualInfo at h4
  rw [h2] at h1
  unfold γ V at h1
  have h5 := mul_le_mul_of_nonneg_left h3 hθ.le
  have h6 := mul_le_mul_of_nonneg_left hL (mul_pos hθ hm).le
  linarith

end OracleCount.Information
