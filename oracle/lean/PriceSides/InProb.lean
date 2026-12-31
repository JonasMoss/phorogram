module
public import PriceSides.BelowMain
public import Penalised.FastLocateProjection
import Mathlib.Tactic

/-! **The loss and the number of bins, in probability.** The mean limits on both sides of the critical price become
limits in mean absolute error. Three facts suffice. The long bins cannot be fewer than their limit, by the
first-order result, so their mean fixes them. The short bins exceed the long ones by little in the mean. The loss of the
short bins is close to their weighted number. -/
noncomputable section
@[expose] public section
namespace OracleCount.PriceSides
open Real Set Filter Topology MeasureTheory Penalised Penalised.Extreme Penalised.Extreme.Fast
open ScanSampleRate ScanPooled MarkedBase LocateBudget LocateRaw LocateLong MarkedPieces LocateProbe
open scoped Classical

section Lemmas
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {A B R : ∀ n, Ω n → ℝ} {a b c : ℝ}

/-- Means that converge to a lower limit in probability force convergence in mean absolute error. -/
theorem abs_of_lower (hi : ∀ᶠ n in atTop, Integrable (A n) (μ n)) (h0 : ∀ᶠ n in atTop, ∀ᵐ x ∂μ n, 0 ≤ A n x)
    (hc : 0 ≤ c) (hm : Tendsto (fun n => ∫ x, A n x ∂μ n) atTop (𝓝 c))
    (hl : ∀ ε > (0:ℝ), ∀ᶠ z in probFilter μ, c-ε < A z.1 z.2) :
    Tendsto (fun n => ∫ x, |A n x-c| ∂μ n) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop'.mpr fun ε hε => eventually_atTop.mp ?_ |>.imp fun N h n hn => h n hn.le
  have h1 : Tendsto (fun n => (μ n).real {x | ¬ c-ε/8 < A n x}) atTop (𝓝 0) := hl (ε/8) (by positivity)
  have h2 := h1.mul_const (2*c)
  rw [zero_mul] at h2
  filter_upwards [hi,h0,hm.eventually (gt_mem_nhds (show c < c+ε/4 by linarith)),
    h2.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by linarith))] with n hi h0 hm h2
  let E := toMeasurable (μ n) {x | ¬ c-ε/8 < A n x}
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  have eq : (μ n).real E = (μ n).real {x | ¬ c-ε/8 < A n x} := by simp [E,Measure.real]
  have hind : Integrable (E.indicator fun _ => 2*c) (μ n) := (integrable_const _).indicator hE
  have h := integral_mono_ae (hi.sub (integrable_const c)).abs
    (((hi.sub (integrable_const c)).add (integrable_const (ε/4))).add hind) (h0.mono fun x hx => by
      simp only [Pi.add_apply,Pi.sub_apply]
      by_cases hx' : x ∈ E
      · rw [indicator_of_mem hx']
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      · have : c-ε/8 < A n x := by
          by_contra h
          exact hx' (subset_toMeasurable _ _ h)
        rw [indicator_of_notMem hx']
        exact abs_le.mpr ⟨by linarith,by linarith⟩)
  have hs := hi.sub (integrable_const (μ := μ n) c)
  rw [integral_add' (hs.add (integrable_const _)) hind,integral_add' hs (integrable_const _),
    integral_sub' hi (integrable_const _),integral_indicator_const _ hE,integral_const,integral_const,
    probReal_univ,one_smul,one_smul,smul_eq_mul,eq] at h
  simp only [Pi.sub_apply] at h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith

/-- A quantity that exceeds another by little and has the same mean is close to it. -/
theorem abs_of_excess (ha : ∀ᶠ n in atTop, Integrable (A n) (μ n)) (hb : ∀ᶠ n in atTop, Integrable (B n) (μ n))
    (hA : Tendsto (fun n => ∫ x, |A n x-c| ∂μ n) atTop (𝓝 0)) (hB : Tendsto (fun n => ∫ x, B n x ∂μ n) atTop (𝓝 c))
    (he : Tendsto (fun n => ∫ x, max 0 (B n x-A n x) ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |B n x-c| ∂μ n) atTop (𝓝 0) := by
  have h := ((he.const_mul 2).add (hA.const_mul 2)).sub (hB.sub_const c)
  rw [mul_zero,sub_self,sub_zero,add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ h
  filter_upwards [ha,hb] with n ha hb
  have i1 : Integrable (fun x => max 0 (B n x-A n x)) (μ n) := (integrable_const (0:ℝ)).sup (hb.sub ha)
  have i2 := (ha.sub (integrable_const c)).abs
  have i3 := hb.sub (integrable_const (μ := μ n) c)
  have h := integral_mono (hb.sub (integrable_const c)).abs (((i1.const_mul 2).add (i2.const_mul 2)).sub i3) fun x => by
    simp only [Pi.add_apply,Pi.sub_apply]
    have h1 := le_max_left 0 (B n x-A n x)
    have h2 := le_max_right 0 (B n x-A n x)
    have h3 := le_abs_self (A n x-c)
    have h4 := abs_nonneg (A n x-c)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rwa [integral_sub' ((i1.const_mul 2).add (i2.const_mul 2)) i3,integral_add' (i1.const_mul 2) (i2.const_mul 2),
    integral_const_mul,integral_const_mul,integral_sub' hb (integrable_const _),integral_const,probReal_univ,one_smul] at h

/-- Two close terms and a small rest. -/
theorem abs_sum (hR : ∀ᶠ n in atTop, Integrable (R n) (μ n))
    (ha : ∀ᶠ n in atTop, Integrable (A n) (μ n)) (hb : ∀ᶠ n in atTop, Integrable (B n) (μ n))
    (hA : Tendsto (fun n => ∫ x, |A n x-a| ∂μ n) atTop (𝓝 0)) (hB : Tendsto (fun n => ∫ x, |B n x-b| ∂μ n) atTop (𝓝 0))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∫ x, |R n x-(A n x+B n x)| ∂μ n ≤ e n) :
    Tendsto (fun n => ∫ x, |R n x-(a+b)| ∂μ n) atTop (𝓝 0) := by
  have ht := (he.add hA).add hB
  simp only [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hR,ha,hb,h] with n hR ha hb h
  have i1 := (hR.sub (ha.add hb)).abs
  have i2 := (ha.sub (integrable_const a)).abs
  have i3 := (hb.sub (integrable_const b)).abs
  have h' := integral_mono (hR.sub (integrable_const (a+b))).abs ((i1.add i2).add i3) fun x => by
    simp only [Pi.add_apply,Pi.sub_apply]
    calc |R n x-(a+b)| = |(R n x-(A n x+B n x))+(A n x-a)+(B n x-b)| := by congr 1; ring
      _ ≤ _ := abs_add_three _ _ _
  rw [integral_add' (i1.add i2) i3,integral_add' i1 i2] at h'
  simp only [Pi.add_apply,Pi.sub_apply] at h'
  linarith

/-- Convergence in mean absolute error gives convergence in probability. -/
theorem prob_of_abs (hR : ∀ᶠ n in atTop, Integrable (R n) (μ n))
    (h : Tendsto (fun n => ∫ x, |R n x-c| ∂μ n) atTop (𝓝 0)) : ConvergesProb μ R c := by
  intro ε hε
  have ht := h.div_const ε
  rw [zero_div] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [hR] with n hR
  rw [le_div_iff₀ hε,mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (hR.sub (integrable_const c)).abs ε
end Lemmas

variable {w z : ℕ → ℝ} {E : Fit} {f : ℝ → ℝ} {b U α γ c : ℝ} {D S : Bins}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)

/-- The weighted number of long (`false`) or short (`true`) bins, divided by the scale of the number of bins. -/
def tally (m : Bool) (γ : ℝ) (f : ℝ → ℝ) (E : Fit) (w : ℕ → ℝ) (n : ℕ) (X : Fin n → ℝ) :=
  (countScale (Fast.gap w) n)⁻¹*RawWeight.total m ((countScale (Fast.gap w) n)⁻¹/(Fast.gap w n)^6)
    (value (ext f) γ) (E n X)

/-- The realised loss with its scale: raw heights for γ > 0, heights mixed with uniform mass 1/n for γ = 0. -/
def realised (γ : ℝ) (f : ℝ → ℝ) (E : Fit) (w : ℕ → ℝ) (n : ℕ) (X : Fin n → ℝ) :=
  (countScale (Fast.gap w) n)^2*powerLoss γ (mix γ n) (ext f) X (E n X)

variable (r : Row id (Fast.gap w) (fun i => (countScale (Fast.gap w) i)⁻¹) w z f α E) (hf : H1Density f) (P : Conditions f D S b U)
include r hf P

theorem tally_int (hg : 0 ≤ γ) (m : Bool) :
    ∀ᶠ n in atTop, Integrable (tally m γ f E w n) (iidLaw (densLaw f) n) := by
  obtain ⟨T,hR⟩ := model hf P
  have := hf.prob
  filter_upwards [r.reg.pos_w,r.obs,r.valid] with n hw ho hv
  exact ((LocateLong.weight hR hg).int ho hv hw m _).const_mul _

/-- The long bins are never fewer than their limit, in probability. -/
theorem long_lower (hS : S.Nonempty) (hg : 0 ≤ γ) (ε : ℝ) (hε : 0 < ε) :
    have := hf.dens.prob
    ∀ᶠ y in probFilter (iidLaw (densLaw (ext f))), target f γ S-ε < tally false γ f E w y.1 y.2 := by
  intro this
  obtain ⟨m⟩ := AttainedModel.build hf P hS r.power
  obtain ⟨_,H⟩ := model hf P
  have hw := AttainedCanonical.dense r.reg
  let q := fun n => z n/Λ n
  have hre := r.extend hf
  have he : PriceRows (ext f) α w q E := by
    filter_upwards [hre.near,hw.gap_top.eventually (eventually_gt_atTop 0)] with n hn hl
    rw [show q n * Λ n = z n from div_mul_cancel₀ _ hl.ne']
    exact hn
  have ht := probFilter_fst (iidLaw (densLaw (ext f)))
  have hn := probFilter_ae (iidLaw (densLaw (ext f))) he
  obtain ⟨s,t,hs,ht',hsc,hco⟩ := m.events hw (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨⟨C,_,hc⟩,hcost⟩ := m.above (p := q) hw ht (r.price.comp ht) hs ht' hsc hco hn
  have hd := hw.scales.count_top.comp ht
  have hL := hw.gap_top.comp ht
  have h := (m.long_transfer hg hd (hn.mono fun _ hx => hx.valid.1) hL hc hcost).2
  rw [AttainedModel.allocation_eq hf P hg] at h
  obtain ⟨A,hA⟩ := LocateProjection.count H hg
  have h' := h.sub ((tendsto_const_nhds (x := A)).div_atTop hd)
  rw [sub_zero] at h'
  filter_upwards [h'.eventually (lt_mem_nhds (show target f γ S-ε < target f γ S by linarith)),hn,
    hd.eventually (eventually_gt_atTop 0)] with y hy hv hd'
  refine hy.trans_le ?_
  have h1 := hA hv.valid.1 (splitAt (δ y.1) (Λ y.1))
  have hd2 : (0:ℝ) < δ y.1 := hd'
  have h2 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr h1) (inv_nonneg.mpr hd2.le)
  rw [← AttainedProbability.cut] at h2
  refine le_trans (le_of_eq ?_) h2
  simp only [Function.comp_apply,Bias.priceCount]
  rw [← sub_div,div_eq_inv_mul,← AttainedProbability.cut]

/-- **The long bins**, at every price asymptotic to L. -/
theorem long_abs (hS : S.Nonempty) (hg : 0 ≤ γ) :
    Tendsto (fun n => ∫ X, |tally false γ f E w n X-target f γ S| ∂iidLaw (densLaw f) n) atTop (𝓝 0) := by
  have := hf.prob
  obtain ⟨T,hR⟩ := model hf P
  refine abs_of_lower (tally_int r hf P hg false) ?_ (LocatePrice.positive P hS γ).le ?_ (fun ε hε => ?_)
  · filter_upwards [r.valid,r.reg.pos] with n hv hh
    filter_upwards [hv] with X hX
    refine mul_nonneg hh.le (Finset.sum_nonneg fun e he => ?_)
    unfold RawWeight.weight
    split
    · exact rpow_nonneg (hR.positive _ (RawWeight.point_mem hX.1 he false)).le _
    exact le_rfl
  · refine (LocateLong.limit r hf P hg).congr fun n => ?_
    unfold LocateRaw.mass RawTransfer.mean tally
    rw [integral_const_mul]
    rfl
  have h := long_lower r hf P hS hg ε hε
  change Tendsto (fun n => (iidLaw (densLaw (ext f)) n).real
    {x | ¬ target f γ S-ε < tally false γ f E w n x}) atTop (𝓝 0) at h
  rw [hf.law_ext] at h
  exact h

/-- **The number of bins and the loss**, once the short bins converge. -/
theorem both (hS : S.Nonempty) (hg : 0 ≤ γ)
    (h0 : Tendsto (fun n => ∫ X, |tally true 0 f E w n X-target f 0 S*c| ∂iidLaw (densLaw f) n) atTop (𝓝 0))
    (hs : Tendsto (fun n => ∫ X, |tally true γ f E w n X-target f γ S*c| ∂iidLaw (densLaw f) n) atTop (𝓝 0)) :
    (Tendsto (fun n => ∫ X, |((E n X).card:ℝ)/δ n-(target f 0 S+target f 0 S*c)| ∂iidLaw (densLaw f) n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Integrable (fun X => ((E n X).card:ℝ)/δ n) (iidLaw (densLaw f) n)) ∧
    Tendsto (fun n => ∫ X, |realised γ f E w n X-(target f γ S/2+target f γ S*c)| ∂iidLaw (densLaw f) n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Integrable (realised γ f E w n) (iidLaw (densLaw f) n) := by
  have := hf.prob
  obtain ⟨T,hR⟩ := model hf P
  have hcard : ∀ᶠ n in atTop, Integrable (fun X => ((E n X).card:ℝ)/δ n) (iidLaw (densLaw f) n) := by
    filter_upwards [r.reg.pos_w,r.obs,r.valid] with n hw ho hv
    have h := LocateCount.integrable ho hv hw 0 1
    exact (h.congr (hv.mono fun X hX => LocateCount.unit hX.1)).div_const _
  have hloss : ∀ᶠ n in atTop, Integrable (realised γ f E w n) (iidLaw (densLaw f) n) := by
    filter_upwards [LocateExpected.integrable r hf P hg,r.valid,r.reg.pos_w] with n hi hv hw
    have h : Integrable (fun X => powerLoss γ (mix γ n) (ext f) X (E n X)) (iidLaw (densLaw f) n) := by
      refine (hi (w n/2)).congr (hv.mono fun X hX => ?_)
      have : longs (E n X) (w n/2) = E n X := Finset.filter_true_of_mem fun e he => by
        have := hX.2 e he
        linarith
      simp only [this]
      rfl
    exact h.const_mul _
  refine ⟨⟨abs_sum hcard (tally_int r hf P le_rfl false) (tally_int r hf P le_rfl true) (long_abs r hf P hS le_rfl) h0
    r.reg.h_zero ?_,hcard⟩,?_,hloss⟩
  · filter_upwards [r.valid,r.reg.pos,hcard,tally_int r hf P (γ := 0) le_rfl false,
      tally_int r hf P (γ := 0) le_rfl true] with n hv hh i1 i2 i3
    have h := integral_mono_ae (i1.sub (i2.add i3)).abs (integrable_const (δ n)⁻¹) (hv.mono fun X hX => by
      simp only [Pi.add_apply,Pi.sub_apply]
      have eq : ((E n X).card:ℝ)-(RawWeight.total false ((δ n)⁻¹/(Λ n)^6) (value (ext f) 0) (E n X)+
          RawWeight.total true ((δ n)⁻¹/(Λ n)^6) (value (ext f) 0) (E n X)) =
          ∑ e ∈ E n X, if (δ n)⁻¹/(Λ n)^6 < e.2-e.1 ∧ ¬ e.2 < 1 then (1:ℝ) else 0 := by
        unfold RawWeight.total
        rw [← Finset.sum_add_distrib,Finset.cast_card,← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [RawWeight.weight,EventRaw.keep,value,rpow_zero,Bool.false_eq_true,ite_false,ite_true]
        by_cases h1 : e.2-e.1 ≤ (δ n)⁻¹/(Λ n)^6
        · simp [h1,not_lt.mpr h1]
        · by_cases h2 : e.2 < 1 <;> simp [h1,h2,not_le.mp h1]
      have hb := LocateJunction.single (m := false) (q := 1) hX.1 zero_le_one
        (F := fun e => if (δ n)⁻¹/(Λ n)^6 < e.2-e.1 ∧ ¬ e.2 < 1 then (1:ℝ) else 0)
        (fun e _ => by split <;> simp) (fun e he hne => by
          refine ite_eq_right fun h => hne ?_
          exact le_antisymm (hX.1.proper e he).2.2 (not_lt.mp h.2))
      rw [← eq] at hb
      unfold tally
      rw [div_eq_inv_mul,← mul_add,← mul_sub,abs_mul,abs_of_pos hh]
      exact mul_le_of_le_one_right hh.le hb)
    simpa using h
  have hgood := LocateShort.close r hf P hg
  obtain ⟨m⟩ := AttainedModel.build hf P hS r.power
  have hw := AttainedCanonical.dense r.reg
  have hre := r.extend hf
  have he : PriceRows (ext f) α w (fun n => z n/Λ n) E := by
    filter_upwards [hre.near,hw.gap_top.eventually (eventually_gt_atTop 0)] with n hn hl
    rw [show z n/Λ n * Λ n = z n from div_mul_cancel₀ _ hl.ne']
    exact hn
  have hint := LocateExpected.integrable r hf P hg
  have hm : ∀ᶠ n in atTop, AEStronglyMeasurable (AttainedProbability.longLoss γ (ext f) E w n)
      (iidLaw (densLaw (ext f)) n) := by
    filter_upwards [hint] with n hn
    rw [hf.law_ext]
    exact (hn (splitAt (δ n) (Λ n))).aestronglyMeasurable
  obtain ⟨hi,hl⟩ := AttainedMean.mean_abs hR m hg hw r.reg r.price he hm
  rw [hf.law_ext] at hi hl
  rw [show allocation (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) γ = target f γ S from
    AttainedModel.allocation_eq hf P hg] at hl
  refine abs_sum hloss (hi.mono fun _ h => h.const_mul _) (tally_int r hf P hg true) hl hs hgood ?_
  filter_upwards [r.reg.pos,r.reg.cube] with n hh hc
  refine (integral_congr_ae (Eventually.of_forall fun X => ?_)).le.trans (integral_const_mul _ _).le
  have hd : (0:ℝ) < δ n := inv_pos.mp hh
  have scale : (δ n)⁻¹*((n:ℝ)/Λ n) = (δ n)^2 := by
    have hc' : (n:ℝ)*(δ n)⁻¹^3 = Λ n := hc
    have hn : (n:ℝ) ≠ 0 := by
      rintro h
      have := r.reg
      rw [h,zero_mul] at hc'
      have h2 : δ n = 0 := by unfold countScale; rw [← hc']; simp
      exact hd.ne' h2
    rw [← hc']
    field_simp
  simp only [realised,tally,AttainedProbability.longLoss]
  rw [MarkedSplit.pointwise γ (ext f) X (E n X) ((δ n)⁻¹/(Λ n)^6),← AttainedProbability.cut,← scale]
  rw [← abs_of_pos hh,← abs_mul,abs_of_pos hh]
  congr 1
  simp only [id_eq]
  ring

/-- **Below the jump**: twice as many bins and three times the loss, in mean absolute error. -/
theorem abs_below (hS : S.Nonempty) (hg : 0 ≤ γ) (hx : Tendsto (offset z Λ) atTop atBot) :
    (Tendsto (fun n => ∫ X, |((E n X).card:ℝ)/δ n-2*target f 0 S| ∂iidLaw (densLaw f) n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Integrable (fun X => ((E n X).card:ℝ)/δ n) (iidLaw (densLaw f) n)) ∧
    Tendsto (fun n => ∫ X, |realised γ f E w n X-3*(target f γ S/2)| ∂iidLaw (densLaw f) n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Integrable (realised γ f E w n) (iidLaw (densLaw f) n) := by
  have := hf.prob
  obtain ⟨T,hR⟩ := model hf P
  have h (g : ℝ) (hg : 0 ≤ g) :
      Tendsto (fun n => ∫ X, |tally true g f E w n X-target f g S*1| ∂iidLaw (densLaw f) n) atTop (𝓝 0) := by
    rw [mul_one]
    refine abs_of_excess (tally_int r hf P hg false) (tally_int r hf P hg true) (long_abs r hf P hS hg) ?_ ?_
    · refine (short_all r hf P hg hx).congr fun n => ?_
      unfold LocateRaw.mass RawTransfer.mean tally
      rw [integral_const_mul]
      rfl
    obtain ⟨e,he,hle⟩ := short_excess r hf P (LocateLong.weight hR hg)
      fun x hx => rpow_nonneg (hR.positive x hx).le _
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => le_max_left ..) ?_ he
    filter_upwards [hle,r.reg.pos] with n hn hh
    refine ((integral_congr_ae (Eventually.of_forall fun X => ?_)).le.trans (integral_const_mul _ _).le).trans hn
    simp only [tally]
    rw [mul_max_of_nonneg _ _ hh.le,mul_zero,mul_sub]
  have h' := both r hf P hS hg (h 0 le_rfl) (h γ hg)
  rw [show target f 0 S+target f 0 S*1 = 2*target f 0 S by ring,
    show target f γ S/2+target f γ S*1 = 3*(target f γ S/2) by ring] at h'
  exact h'

/-- **Above the jump**: the best number of bins and the best loss, in mean absolute error. -/
theorem abs_above (hS : S.Nonempty) (hg : 0 ≤ γ) (hx : Tendsto (offset z Λ) atTop atTop) :
    (Tendsto (fun n => ∫ X, |((E n X).card:ℝ)/δ n-target f 0 S| ∂iidLaw (densLaw f) n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Integrable (fun X => ((E n X).card:ℝ)/δ n) (iidLaw (densLaw f) n)) ∧
    Tendsto (fun n => ∫ X, |realised γ f E w n X-target f γ S/2| ∂iidLaw (densLaw f) n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Integrable (realised γ f E w n) (iidLaw (densLaw f) n) := by
  have := hf.prob
  obtain ⟨T,hR⟩ := model hf P
  have h (g : ℝ) (hg : 0 ≤ g) :
      Tendsto (fun n => ∫ X, |tally true g f E w n X-target f g S*0| ∂iidLaw (densLaw f) n) atTop (𝓝 0) := by
    have h := (LocateProbe.vanish r hf P hg hx).sub (LocateShort.limit r hf P hg)
    simp only [sub_sub_cancel,sub_zero] at h
    refine h.congr' ?_
    filter_upwards [r.valid,r.reg.pos] with n hv hh
    unfold LocateRaw.mass RawTransfer.mean
    refine (integral_const_mul _ _).symm.trans (integral_congr_ae (hv.mono fun X hX => ?_))
    simp only [mul_zero,sub_zero,tally]
    refine (abs_of_nonneg (mul_nonneg hh.le (Finset.sum_nonneg fun e he => ?_))).symm
    unfold RawWeight.weight
    split
    · exact rpow_nonneg (hR.positive _ (RawWeight.point_mem hX.1 he true)).le _
    exact le_rfl
  have h' := both r hf P hS hg (h 0 le_rfl) (h γ hg)
  simp only [mul_zero,add_zero] at h'
  exact h'

end OracleCount.PriceSides
