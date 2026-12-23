module

public import SharpCount.KappaConst
public import SharpCount.ThinNear
import Mathlib.Tactic

/-! # The number of up-crossings of near fits (Lemma 19)

On an interval where f is positive the tube rate tends to countC (f|f'|)^{1/3} as the width tends to
zero, by dominated convergence. The part of {f > 0} outside finitely many such intervals carries few
up-crossings and little of the integral. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {l r : ℝ}

/-- The integrand (f|f'|)^{1/3} of the count. -/
def countRate (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x * |deriv f x|)^(1/3:ℝ)

/-- The integrand for the extended density. It is nonnegative everywhere. -/
def countExt (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (ext f x * |(Ioc (0:ℝ) 1).indicator (deriv f) x|)^(1/3:ℝ)

theorem countExt_eq {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : countExt f x = countRate f x := by
  rw [countExt, countRate, ext_eq (Ioc_subset_Icc_self hx), indicator_of_mem hx]

theorem countExt_nonneg (h : H1Density f) (x : ℝ) : 0 ≤ countExt f x :=
  Real.rpow_nonneg (mul_nonneg (h.dens.nonneg x) (abs_nonneg _)) _

theorem countExt_int (h : H1Density f) : IntegrableOn (countExt f) (Ioc 0 1) := by
  have h1 := rate_integrable h.dens
  have h0 (x : ℝ) : 0 ≤ ext f x * |(Ioc (0:ℝ) 1).indicator (deriv f) x| :=
    mul_nonneg (h.dens.nonneg x) (abs_nonneg _)
  have e (x : ℝ) : ((ext f x * |(Ioc (0:ℝ) 1).indicator (deriv f) x|)^(2/3:ℝ))^(1/2:ℝ) =
      countExt f x := by
    rw [← Real.rpow_mul (h0 x), countExt]; norm_num
  have h2 := h1.aestronglyMeasurable.aemeasurable.pow_const (1/2:ℝ)
  simp only [e] at h2
  refine ((integrable_const (1:ℝ)).add h1).mono' h2.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h3 := countExt_nonneg h x
  have h4 : (ext f x * |(Ioc (0:ℝ) 1).indicator (deriv f) x|)^(2/3:ℝ) = countExt f x ^ 2 := by
    rw [countExt, ← Real.rpow_natCast, ← Real.rpow_mul (h0 x)]; norm_num
  rw [Real.norm_of_nonneg h3, Pi.add_apply, h4]
  nlinarith [sq_nonneg (countExt f x - 1)]

theorem countRate_int (h : H1Density f) : IntegrableOn (countRate f) (Icc 0 1) :=
  (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).mpr
    ((countExt_int h).congr_fun (fun _ hx => countExt_eq hx) measurableSet_Ioc)

/-- The tube rate tends to the count rate in the mean. -/
theorem tubeRate_lim (h : H1Density f) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hp : ∀ x ∈ Icc l r, 0 < f x) :
    Tendsto (fun a => ∫ x in l..r, tubeRate tubeDensity a |deriv f x| (f x)) (𝓝[>] 0)
      (𝓝 (countC * ∫ x in l..r, countRate f x)) := by
  obtain ⟨C, hC, hω⟩ := tubeDensity_bounded
  have hsub : Ioc l r ⊆ Ioc 0 1 := Ioc_subset_Ioc hl hr
  have hp' : ∀ x ∈ Ioc l r, 0 < f x := fun x hx => hp x (Ioc_subset_Icc_self hx)
  rw [← intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_of_le hlr.le]
  have hi : IntegrableOn (countRate f) (Ioc l r) :=
    (countRate_int h).mono_set (hsub.trans Ioc_subset_Icc_self)
  refine tendsto_integral_filter_of_dominated_convergence (fun x => C * countRate f x) ?_ ?_
    (hi.const_mul C) ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have h1 := rateAt_aemeas h.dens tubeDensity_spec tilt_scale ha measurableSet_Ioc hsub
      (fun x hx => by rw [ext_eq (Ioc_subset_Icc_self (hsub hx))]; exact hp' x hx)
    refine (h1.congr ?_).aestronglyMeasurable
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    simp only [rateAt, ext_eq (Ioc_subset_Icc_self (hsub hx)), indicator_of_mem (hsub hx)]
  · filter_upwards [self_mem_nhdsWithin] with a ha
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    have hfx := hp' x hx
    rw [Real.norm_of_nonneg (tubeRate_nonneg tubeDensity_spec ha (abs_nonneg _) hfx)]
    rcases eq_or_ne (deriv f x) 0 with h0 | h0
    · rw [h0, abs_zero, tubeRate_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)
    · have h1 : 0 < |deriv f x| := abs_pos.mpr h0
      rw [tubeRate, countRate, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hω _ (mul_pos ha (by positivity))) (by positivity)
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    have hfx := hp' x hx
    rcases eq_or_ne (deriv f x) 0 with h0 | h0
    · simp [h0, tubeRate_zero, countRate]
    · have h1 : 0 < |deriv f x| := abs_pos.mpr h0
      simp only [tubeRate, countRate]
      rw [mul_comm countC]
      refine Tendsto.const_mul _ (countC_lim.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩))
      · have : Tendsto (fun a : ℝ => a * (|deriv f x|/f x^2)^(1/3:ℝ)) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_id.mul_const ((|deriv f x|/f x^2)^(1/3:ℝ))).tendsto (0:ℝ)
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact mul_pos ha (by positivity)

/-- The limit on an interval where f is positive. -/
theorem ups_piece (h : H1Density f) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hp : ∀ x ∈ Icc l r, 0 < f x) {ϑ δ : ℝ} (hϑ : 0 < ϑ) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ Mostly f δ fun n X => ∀ B, Excess f X B e →
      |(ups X B (Icc l r) : ℝ) / (n:ℝ)^(2/3:ℝ) - countC * ∫ x in l..r, countRate f x| ≤ ϑ := by
  obtain ⟨a₀, ha₀, h1⟩ := ups_rate h hl hlr hr hp (half_pos hϑ) hδ
  have h2 := (tubeRate_lim h hl hlr hr hp).eventually (Metric.closedBall_mem_nhds _ (half_pos hϑ))
  obtain ⟨a, h3, h4, h5⟩ := (h2.and (Ioc_mem_nhdsGT ha₀)).exists
  obtain ⟨e, he, h6⟩ := h1 a h4 h5
  refine ⟨e, he, h6.transfer le_rfl (Eventually.of_forall fun n X hX B hB => ?_)⟩
  have h7 : |(∫ x in l..r, tubeRate tubeDensity a |deriv f x| (f x)) -
    countC * ∫ x in l..r, countRate f x| ≤ ϑ/2 := h3
  exact (abs_sub_le _ _ _).trans ((add_le_add (hX B hB) h7).trans_eq (add_halves ϑ))

/-! ### All intervals together -/

/-- Up-crossings add up over strictly separated intervals. -/
theorem ups_split {n : ℕ} (X : Fin n → ℝ) (B : Bins) (s : Finset (ℝ × ℝ))
    (hs : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 < q.1 ∨ q.2 < p.1) :
    ups X B univ = (∑ p ∈ s, ups X B (Icc p.1 p.2)) + ups X B (cover s)ᶜ := by
  classical
  have h1 : ups X B (cover s) = ∑ p ∈ s, ups X B (Icc p.1 p.2) := by
    induction s using Finset.induction_on with
    | empty => simp [cover, ups]
    | insert p s hp ih =>
      rw [Finset.sum_insert hp, ← ih fun a ha b hb => hs a (Finset.mem_insert_of_mem ha) b
        (Finset.mem_insert_of_mem hb), ← ups_disjoint]
      · congr 1
        ext x; simp [mem_cover]
      · refine Set.disjoint_left.mpr fun x hx hx' => ?_
        obtain ⟨q, hq, h2⟩ := mem_cover.mp hx'
        have h3 : p ≠ q := fun h => hp (h ▸ hq)
        rcases hs p (Finset.mem_insert_self _ _) q (Finset.mem_insert_of_mem hq) h3 with h4 | h4
        · linarith [hx.2, h2.1]
        · linarith [hx.1, h2.2]
  rw [← h1, ← ups_disjoint X B disjoint_compl_right, union_compl_self]

/-- The part of the integral outside a family is an integral over {f > 0} outside it. -/
theorem countRate_split (h : H1Density f) {s : Finset (ℝ × ℝ)} (hs : Family s) :
    ∫ x in (0:ℝ)..1, countRate f x = (∑ p ∈ s, ∫ x in p.1..p.2, countRate f x) +
      ∫ x in Ioc 0 1 ∩ (posSet f \ cover s), countExt f x := by
  have hc := (cover_closed s).measurableSet
  have hP : MeasurableSet (posSet f) := by
    have : posSet f = Icc 0 1 ∩ {x | 0 < ext f x} := by
      ext x
      refine and_congr_right fun hx => ?_
      rw [mem_ofPred_eq, ext_eq hx]
    rw [this]
    exact measurableSet_Icc.inter (measurableSet_lt measurable_const h.dens.cont.measurable)
  rw [hs.sum_integral_eq (countRate_int h), ← integral_inter_unit hs.sub,
    intervalIntegral.integral_of_le zero_le_one,
    ← integral_inter_add_sdiff hc ((countRate_int h).mono_set Ioc_subset_Icc_self)]
  congr 1
  symm
  rw [setIntegral_congr_fun (measurableSet_Ioc.inter (hP.diff hc)) fun x hx =>
    countExt_eq (f := f) hx.1]
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioc.diff hc)
    (fun x hx => ⟨hx.1, hx.2.2⟩) fun x hx => ?_
  have h1 : f x = 0 := by
    refine le_antisymm (not_lt.mp fun h2 => hx.2 ⟨hx.1.1, ⟨Ioc_subset_Icc_self hx.1.1, h2⟩,
      hx.1.2⟩) (h.nonneg x (Ioc_subset_Icc_self hx.1.1))
  simp [countRate, h1]

/-- A positive lower bound for finitely many positive numbers. -/
theorem exists_least {ι : Type*} (s : Finset ι) {E : ι → ℝ} (hE : ∀ i ∈ s, 0 < E i) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ i ∈ s, e ≤ E i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert i s hi ih =>
    obtain ⟨e, he, he1, h⟩ := ih fun j hj => hE j (Finset.mem_insert_of_mem hj)
    refine ⟨min e (E i), lt_min he (hE i (Finset.mem_insert_self _ _)),
      (min_le_left _ _).trans he1, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h j hj)

/-- **Lemma 19.** For each accuracy and each failure probability, all partitions of small enough
excess have nearly the same number of up-crossings. -/
theorem ups_limit (h : H1Density f) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ e : ℝ, 0 < e ∧
    Mostly f δ fun n X => ∀ B, Excess f X B e → |(ups X B univ : ℝ) / (n:ℝ)^(2/3:ℝ) -
      countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ ε := by
  have hκ := countC_pos
  let ε₁ := min (δ/2*(ε/8)) (ε/8)
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨θ₁, hθ₁, hthin⟩ := thin_region h hε₁
  obtain ⟨θ₂, hθ₂, hsmall⟩ := integral_small (countExt_int h) (countExt_nonneg h)
    (show 0 < ε/4/countC by positivity)
  obtain ⟨s, lo, hlo, hs, hsep, hf, hsθ⟩ := exists_thin_cover h (lt_min hθ₁ hθ₂)
  let ϑ := ε/(4*(s.card+1))
  have hϑ : 0 < ϑ := by positivity
  let δ' := δ/(2*(s.card+1))
  have hδ' : 0 < δ' := by positivity
  have hpiece (p) (hp : p ∈ s) := ups_piece h (hs.mem p hp).1 (hs.mem p hp).2.1 (hs.mem p hp).2.2
    (fun x hx => hlo.trans_le (hf x (mem_cover.mpr ⟨p, hp, hx⟩))) hϑ hδ'
  choose! E hE hEm using hpiece
  obtain ⟨e, he, he1, heE⟩ := exists_least s hE
  have hall := Mostly.ball s hEm
  have hout : Mostly f (δ/2) fun n X => ∀ B, Excess f X B 1 →
      (ups X B (cover s)ᶜ : ℝ) ≤ ε/4*(n:ℝ)^(2/3:ℝ) := by
    filter_upwards [hthin (cover s) (cover_closed s) (cover_frontier s)
      (hsθ.trans (min_le_left _ _)), eventually_gt_atTop 0] with n ⟨V, hV0, hVi, hVm, hV⟩ hn
    have := sampleLaw_prob h n
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hT : 0 < (n:ℝ)^(2/3:ℝ) := by positivity
    refine event_of_mean hV0 hVi hVm (M := ε/8*(n:ℝ)^(2/3:ℝ)) (by positivity) ?_ ?_
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hT.le
    · filter_upwards [hV] with X hX hVX B hB
      have h1 := hX B 1 hB
      have h2 := mul_le_mul_of_nonneg_right (min_le_right (δ/2*(ε/8)) (ε/8)) hT.le
      change ε₁*_ ≤ _ at h2
      rw [mul_one] at h1
      linarith
  have hcard : (s.card:ℝ)*δ' + δ/2 ≤ δ := by
    have : (s.card:ℝ)*δ' ≤ δ/2 := by
      simp only [δ']
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  refine ⟨e, he, (hall.and hout).transfer hcard ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨h1, h2⟩ B hB
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(2/3:ℝ) := by positivity
  have k1 : |∑ p ∈ s, ((ups X B (Icc p.1 p.2) : ℝ)/(n:ℝ)^(2/3:ℝ) -
      countC * ∫ x in p.1..p.2, countRate f x)| ≤ ε/4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p hp =>
      h1 p hp B (hB.mono (heE p hp))).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [ϑ]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have k2 : (ups X B (cover s)ᶜ : ℝ)/(n:ℝ)^(2/3:ℝ) ≤ ε/4 := by
    rw [div_le_iff₀ hT]; exact h2 B (hB.mono he1)
  have k2' : 0 ≤ (ups X B (cover s)ᶜ : ℝ)/(n:ℝ)^(2/3:ℝ) := by positivity
  have k3 := hsmall _ (inter_subset_left (s := Ioc (0:ℝ) 1) (t := posSet f \ cover s))
    ((measureReal_mono inter_subset_right (measure_ne_top_of_subset (sdiff_subset.trans
      (sep_subset _ _)) (by simp))).trans (hsθ.trans (min_le_right _ _)))
  rw [le_div_iff₀ hκ, mul_comm] at k3
  have k3' : 0 ≤ countC * ∫ x in Ioc 0 1 ∩ (posSet f \ cover s), countExt f x :=
    mul_nonneg hκ.le (integral_nonneg fun x => countExt_nonneg h x)
  have e1 : (ups X B univ : ℝ)/(n:ℝ)^(2/3:ℝ) - countC * ∫ x in (0:ℝ)..1, countRate f x =
      (∑ p ∈ s, ((ups X B (Icc p.1 p.2) : ℝ)/(n:ℝ)^(2/3:ℝ) -
        countC * ∫ x in p.1..p.2, countRate f x)) + (ups X B (cover s)ᶜ : ℝ)/(n:ℝ)^(2/3:ℝ) -
      countC * ∫ x in Ioc 0 1 ∩ (posSet f \ cover s), countExt f x := by
    rw [ups_split X B s hsep, countRate_split h hs, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.mul_sum]
    push_cast; ring
  change |_ - countC * ∫ x in (0:ℝ)..1, countRate f x| ≤ ε
  rw [e1]
  rw [abs_le] at k1 ⊢
  constructor <;> linarith [k1.1, k1.2]

/-- The same for an excess that tends to zero, with probability tending to one. -/
theorem ups_limit_seq (h : H1Density f) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : WHP f fun n X => ∀ B, Excess f X B (e n) →
      |(ups X B univ : ℝ) / (n:ℝ)^(2/3:ℝ) -
        countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ ε := by
  intro δ hδ
  obtain ⟨e₀, he₀, hev⟩ := ups_limit h hε hδ
  exact Mostly.transfer hev le_rfl ((he.eventually_le_const he₀).mono fun n hn X hX B hB =>
    hX B (hB.mono hn))

end OracleCount.SharpCount
