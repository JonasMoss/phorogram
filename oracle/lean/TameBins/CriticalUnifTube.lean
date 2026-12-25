module

public import TameBins.CriticalUnifSmooth
import Mathlib.Tactic

/-!
# Tube time under a transport

A map S close to the identity carries the density g to φ, and a partition B to B'. If the gap moves
by at most s times the count times the length of the bin, then the tube times of B and B' are
close. The shift is bounded by the square of the length of the bin, and the integral of this square
is at most a multiple of the loss. In a bin of large height the loss itself is large.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount.Unif
open GeneralPilot SharpRisk SharpCount
variable {φ g : ℝ → ℝ} {n : ℕ} {X X' : Fin n → ℝ} {B B' : Bins} {lo hi c l r s a Λ T : ℝ}

/-! ### The loss and the lengths of the bins -/

/-- A constant is a bad fit for a function with slope at least c. -/
theorem steep_loss (hc : 0 ≤ c) (hlr : l ≤ r) (hg : ContinuousOn g (Icc l r))
    (h : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x ≤ y → c*(y-x) ≤ g y - g x) (H : ℝ) :
    c^2/24*(r-l)^3 ≤ ∫ x in l..r, (H - g x)^2 := by
  let m := (l+r)/2
  have hm1 : l ≤ m := by simp only [m]; linarith
  have hm2 : m ≤ r := by simp only [m]; linarith
  have hi : ContinuousOn (fun x => (H - g x)^2) (Icc l r) := (continuousOn_const.sub hg).pow 2
  have i1 : IntervalIntegrable (fun x => (H - g x)^2) volume l m :=
    (hi.mono (Icc_subset_Icc_right hm2)).intervalIntegrable_of_Icc hm1
  have i2 : IntervalIntegrable (fun x => (H - g x)^2) volume m r :=
    (hi.mono (Icc_subset_Icc_left hm1)).intervalIntegrable_of_Icc hm2
  have hq (p q : ℝ) : (∫ x in p..q, c^2*(x-m)^2) = c^2*((q-m)^3-(p-m)^3)/3 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x => x^2), integral_pow]
    norm_num; ring
  have hqi (p q : ℝ) : IntervalIntegrable (fun x => c^2*(x-m)^2) volume p q :=
    (by fun_prop : Continuous fun x : ℝ => c^2*(x-m)^2).intervalIntegrable _ _
  have hmm : m ∈ Icc l r := ⟨hm1, hm2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have n1 : 0 ≤ ∫ x in l..m, (H - g x)^2 :=
    intervalIntegral.integral_nonneg_of_forall hm1 fun _ => sq_nonneg _
  have n2 : 0 ≤ ∫ x in m..r, (H - g x)^2 :=
    intervalIntegral.integral_nonneg_of_forall hm2 fun _ => sq_nonneg _
  rcases le_total H (g m) with hH | hH
  · have := intervalIntegral.integral_mono_on hm2 (hqi m r) i2 fun x hx => by
      have k1 := h m hmm x ⟨hm1.trans hx.1, hx.2⟩ hx.1
      have k2 : 0 ≤ c*(x-m) := mul_nonneg hc (by linarith [hx.1])
      rw [← mul_pow, sub_sq_comm]
      exact pow_le_pow_left₀ k2 (by linarith) 2
    rw [hq] at this
    have e : c^2*((r-m)^3-(m-m)^3)/3 = c^2/24*(r-l)^3 := by simp only [m]; ring
    linarith
  · have := intervalIntegral.integral_mono_on hm1 (hqi l m) i1 fun x hx => by
      have k1 := h x ⟨hx.1, hx.2.trans hm2⟩ m hmm hx.2
      have k2 : 0 ≤ c*(m-x) := mul_nonneg hc (by linarith [hx.2])
      rw [← mul_pow, ← neg_sq, show -(c*(x-m)) = c*(m-x) by ring]
      exact pow_le_pow_left₀ k2 (by linarith) 2
    rw [hq] at this
    have e : c^2*((m-m)^3-(l-m)^3)/3 = c^2/24*(r-l)^3 := by simp only [m]; ring
    linarith

/-- The length of the bin at x. -/
def len (B : Bins) (x : ℝ) : ℝ := ∑ e ∈ B, (Ico e.1 e.2).indicator (fun _ => e.2 - e.1) x

theorem len_eq (h : FreePartition B) {e : ℝ × ℝ} (he : e ∈ B) {x : ℝ} (hx : x ∈ Ico e.1 e.2) :
    len B x = e.2 - e.1 := by
  rw [len, Finset.sum_eq_single_of_mem e he, indicator_of_mem hx]
  intro f hf hfe
  exact indicator_of_notMem (fun hy => Set.disjoint_left.mp (h.disjoint hf he hfe) hy hx) _

/-- The integral of a function over [0,1] is the sum over the bins. -/
theorem sum_bins (h : FreePartition B) {F : ℝ → ℝ} (hF : ∀ e ∈ B, IntegrableOn F (Ico e.1 e.2)) :
    IntervalIntegrable F volume 0 1 ∧
      (∫ x in (0:ℝ)..1, F x) = ∑ e ∈ B, ∫ x in e.1..e.2, F x := by
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one, ← h.union_eq]
    exact (integrableOn_finset_iUnion (s := B)).mpr hF
  · rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc, ← h.union_eq,
      integral_biUnion_finset B (fun _ _ => measurableSet_Ico) h.disjoint hF]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [intervalIntegral.integral_of_le (h.proper e he).2.1.le, ← integral_Ico_eq_integral_Ioc]

theorem cont_of (hg : H1Density g) : ContinuousOn g (Icc 0 1) := by
  have := hg.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this

theorem loss_int (hg : H1Density g) (hB : FreePartition B) (X : Fin n → ℝ) :
    IntervalIntegrable (fun x => (histogram X B x - g x)^2) volume 0 1 := by
  refine (sum_bins hB fun e he => ?_).1
  obtain ⟨e0, e1, e2⟩ := hB.proper e he
  have : ContinuousOn (fun x => (sampleHeight X e.1 e.2 - g x)^2) (Icc e.1 e.2) :=
    (continuousOn_const.sub ((cont_of hg).mono (Icc_subset_Icc e0 e2))).pow 2
  refine ((integrableOn_Icc_iff_integrableOn_Ico).mp this.integrableOn_Icc).congr_fun
    (fun x hx => ?_) measurableSet_Ico
  simp only [hB.histogram_eq X he hx]

/-- The mean squared length of the bin at a point is bounded by the loss. -/
theorem len_loss (hg : H1Density g) (hN : Nice g lo hi c) (hc : 0 < c) (hB : FreePartition B)
    (X : Fin n → ℝ) : IntervalIntegrable (fun x => len B x^2) volume 0 1 ∧
      (∫ x in (0:ℝ)..1, len B x^2) ≤ 24/c^2*histLoss g X B := by
  have hl (e) (he : e ∈ B) : EqOn (fun _ => (e.2-e.1)^2) (fun x => len B x^2) (Ico e.1 e.2) :=
    fun x hx => by simp only [len_eq hB he hx]
  obtain ⟨h1, h2⟩ := sum_bins hB (F := fun x => len B x^2) fun e he =>
    (integrableOn_const (by simp)).congr_fun (hl e he) measurableSet_Ico
  refine ⟨h1, ?_⟩
  obtain ⟨-, h3⟩ := sum_bins hB (F := fun x => (histogram X B x - g x)^2) fun e he => by
    have := loss_int hg hB X
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one] at this
    exact this.mono_set (Ico_subset_Ico (hB.proper e he).1 (hB.proper e he).2.2)
  rw [h2, histLoss, h3, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨e0, e1, e2⟩ := hB.proper e he
  have hsub : Icc e.1 e.2 ⊆ Icc 0 1 := Icc_subset_Icc e0 e2
  have k1 : (∫ x in e.1..e.2, len B x^2) = (e.2-e.1)^3 := by
    rw [intervalIntegral.integral_of_le e1.le, ← integral_Ico_eq_integral_Ioc,
      ← setIntegral_congr_fun measurableSet_Ico (hl e he), setIntegral_const,
      Real.volume_real_Ico_of_le e1.le, smul_eq_mul]
    ring
  have k2 : (∫ x in e.1..e.2, (histogram X B x - g x)^2) =
      ∫ x in e.1..e.2, (sampleHeight X e.1 e.2 - g x)^2 := by
    rw [intervalIntegral.integral_of_le e1.le, intervalIntegral.integral_of_le e1.le,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico fun x hx => by
      simp only [hB.histogram_eq X he hx]
  have k3 : c^2/24*(e.2-e.1)^3 ≤ ∫ x in e.1..e.2, (sampleHeight X e.1 e.2 - g x)^2 := by
    have hgc := (cont_of hg).mono hsub
    rcases hN.steep with h | h
    · exact steep_loss hc.le e1.le hgc (fun x hx y hy => h x (hsub hx) y (hsub hy)) _
    · have := steep_loss hc.le e1.le hgc.neg (fun x hx y hy hxy => by
        have := h x (hsub hx) y (hsub hy) hxy
        simp only [Pi.neg_apply]; linarith) (-sampleHeight X e.1 e.2)
      refine this.trans_eq (intervalIntegral.integral_congr fun x _ => ?_)
      simp only [Pi.neg_apply]; ring
  rw [k1, k2]
  calc (e.2-e.1)^3 = 24/c^2*(c^2/24*(e.2-e.1)^3) := by field_simp
    _ ≤ _ := by gcongr

/-! ### The tube time -/

/-- An integral for the law of one observation. -/
theorem law_int (h : H1Density g) (F : ℝ → ℝ) :
    (∫ x, F x ∂densLaw g) = ∫ x in (0:ℝ)..1, F x * g x := by
  rw [densLaw, integral_withDensity_eq_integral_toReal_smul₀
    (((cont_of h).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).ennreal_ofReal
    (by simp), intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  simp only [ENNReal.toReal_ofReal (h.nonneg x (Ioc_subset_Icc_self hx)), smul_eq_mul, mul_comm]

/-- The integrand of the tube time. -/
def tubeFun (a T l r : ℝ) (X : Fin n → ℝ) (B : Bins) : ℝ → ℝ :=
  (Ioc l r).indicator fun x => tri a (gap X B x/T)

theorem tubeFun_meas (a T l r : ℝ) (X : Fin n → ℝ) (B : Bins) : Measurable (tubeFun a T l r X B) :=
  ((continuous_tri a).measurable.comp ((measurable_gap X B).div_const T)).indicator
    measurableSet_Ioc

theorem tubeFun_mem (ha : 0 < a) (T l r : ℝ) (X : Fin n → ℝ) (B : Bins) (x : ℝ) :
    tubeFun a T l r X B x ∈ Icc 0 (1/a) := by
  unfold tubeFun
  by_cases hx : x ∈ Ioc l r
  · rw [indicator_of_mem hx]; exact ⟨tri_ge_zero ha _, bump_le ha _⟩
  · rw [indicator_of_notMem hx]; exact ⟨le_rfl, by positivity⟩

theorem histTube_law (h : H1Density g) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) (X : Fin n → ℝ) (B : Bins) :
    histTube a g X B l r/T = ∫ x, tubeFun a T l r X B x ∂densLaw g := by
  rw [law_int h, histTube_eq hT hn, intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_of_le zero_le_one, ← integral_div]
  have e : ∀ x, tubeFun a T l r X B x*g x =
      (Ioc l r).indicator (fun x => tri a (gap X B x/T)*(T*g x)/T) x := fun x => by
    unfold tubeFun
    by_cases hx : x ∈ Ioc l r
    · rw [indicator_of_mem hx, indicator_of_mem hx]; field_simp
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  simp only [e]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc hl hr)]

/-- The points near an end of the interval. -/
def ends (l r s : ℝ) : Set ℝ := Icc (l-s) (l+s) ∪ Icc (r-s) (r+s)

/-- The difference of the integrands at one point. -/
theorem point_shift (hN : Nice g lo hi c) (hhi : 1 ≤ hi) (hs : 0 ≤ s) (ha : 0 < a) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hB : FreePartition B) {x y : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hy : |y - x| ≤ s)
    (hgap : ∀ b ∈ B, x ∈ Ico b.1 b.2 →
      |gap X' B' y - gap X B x| ≤ s*(n*sampleMass X b.1 b.2)*(b.2-b.1)) :
    |tubeFun a T l r X' B' y - tubeFun a T l r X B x| ≤ 1/a*(ends l r s).indicator 1 x +
      2*hi*s*T^2/a^2*len B x^2 + 1/a*(histogram X B x - g x)^2 := by
  have h1 := tubeFun_mem ha T l r X' B' y
  have h2 := tubeFun_mem ha T l r X B x
  have h3 : |tubeFun a T l r X' B' y - tubeFun a T l r X B x| ≤ 1/a :=
    abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have p1 : 0 ≤ 2*hi*s*T^2/a^2*len B x^2 := by positivity
  have p2 : 0 ≤ 1/a*(histogram X B x - g x)^2 := by positivity
  have hy := abs_le.mp hy
  by_cases hE : x ∈ ends l r s
  · rw [indicator_of_mem hE, Pi.one_apply, mul_one]; linarith
  rw [indicator_of_notMem hE, mul_zero, zero_add]
  have hiff : y ∈ Ioc l r ↔ x ∈ Ioc l r := by
    simp only [ends, mem_union, mem_Icc, not_or, not_and, not_le] at hE
    constructor <;> rintro ⟨q1, q2⟩ <;> constructor
    · by_contra! hc; linarith [hE.1 (by linarith [hy.2])]
    · by_contra! hc; linarith [hE.2 (by linarith)]
    · by_contra! hc; linarith [hE.1 (by linarith)]
    · by_contra! hc; linarith [hE.2 (by linarith [hy.2])]
  by_cases hxm : x ∈ Ioc l r
  swap
  · rw [tubeFun, tubeFun, indicator_of_notMem hxm, indicator_of_notMem (hiff.not.mpr hxm), sub_zero,
      abs_zero]
    positivity
  obtain ⟨b, hb, hxb⟩ := hB.covers x hx
  obtain ⟨-, hb1, -⟩ := hB.proper b hb
  rw [len_eq hB hb hxb, hB.histogram_eq X hb hxb]
  set H := sampleHeight X b.1 b.2
  have hw : 0 < b.2-b.1 := by linarith
  have hgx := hN.upper x (Ico_subset_Icc_self hx)
  rcases le_total H (2*hi) with hH | hH
  · have k1 : |tubeFun a T l r X' B' y - tubeFun a T l r X B x| ≤
        |gap X' B' y - gap X B x|/T/a^2 := by
      rw [tubeFun, tubeFun, indicator_of_mem hxm, indicator_of_mem (hiff.mpr hxm)]
      refine (tri_dist ha _ _).trans_eq ?_
      rw [← sub_div, abs_div, abs_of_pos hT]
    have k2 : sampleMass X b.1 b.2 = H*(b.2-b.1) := by
      simp only [H, sampleHeight]; field_simp
    have k3 : |gap X' B' y - gap X B x|/T/a^2 ≤ s*(n*(H*(b.2-b.1)))*(b.2-b.1)/T/a^2 := by
      rw [← k2]; gcongr; exact hgap b hb hxb
    have k4 : s*(n*(H*(b.2-b.1)))*(b.2-b.1)/T/a^2 = s*T^2/a^2*(b.2-b.1)^2*H := by
      rw [hn]; field_simp
    have k5 : s*T^2/a^2*(b.2-b.1)^2*H ≤ s*T^2/a^2*(b.2-b.1)^2*(2*hi) := by gcongr
    have k6 : s*T^2/a^2*(b.2-b.1)^2*(2*hi) = 2*hi*s*T^2/a^2*(b.2-b.1)^2 := by ring
    have p3 : 0 ≤ 1/a*(H - g x)^2 := by positivity
    linarith
  · have k1 : 1 ≤ (H - g x)^2 := one_le_pow₀ (by linarith)
    have k2 : 1/a*1 ≤ 1/a*(H - g x)^2 := by gcongr
    have p3 : 0 ≤ 2*hi*s*T^2/a^2*(b.2-b.1)^2 := by positivity
    linarith

/-- **Tube time under a transport.** -/
theorem tube_shift (hg : H1Density g) (hφ : H1Density φ) (hN : Nice g lo hi c) (hhi : 1 ≤ hi)
    (hc : 0 < c) (hs : 0 ≤ s) (ha : 0 < a) (hT : 0 < T) (hn : (n:ℝ) = T^3) {S : ℝ → ℝ}
    (hS : Measurable S) (hSx : ∀ x ∈ Icc (0:ℝ) 1, |S x - x| ≤ s)
    (hmap : (densLaw g).map S = densLaw φ) (hB : FreePartition B)
    (hgap : ∀ b ∈ B, ∀ x ∈ Ico b.1 b.2,
      |gap X' B' (S x) - gap X B x| ≤ s*(n*sampleMass X b.1 b.2)*(b.2-b.1))
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (hL : T^2*histLoss g X B ≤ Λ) :
    |histTube a φ X' B' l r/T - histTube a g X B l r/T| ≤
      hi*(4*s/a + 48*hi*s*Λ/(a^2*c^2) + Λ/(a*T^2)) := by
  have := hg.prob
  have hu := tubeFun_meas a T l r X B
  have hv := tubeFun_meas a T l r X' B'
  have hint {u : ℝ → ℝ} (hu : Measurable u) (hb : ∀ x, u x ∈ Icc 0 (1/a)) :
      Integrable u (densLaw g) :=
    Integrable.of_bound hu.aestronglyMeasurable (1/a) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)
  have hi1 : Integrable (fun x => tubeFun a T l r X' B' (S x)) (densLaw g) :=
    hint (hv.comp hS) fun x => tubeFun_mem ha T l r X' B' _
  have hi2 := hint hu fun x => tubeFun_mem ha T l r X B x
  rw [histTube_law hφ hT hn hl hlr hr, histTube_law hg hT hn hl hlr hr, ← hmap,
    integral_map hS.aemeasurable hv.aestronglyMeasurable, ← integral_sub hi1 hi2, law_int hg,
    ← Real.norm_eq_abs]
  obtain ⟨i2, h2⟩ := len_loss hg hN hc hB X
  have i3 := loss_int hg hB X
  have hEm : MeasurableSet (ends l r s) := measurableSet_Icc.union measurableSet_Icc
  have i1 : Integrable ((ends l r s).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff hEm).mpr (integrableOn_const
      ((measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne))
  have h1 : (∫ x in (0:ℝ)..1, (ends l r s).indicator (1 : ℝ → ℝ) x) ≤ 4*s := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (setIntegral_le_integral i1 (ae_of_all _ fun x =>
      indicator_nonneg (fun _ _ => zero_le_one) x)).trans ?_
    rw [integral_indicator_one hEm]
    refine (measureReal_union_le _ _).trans ?_
    rw [Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]
    linarith
  have j1 := i1.intervalIntegrable (a := 0) (b := 1) |>.const_mul (1/a)
  have j2 := i2.const_mul (2*hi*s*T^2/a^2)
  have j3 := i3.const_mul (1/a)
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    (((j1.add j2).add j3).const_mul hi)).trans ?_
  · have h3 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [h3] with x hx1 hx
    have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hx.1.le, hx.2.lt_of_ne hx1⟩
    have k1 := point_shift (l := l) (r := r) hN hhi hs ha hT hn hB hx'
      (hSx x (Ico_subset_Icc_self hx')) (X' := X') (B' := B') (X := X) fun b hb hxb =>
        hgap b hb x hxb
    have k2 := hN.upper x (Ico_subset_Icc_self hx')
    have k3 := hg.nonneg x (Ico_subset_Icc_self hx')
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg k3, mul_comm]
    exact mul_le_mul k2 k1 (abs_nonneg _) (by linarith)
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (j1.add j2) j3,
      intervalIntegral.integral_add j1 j2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change hi*(_ + _ + 1/a*histLoss g X B) ≤ _
    have k0 : 0 ≤ histLoss g X B := histLoss_nonneg g X B
    have k1 : 2*hi*s*T^2/a^2*(∫ x in (0:ℝ)..1, len B x^2) ≤ 48*hi*s*Λ/(a^2*c^2) := by
      calc _ ≤ 2*hi*s*T^2/a^2*(24/c^2*histLoss g X B) := by gcongr
        _ = 48*hi*s*(T^2*histLoss g X B)/(a^2*c^2) := by field_simp; ring
        _ ≤ _ := by gcongr
    have k2 : 1/a*histLoss g X B ≤ Λ/(a*T^2) := by
      calc _ = T^2*histLoss g X B/(a*T^2) := by field_simp
        _ ≤ _ := by gcongr
    have k3 : 1/a*(∫ x in (0:ℝ)..1, (ends l r s).indicator (1 : ℝ → ℝ) x) ≤ 4*s/a := by
      calc _ ≤ 1/a*(4*s) := by gcongr
        _ = _ := by ring
    gcongr

end OracleCount.LineCount.Unif
