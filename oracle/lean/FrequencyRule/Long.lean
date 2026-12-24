module

public import FrequencyRule.ScoreFree
public import FrequencyRule.Round

/-! # Long bins do no harm

A partition B without a bound on its bins is compared with the partition C in which its long bins
are cut. If B is a fit, then both histograms are close, and C is a fit too (`long_fit`). The proof
uses only the comparison of B with C, the slope on the long bins and count errors on short bins. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {e : ℝ × ℝ} {D : ℝ → ℝ}
  {w v Λ τ κ V : ℝ}

/-- The energy above m drops at most by twice an inner product. -/
theorem energy_drop {u z : ℝ → ℝ} (hu : MemLp u 2 unitVol) (hz : MemLp z 2 unitVol) (m : ℕ) :
    highEnergy m u ≤ highEnergy m (fun x => u x - z x) +
      2 * ∫ x in (0:ℝ)..1, (u x - lowPart m u x) * z x := by
  have huz : MemLp (fun x => u x - z x) 2 unitVol := hu.sub hz
  have i1 := memLp_sq_int hu
  have i2 := mul_int hu hz
  have i3 := memLp_sq_int hz
  have hc (k : ℕ) : coef (fun x => u x - z x) k = coef u k - coef z k := by
    simp only [coef, sub_mul]
    exact intervalIntegral.integral_sub (mul_int hu (cont_memLp (cosB_cont k)))
      (mul_int hz (cont_memLp (cosB_cont k)))
  have h1 : ∫ x in (0:ℝ)..1, (u x - z x) ^ 2 = (∫ x in (0:ℝ)..1, u x ^ 2) -
      2 * (∫ x in (0:ℝ)..1, u x * z x) + ∫ x in (0:ℝ)..1, z x ^ 2 := by
    have e (x : ℝ) : (u x - z x) ^ 2 = u x ^ 2 - 2 * (u x * z x) + z x ^ 2 := by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (i1.sub (i2.const_mul 2)) i3,
      intervalIntegral.integral_sub i1 (i2.const_mul 2), intervalIntegral.integral_const_mul]
  have h2 : ∫ x in (0:ℝ)..1, (u x - lowPart m u x) * z x = (∫ x in (0:ℝ)..1, u x * z x) -
      ∑ k ∈ Finset.range (m+1), coef u k * coef z k := by
    have hi (k : ℕ) : IntervalIntegrable (fun x => coef u k * (z x * cosB k x)) volume 0 1 :=
      (mul_int hz (cont_memLp (cosB_cont k))).const_mul _
    have e (x : ℝ) : (u x - lowPart m u x) * z x = u x * z x -
        ∑ k ∈ Finset.range (m+1), coef u k * (z x * cosB k x) := by
      rw [lowPart_eq hu, sub_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub i2, intervalIntegral.integral_finsetSum fun k _ => hi k]
    · simp only [intervalIntegral.integral_const_mul, coef]
    · have h0 := IntervalIntegrable.sum (Finset.range (m+1)) fun k _ => hi k
      have e0 : (∑ k ∈ Finset.range (m+1), fun x => coef u k * (z x * cosB k x)) =
          fun x => ∑ k ∈ Finset.range (m+1), coef u k * (z x * cosB k x) := by
        funext x; simp only [Finset.sum_apply]
      rwa [e0] at h0
  have h3 := cos_bessel hz (m+1)
  have h4 : ∑ k ∈ Finset.range (m+1), (coef u k - coef z k) ^ 2 =
      ∑ k ∈ Finset.range (m+1), coef u k ^ 2 - 2 * ∑ k ∈ Finset.range (m+1), coef u k * coef z k +
        ∑ k ∈ Finset.range (m+1), coef z k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [highEnergy, highEnergy, sqDist_lowPart hu, sqDist_lowPart huz, h1, h2]
  simp_rw [hc]
  rw [h4]
  linarith

theorem penCrit_score (X : Fin n → ℝ) (m : ℕ) (Λ : ℝ) (B : Bins) :
    penCrit X m Λ B = score X B + Λ * highEnergy m (histogram X B) := rfl

/-- The square distance of the histogram and the one with cut bins. -/
def cutDist (X : Fin n → ℝ) (w v : ℝ) (B : Bins) : ℝ :=
  ∫ x in (0:ℝ)..1, (histogram X (cutLong w v B) x - histogram X B x) ^ 2

/-- The loss of the pieces. -/
def cutLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (w v : ℝ) (B : Bins) : ℝ :=
  ∑ e ∈ B.filter (fun e => w < e.2 - e.1), ∑ p ∈ pieces v e, binLossOf (ext f) X p.1 p.2

theorem cut_mem (he : e ∈ B) (hl : w < e.2 - e.1) {p : ℝ × ℝ} (hp : p ∈ pieces v e) :
    p ∈ cutLong w v B :=
  Finset.mem_biUnion.mpr ⟨e, he, by rwa [cutBin, ite_eq_left hl]⟩

/-- The loss of the cut histogram on a long bin. -/
theorem cut_loss_bin (h : H1Density f) (hv : 0 < v) (hvw : v ≤ w) (hB : FreePartition B)
    (he : e ∈ B) (hl : w < e.2 - e.1) :
    ∑ p ∈ pieces v e, binLossOf (ext f) X p.1 p.2 =
      ∫ x in e.1..e.2, (histogram X (cutLong w v B) x - ext f x) ^ 2 := by
  have hC := (cutLong_short hv hvw hB).1
  have h1 := (hB.proper e he).2.1
  rw [← (pieces_splits hv h1).sum_int h1 (bin_int hB he (memLp_sq_int
    (u := fun x => histogram X (cutLong w v B) x - ext f x)
      ((histogram_memLp X _).sub (cont_memLp h.dens.cont))))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := cut_mem he hl hp
  rw [binLossOf, bin_congr (hC.proper p hp').2.1 fun x hx => ?_]
  rw [hC.histogram_eq X hp' hx]; ring

/-- **The gain by cutting the long bins.** -/
theorem cut_gain (h : H1Density f) (hv : 0 < v) (hvw : v ≤ w) (hB : FreePartition B)
    (hΛ : 0 ≤ Λ) (m : ℕ) :
    penCrit X m Λ (cutLong w v B) + 1/2 * cutDist X w v B ≤ penCrit X m Λ B + 4 * Λ ^ 2 *
      (cutLoss f X w v B + sqDist (lowPart m (histogram X (cutLong w v B))) f) := by
  have hR : ∀ e ∈ B, Splits e (cutBin w v e) := fun e he => cutBin_splits hv (hB.proper e he).2.1
  have hm1 := histogram_memLp X B
  have hm2 := histogram_memLp X (cutLong w v B)
  have hd : MemLp (fun x => histogram X (cutLong w v B) x - histogram X B x) 2 unitVol := hm2.sub hm1
  have hF : MemLp (ext f) 2 unitVol := cont_memLp h.dens.cont
  have hP : MemLp (lowPart m (histogram X (cutLong w v B))) 2 unitVol :=
    cont_memLp (lowPart_cont hm2 m)
  have hen := refine_energy hB hR X
  have hdrop := energy_drop hm2 hd m
  simp only [sub_sub_cancel] at hdrop
  have hsc (A : Bins) (hA : FreePartition A) :
      score X A = -∫ x in (0:ℝ)..1, histogram X A x ^ 2 := by
    rw [score, histogram_mean hA]; ring
  have hC := (cutLong_short hv hvw hB).1
  rw [penCrit_score, penCrit_score, hsc _ hC, hsc _ hB]
  change ∫ x in (0:ℝ)..1, histogram X (cutLong w v B) x ^ 2 = _ + cutDist X w v B at hen
  rw [hen]
  set H := histogram X (cutLong w v B)
  set K := histogram X B
  have i1 := mul_int (u := fun x => H x - ext f x) (hm2.sub hF) hd
  have i2 := mul_int (u := fun x => ext f x - lowPart m H x) (hF.sub hP) hd
  have i3 := memLp_sq_int hd
  have i4 := memLp_sq_int (u := fun x => H x - ext f x) (hm2.sub hF)
  have i5 := memLp_sq_int (u := fun x => ext f x - lowPart m H x) (hF.sub hP)
  have e1 : ∫ x in (0:ℝ)..1, (H x - lowPart m H x) * (H x - K x) =
      (∫ x in (0:ℝ)..1, (H x - ext f x) * (H x - K x)) +
        ∫ x in (0:ℝ)..1, (ext f x - lowPart m H x) * (H x - K x) := by
    rw [← intervalIntegral.integral_add i1 i2]
    exact intervalIntegral.integral_congr fun x _ => by ring
  -- The cut histogram against f, on the long bins only.
  have s1 : 2 * Λ * ∫ x in (0:ℝ)..1, (H x - ext f x) * (H x - K x) ≤
      4 * Λ ^ 2 * cutLoss f X w v B + 1/4 * cutDist X w v B := by
    rw [cutDist, cutLoss, ← bins_sum hB i1, ← bins_sum hB i3, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hl := (hB.proper e he).2.1
    split_ifs with hlong
    · rw [cut_loss_bin h hv hvw hB he hlong, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((bin_int hB he i4).const_mul _)
          ((bin_int hB he i3).const_mul _)]
      refine intervalIntegral.integral_mono_on hl.le ((bin_int hB he i1).const_mul _)
        (((bin_int hB he i4).const_mul _).add ((bin_int hB he i3).const_mul _)) fun x _ => ?_
      nlinarith [sq_nonneg (2 * Λ * (H x - ext f x) - 1/2 * (H x - K x))]
    · have hec : e ∈ cutLong w v B := Finset.mem_biUnion.mpr
        ⟨e, he, by rw [cutBin, ite_eq_right hlong]; exact Finset.mem_singleton_self e⟩
      have hz : ∫ x in e.1..e.2, (H x - ext f x) * (H x - K x) = 0 := by
        rw [bin_congr (z := fun _ => 0) hl fun x hx => ?_, intervalIntegral.integral_zero]
        rw [show H x = _ from hC.histogram_eq X hec hx, show K x = _ from hB.histogram_eq X he hx,
          sub_self, mul_zero]
      rw [hz, mul_zero, zero_add]
      exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hl.le fun _ _ => sq_nonneg _)
  -- The low frequencies.
  have s2 : 2 * Λ * ∫ x in (0:ℝ)..1, (ext f x - lowPart m H x) * (H x - K x) ≤
      4 * Λ ^ 2 * sqDist (lowPart m H) f + 1/4 * cutDist X w v B := by
    have e2 : sqDist (lowPart m H) f = ∫ x in (0:ℝ)..1, (ext f x - lowPart m H x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      simp only [ext_eq hx]; ring
    rw [e2, cutDist, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i5.const_mul _) (i3.const_mul _)]
    refine intervalIntegral.integral_mono_on zero_le_one (i2.const_mul _)
      ((i5.const_mul _).add (i3.const_mul _)) fun x _ => ?_
    nlinarith [sq_nonneg (2 * Λ * (ext f x - lowPart m H x) - 1/2 * (H x - K x))]
  rw [e1] at hdrop
  have := mul_le_mul_of_nonneg_left hdrop hΛ
  linarith

/-- The slope on the long bins is small when the loss there is small. -/
theorem long_slope (h : H1Density f) (hv : 0 < v) (hvw : v ≤ w) (hB : FreePartition B) {a : ℝ → ℝ}
    (hκ : ∑ p ∈ cutLong w w B, ∫ x in p.1..p.2, (slopeF f x - a p.1) ^ 2 ≤ κ) :
    w ^ 2 * ∑ e ∈ B.filter (fun e => w < e.2 - e.1), ∫ x in e.1..e.2, slopeF f x ^ 2 ≤
      384 * cutLoss f X w v B + 384 * cutDist X w v B + 200 * w ^ 2 * κ := by
  have hw : 0 < w := hv.trans_le hvw
  have hgd := slopeF_dens h
  have hR : ∀ e ∈ B, Splits e (cutBin w w e) := fun e he => cutBin_splits hw (hB.proper e he).2.1
  have hm1 := histogram_memLp X B
  have hm2 := histogram_memLp X (cutLong w v B)
  have hF : MemLp (ext f) 2 unitVol := cont_memLp h.dens.cont
  have i3 := memLp_sq_int (u := fun x => histogram X (cutLong w v B) x - histogram X B x)
    (hm2.sub hm1)
  have i4 := memLp_sq_int (u := fun x => histogram X (cutLong w v B) x - ext f x) (hm2.sub hF)
  let W (e : ℝ × ℝ) : ℝ := ∑ p ∈ cutBin w w e, ∫ x in p.1..p.2, (slopeF f x - a p.1) ^ 2
  have hW (e : ℝ × ℝ) (he : e ∈ B) : 0 ≤ W e := Finset.sum_nonneg fun p hp =>
    intervalIntegral.integral_nonneg ((hR e he).proper p hp).2.1.le fun _ _ => sq_nonneg _
  have hWκ : ∑ e ∈ B.filter (fun e => w < e.2 - e.1), W e ≤ κ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun e he _ => hW e he).trans ?_
    rwa [cutLong, refine_sum hB hR] at hκ
  let P (e : ℝ × ℝ) : ℝ := ∫ x in e.1..e.2, (histogram X (cutLong w v B) x - histogram X B x) ^ 2
  have hP : ∑ e ∈ B.filter (fun e => w < e.2 - e.1), P e ≤ cutDist X w v B := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e he _ =>
      intervalIntegral.integral_nonneg (hB.proper e he).2.1.le fun _ _ => sq_nonneg _).trans ?_
    exact (bins_sum hB i3).le
  have key (e : ℝ × ℝ) (he : e ∈ B.filter (fun e => w < e.2 - e.1)) :
      w ^ 2 * ∫ x in e.1..e.2, slopeF f x ^ 2 ≤
        384 * (∑ p ∈ pieces v e, binLossOf (ext f) X p.1 p.2) + 384 * P e + 200 * w ^ 2 * W e := by
    obtain ⟨heB, hlong⟩ := Finset.mem_filter.mp he
    have hl := (hB.proper e heB).2.1
    have hS := pieces_splits hw hl
    have hc2 : IntervalIntegrable (fun x => (ext f x - sampleHeight X e.1 e.2) ^ 2) volume
        e.1 e.2 := ((h.dens.cont.sub continuous_const).pow 2).intervalIntegrable _ _
    have b1 : ∫ x in e.1..e.2, (ext f x - sampleHeight X e.1 e.2) ^ 2 ≤
        2 * (∑ p ∈ pieces v e, binLossOf (ext f) X p.1 p.2) + 2 * P e := by
      rw [cut_loss_bin h hv hvw hB heB hlong, bin_congr
        (u := fun x => (ext f x - sampleHeight X e.1 e.2) ^ 2)
        (z := fun x => (histogram X B x - ext f x) ^ 2) hl fun x hx => by
          rw [hB.histogram_eq X heB hx]; ring]
      simp only [P]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((bin_int hB heB i4).const_mul _)
          ((bin_int hB heB i3).const_mul _)]
      refine intervalIntegral.integral_mono_on hl.le
        (bin_int hB heB (memLp_sq_int (u := fun x => histogram X B x - ext f x) (hm1.sub hF)))
        (((bin_int hB heB i4).const_mul _).add ((bin_int hB heB i3).const_mul _)) fun x _ => ?_
      nlinarith [sq_nonneg ((histogram X (cutLong w v B) x - ext f x) +
        (histogram X (cutLong w v B) x - histogram X B x))]
    have b2 : w ^ 2 * ∫ x in e.1..e.2, slopeF f x ^ 2 ≤
        192 * (∫ x in e.1..e.2, (ext f x - sampleHeight X e.1 e.2) ^ 2) + 200 * w ^ 2 * W e := by
      have hWe : W e = ∑ p ∈ pieces w e, ∫ x in p.1..p.2, (slopeF f x - a p.1) ^ 2 := by
        simp only [W, cutBin, ite_eq_left hlong]
      rw [hWe, ← hS.sum_int hl (hgd.sq _ _), ← hS.sum_int hl hc2, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp1 := (hS.proper p hp).2.1
      obtain ⟨l1, l2⟩ := pieces_length hw hlong.le hp
      have k := slope_le_loss hgd hp1 (a p.1) (sampleHeight X e.1 e.2)
      have hG : 0 ≤ ∫ x in p.1..p.2, slopeF f x ^ 2 :=
        intervalIntegral.integral_nonneg hp1.le fun _ _ => sq_nonneg _
      have hY : 0 ≤ ∫ x in p.1..p.2, (slopeF f x - a p.1) ^ 2 :=
        intervalIntegral.integral_nonneg hp1.le fun _ _ => sq_nonneg _
      have k1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) l1 2) hG
      have k2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) l2 2) hY
      linarith
    linarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, cutLoss]
  have := mul_le_mul_of_nonneg_left hWκ (by positivity : 0 ≤ 200 * w ^ 2)
  linarith

/-- The loss of the pieces, from the slope and the count errors. -/
theorem cut_loss_le (h : H1Density f) (hv : 0 < v) (hvw : v ≤ w) (hB : FreePartition B)
    (hD : ErrBound f X v D) (hD2 : MemLp D 2 unitVol) (hV : ∫ x in (0:ℝ)..1, D x ^ 2 ≤ V) :
    cutLoss f X w v B ≤ v ^ 2 * (∑ e ∈ B.filter (fun e => w < e.2 - e.1),
      ∫ x in e.1..e.2, slopeF f x ^ 2) + 4 / v ^ 2 * V := by
  have hgd := slopeF_dens h
  have key (e : ℝ × ℝ) (he : e ∈ B.filter (fun e => w < e.2 - e.1)) :
      ∑ p ∈ pieces v e, binLossOf (ext f) X p.1 p.2 ≤
        v ^ 2 * (∫ x in e.1..e.2, slopeF f x ^ 2) + 4 / v ^ 2 * ∫ x in e.1..e.2, D x ^ 2 := by
    obtain ⟨heB, hlong⟩ := Finset.mem_filter.mp he
    obtain ⟨h0, hl, h1⟩ := hB.proper e heB
    have hS := pieces_splits hv hl
    rw [← hS.sum_int hl (hgd.sq _ _), ← hS.sum_int hl (bin_int hB heB (memLp_sq_int hD2)),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨p0, p1, p2⟩ := hS.proper p hp
    obtain ⟨l1, l2⟩ := pieces_length hv (hvw.trans hlong.le) hp
    exact piece_loss hD hD2 (h0.trans p0) p1 (p2.trans h1) l1 l2 hv hgd
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e he _ =>
    intervalIntegral.integral_nonneg (hB.proper e he).2.1.le fun _ _ => sq_nonneg _).trans ?_
  exact (bins_sum hB (memLp_sq_int hD2)).le.trans hV

/-- **Long bins do no harm.** Let the criterion of B be at most that of the partition C with the
long bins cut, up to τ. Then the histograms of B and C are close, and the criterion of C is at most
that of B plus a small error. Here E bounds the error at the low frequencies of C. -/
theorem long_fit (h : H1Density f) (hv : 0 < v) (hΛ : 1 ≤ Λ) (hvw : 7000 * Λ ^ 2 * v ^ 2 ≤ w ^ 2)
    (hw : 0 < w) (hB : FreePartition B) (hD : ErrBound f X v D) (hD2 : MemLp D 2 unitVol)
    (hV : ∫ x in (0:ℝ)..1, D x ^ 2 ≤ V) {a : ℝ → ℝ}
    (hκ : ∑ p ∈ cutLong w w B, ∫ x in p.1..p.2, (slopeF f x - a p.1) ^ 2 ≤ κ) {m : ℕ} {E : ℝ}
    (hE : sqDist (lowPart m (histogram X (cutLong w v B))) f ≤ E) (hτ : 0 ≤ τ)
    (hfit : penCrit X m Λ B ≤ penCrit X m Λ (cutLong w v B) + τ) :
    cutDist X w v B ≤ 2 * τ + 8 * Λ ^ 2 * (2 * E + 2 * τ + 8 / v ^ 2 * V + 400 * v ^ 2 * κ) ∧
      penCrit X m Λ (cutLong w v B) ≤ penCrit X m Λ B +
        4 * Λ ^ 2 * (2 * E + 2 * τ + 8 / v ^ 2 * V + 400 * v ^ 2 * κ) := by
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have hvw' : v ≤ w := by
    refine le_of_sq_le_sq ?_ hw.le
    nlinarith [sq_nonneg v]
  have g1 := cut_gain (X := X) h hv hvw' hB (by linarith : 0 ≤ Λ) m
  have g2 := long_slope (X := X) h hv hvw' hB hκ
  have g3 := cut_loss_le (X := X) h hv hvw' hB hD hD2 hV
  have hd : 0 ≤ cutDist X w v B :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  set I := ∑ e ∈ B.filter (fun e => w < e.2 - e.1), ∫ x in e.1..e.2, slopeF f x ^ 2
  have hI : 0 ≤ I := Finset.sum_nonneg fun e he => intervalIntegral.integral_nonneg
    (hB.proper e (Finset.mem_filter.mp he).1).2.1.le fun _ _ => sq_nonneg _
  have hE0 : 0 ≤ E := (sqDist_nonneg _ _).trans hE
  set A := cutLoss f X w v B
  set d := cutDist X w v B
  set N := 4 / v ^ 2 * V
  have hN : 0 ≤ N := mul_nonneg (by positivity)
    ((intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _).trans hV)
  have hN2 : 8 / v ^ 2 * V = 2 * N := by simp only [N]; ring
  have hκ0 : 0 ≤ κ := le_trans (Finset.sum_nonneg fun p hp => intervalIntegral.integral_nonneg
    ((cutLong_short hw le_rfl hB).1.proper p hp).2.1.le fun _ _ => sq_nonneg _) hκ
  rw [hN2]
  have g4 := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 4 * Λ ^ 2)
  have d1 : d ≤ 2 * τ + 8 * Λ ^ 2 * (A + E) := by linarith
  -- The slope on the long bins is absorbed.
  have s1 : w ^ 2 * I ≤ 3456 * Λ ^ 2 * A + 3072 * Λ ^ 2 * E + 768 * τ + 200 * w ^ 2 * κ := by
    have : 384 * A ≤ 384 * Λ ^ 2 * A := by
      have : 0 ≤ A := Finset.sum_nonneg fun e he => Finset.sum_nonneg fun p hp =>
        intervalIntegral.integral_nonneg
          ((pieces_splits hv (hB.proper e (Finset.mem_filter.mp he).1).2.1).proper p hp).2.1.le
          fun _ _ => sq_nonneg _
      nlinarith
    linarith
  have s2 : v ^ 2 * I ≤ N + E + τ + 400 * v ^ 2 * κ := by
    have k1 := mul_le_mul_of_nonneg_left g3 (by positivity : 0 ≤ 3456 * Λ ^ 2)
    have k2 := mul_le_mul_of_nonneg_right hvw hI
    have p1 : 0 ≤ Λ ^ 2 * (v ^ 2 * I) := by positivity
    have k3 : w ^ 2 * I ≤ 7000 * Λ ^ 2 * (N + E + τ) + 400 * w ^ 2 * κ := by
      have p2 : 0 ≤ Λ ^ 2 * N := by positivity
      have p3 : 0 ≤ Λ ^ 2 * E := by positivity
      have p4 : τ ≤ Λ ^ 2 * τ := le_mul_of_one_le_left hτ hΛ2
      linarith
    have hw2 : 0 < w ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hw2
    have k4 := mul_le_mul_of_nonneg_left k3 (sq_nonneg v)
    have k5 := mul_le_mul_of_nonneg_right hvw (by positivity : 0 ≤ N + E + τ)
    linarith
  have s3 : A + E ≤ 2 * E + 2 * τ + 2 * N + 400 * v ^ 2 * κ := by linarith
  have s4 := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ 4 * Λ ^ 2)
  exact ⟨by linarith, by linarith⟩

end OracleCount.FrequencyRule
