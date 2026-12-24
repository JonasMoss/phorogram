module

public import KernelCv.Pairs

/-! # Loss and score around the risk, over a σ-finite measure

`loss_eq` and `score_eq` hold for almost every sample. `loss_risk` is the risk formula.
`error_sq_le` bounds the second moments of both errors by a constant times the risk over n. -/

open MeasureTheory Set ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.KernelCv
open GeneralPilot

variable {α : Type*} [MeasurableSpace α] {n : ℕ}

namespace KerSetup
variable {μ P : Measure α} [SFinite μ] [IsProbabilityMeasure P] {φ u : α → ℝ}
  {F A D : ℝ} {K : α → α → ℝ}

theorem bias_memLp (h : KerSetup μ P φ F A D K) : MemLp (bias P φ K) 2 μ :=
  h.cen_memLp.sub h.dens_memLp

theorem bias_meas (h : KerSetup μ P φ F A D K) : Measurable (bias P φ K) :=
  h.cen_meas.sub h.dens_meas

/-- The loss is the risk plus centered terms. -/
theorem loss_eq (h : KerSetup μ P φ F A D K) (hn : 0 < n) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin n => P),
      genLoss μ φ K X = genRisk μ P φ K n + lossErr μ P φ K X := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  filter_upwards [KerData.sample_ae h.col_ae,
    KerData.sample_ae (h.cenK_inner h.bias_memLp)] with X h1 h2
  have hc (i : Fin n) : MemLp (fun x => cenK P K x (X i)) 2 μ := (h1 i).2.1
  have i1 : Integrable (fun x => bias P φ K x ^ 2) μ := h.bias_memLp.integrable_sq
  have i2 (i : Fin n) : Integrable (fun x => cenK P K x (X i) * bias P φ K x) μ :=
    (hc i).integrable_mul h.bias_memLp
  have i3 (i j : Fin n) : Integrable (fun x => cenK P K x (X i) * cenK P K x (X j)) μ :=
    (hc i).integrable_mul (hc j)
  have i2' := integrable_finsetSum Finset.univ fun i _ => i2 i
  have i3' (i : Fin n) := integrable_finsetSum Finset.univ fun j _ => i3 i j
  have i3'' := integrable_finsetSum Finset.univ fun i _ => i3' i
  have he (x : α) : ((∑ i, K x (X i)) / n - φ x) ^ 2 = bias P φ K x ^ 2 +
      2 / n * ∑ i, cenK P K x (X i) * bias P φ K x +
      1 / (n:ℝ) ^ 2 * ∑ i, ∑ j, cenK P K x (X i) * cenK P K x (X j) := by
    have hs : ∑ i, cenK P K x (X i) = ∑ i, K x (X i) - n * cen P K x := by
      simp [cenK, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Finset.sum_mul_sum, hs, bias]
    field_simp
    ring
  simp only [genLoss, he]
  rw [integral_add₃ i1 (i2'.const_mul _) (i3''.const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ => i2 i, integral_finsetSum _ fun i _ => i3' i]
  simp only [integral_finsetSum _ fun j _ => i3 _ j, h2]
  have hg (i j : Fin n) : ∫ x, cenK P K x (X i) * cenK P K x (X j) ∂μ =
      gram μ P K (X i) (X j) := rfl
  simp only [hg]
  rw [sum_pairs, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, genRisk,
    lossErr, devMean, pairMean, h.colVar_eq]
  have hb : ∫ x, bias P φ K x ^ 2 ∂μ = ∫ x, (cen P K x - φ x) ^ 2 ∂μ := rfl
  rw [hb]
  rcases Nat.lt_or_ge n 2 with h3 | h3
  · obtain rfl : n = 1 := by omega
    have : (Finset.univ : Finset (Fin 1)).offDiag = ∅ := by decide
    rw [this]; simp; ring
  · have : (2:ℝ) ≤ n := by exact_mod_cast h3
    have : (n:ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring

/-- The shifted score differs from the loss by centered terms only. The adjoint part of K
cancels against the inner product of the estimate with the density. -/
theorem score_eq (h : KerSetup μ P φ F A D K) (hn : 2 ≤ n) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin n => P),
      genScore μ P φ K X = genLoss μ φ K X -
        2 * devMean P (bias P φ K) X - 2 * pairMean (dblK P K) X := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hc : ∀ᵐ t ∂P, ∫ y, cenK P K y t ∂P = tr μ K φ t - ∫ y, cen P K y ∂P := by
    filter_upwards [h.col_ae] with t ht
    have e1 := (h.toP ht.1).integrable one_le_two
    have e2 := (h.toP h.cen_memLp).integrable one_le_two
    simp only [cenK]
    rw [integral_sub e1 e2, h.integral_law fun x => K x t, tr]
  filter_upwards [KerData.sample_ae h.col_ae, KerData.sample_ae hc] with X h1 h2
  have i0 (i : Fin n) : Integrable (fun x => K x (X i) * φ x) μ :=
    (h1 i).1.integrable_mul h.dens_memLp
  have i0' := integrable_finsetSum Finset.univ fun i _ => i0 i
  have hS : MemLp (fun x => (∑ i, K x (X i)) / n) 2 μ := by
    simp only [div_eq_mul_inv]
    exact (memLp_finsetSum Finset.univ fun i _ => (h1 i).1).mul_const _
  have hφ : Integrable (fun x => φ x ^ 2) μ := h.dens_memLp.integrable_sq
  have hl : genLoss μ φ K X = ∫ x, ((∑ i, K x (X i)) / n) ^ 2 ∂μ -
      2 / n * ∑ i, tr μ K φ (X i) + ∫ x, φ x ^ 2 ∂μ := by
    have he (x : α) : ((∑ i, K x (X i)) / n - φ x) ^ 2 = ((∑ i, K x (X i)) / n) ^ 2 +
        -(2 / n) * ∑ i, K x (X i) * φ x + φ x ^ 2 := by
      rw [← Finset.sum_mul]; ring
    simp only [genLoss, he]
    rw [integral_add₃ hS.integrable_sq (i0'.const_mul _) hφ, integral_const_mul,
      integral_finsetSum _ fun i _ => i0 i, neg_mul, ← sub_eq_add_neg]
    rfl
  have hd : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, dblK P K (X p.1) (X p.2) =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, K (X p.1) (X p.2) -
      ((n:ℝ) - 1) * ∑ i, cen P K (X i) - ((n:ℝ) - 1) * ∑ i, tr μ K φ (X i) +
      (n:ℝ) * (n - 1) * ∫ y, cen P K y ∂P := by
    have hcard := sum_pairs_fst fun _ : Fin n => ∫ y, cen P K y ∂P
    rw [Finset.sum_const (s := Finset.univ), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hcard
    rw [← sum_pairs_fst fun i => cen P K (X i), ← sum_pairs_snd fun i => tr μ K φ (X i),
      show (n:ℝ) * (n - 1) * ∫ y, cen P K y ∂P = (n - 1) * (n * ∫ y, cen P K y ∂P) by ring,
      ← hcard, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dblK, h2 p.2, cenK]; ring
  have hb : ∫ t, bias P φ K t ∂P = ∫ y, cen P K y ∂P - ∫ x, φ x ^ 2 ∂μ := by
    unfold bias
    rw [integral_sub ((h.toP h.cen_memLp).integrable one_le_two)
      ((h.toP h.dens_memLp).integrable one_le_two), h.integral_law φ]
    simp only [sq]
  have hf : ∫ x, φ x ∂P = ∫ x, φ x ^ 2 ∂μ := by
    rw [h.integral_law φ]; simp only [sq]
  have hs : ∑ i, bias P φ K (X i) = ∑ i, cen P K (X i) - ∑ i, φ (X i) := by
    simp only [bias, Finset.sum_sub_distrib]
  rw [hl, genScore, pairMean, pairMean, devMean, devMean, hd, hb, hf, hs]
  have : (n:ℝ) - 1 ≠ 0 := by linarith
  have : (n:ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-! ### Moments -/

theorem tr_bias_memLp (h : KerSetup μ P φ F A D K) : MemLp (tr μ K (bias P φ K)) 2 P :=
  h.toP (h.tr_memLp h.bias_meas h.bias_memLp)

theorem lossErr_memLp (h : KerSetup μ P φ F A D K) :
    MemLp (lossErr (n := n) μ P φ K) 2 (Measure.pi fun _ => P) := by
  have h1 := (KerData.devMean_memLp (n := n) h.tr_bias_memLp).const_mul 2
  have h2 := (KerData.devMean_memLp (n := n) h.gram_diag_memLp).mul_const (n:ℝ)⁻¹
  have h3 := (KerData.pairMean_memLp (n := n) h.gram_memLp).const_mul (((n:ℝ) - 1) / n)
  exact (h1.add h2).add h3

theorem lossErr_integral (h : KerSetup μ P φ F A D K) (hn : 0 < n) :
    ∫ X : Fin n → α, lossErr μ P φ K X ∂(Measure.pi fun _ => P) = 0 := by
  obtain ⟨h1, e1⟩ := devMean_integral hn (h.tr_bias_memLp.integrable one_le_two)
  obtain ⟨h2, e2⟩ := devMean_integral hn (h.gram_diag_memLp.integrable one_le_two)
  obtain ⟨h3, e3⟩ := pairMean_integral (n := n) (h.gram_memLp.integrable one_le_two) h.gram_zero
  unfold lossErr
  rw [integral_add₃ (h1.const_mul 2) (h2.div_const _) (h3.const_mul _), integral_const_mul,
    integral_div, integral_const_mul, e1, e2, e3]
  simp

/-- **The risk formula.** -/
theorem loss_risk (h : KerSetup μ P φ F A D K) (hn : 0 < n) :
    Integrable (genLoss (n := n) μ φ K) (Measure.pi fun _ => P) ∧
      ∫ X : Fin n → α, genLoss μ φ K X ∂(Measure.pi fun _ => P) = genRisk μ P φ K n := by
  have h1 := (h.lossErr_memLp (n := n)).integrable one_le_two
  refine ⟨((integrable_const _).add h1).congr ((h.loss_eq hn).mono fun X hX => hX.symm), ?_⟩
  rw [integral_congr_ae (h.loss_eq hn), integral_add (integrable_const _) h1,
    h.lossErr_integral hn]
  simp

theorem genRisk_nonneg (n : ℕ) : 0 ≤ genRisk μ P φ K n :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (div_nonneg colVar_nonneg n.cast_nonneg)

/-- **Second moments of the errors of score and loss.** -/
theorem error_sq_le (h : KerSetup μ P φ F A D K) (hn : 2 ≤ n) {D₀ : ℝ} (hD : D ≤ D₀ * n) :
    Integrable (fun X : Fin n → α => (genScore μ P φ K X - genRisk μ P φ K n) ^ 2 +
      (genLoss μ φ K X - genRisk μ P φ K n) ^ 2) (Measure.pi fun _ => P) ∧
    ∫ X : Fin n → α, ((genScore μ P φ K X - genRisk μ P φ K n) ^ 2 +
      (genLoss μ φ K X - genRisk μ P φ K n) ^ 2) ∂(Measure.pi fun _ => P) ≤
      KerData.errConst F A D₀ (∫ x, φ x ^ 2 ∂μ) * genRisk μ P φ K n / n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hnp : 0 < n := by omega
  set G := ∫ x, φ x ^ 2 ∂μ
  set v := colVar μ P K
  set B := ∫ x, bias P φ K x ^ 2 ∂μ
  have hF := h.F_nonneg
  have hA := h.A_nonneg
  have hv : 0 ≤ v := colVar_nonneg
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hG : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hD0 : 0 ≤ D₀ := by
    have : 0 ≤ D₀ * n := hv.trans (h.colVar_le.trans hD)
    exact nonneg_of_mul_nonneg_left this hn0
  let x (X : Fin n → α) := devMean P (tr μ K (bias P φ K)) X
  let y (X : Fin n → α) := devMean P (fun t => gram μ P K t t) X
  let z (X : Fin n → α) := pairMean (gram μ P K) X
  let p (X : Fin n → α) := devMean P (bias P φ K) X
  let q (X : Fin n → α) := pairMean (dblK P K) X
  have mp : MemLp p 2 (Measure.pi fun _ => P) := KerData.devMean_memLp (h.toP h.bias_memLp)
  have mq : MemLp q 2 (Measure.pi fun _ => P) := KerData.pairMean_memLp h.dblK_memLp
  have hx := devMean_sq_le hnp h.tr_bias_memLp
  have hy := devMean_sq_le hnp h.gram_diag_memLp
  have hz := pairMean_sq_le' hn h.gram_memLp h.gram_zero
    (by simpa only [gram_comm] using h.gram_zero)
  have hz' := (KerData.pairMean_memLp (n := n) h.gram_memLp).integrable_sq
  have hp := devMean_sq_le hnp (h.toP h.bias_memLp)
  have hq := pairMean_sq_le' hn h.dblK_memLp h.dblK_zero h.dblK_zero'
  have ex : ∫ X, x X ^ 2 ∂(Measure.pi fun _ => P) ≤ F * A * B / n :=
    hx.2.trans (div_le_div_of_nonneg_right (h.tr_sq h.bias_meas h.bias_memLp) hn0.le)
  have ey : ∫ X, y X ^ 2 ∂(Measure.pi fun _ => P) ≤ (2 * D₀ + 2 * (A * G)) * v := by
    refine hy.2.trans ((div_le_iff₀ hn0).mpr (h.gram_diag_sq.trans ?_))
    have : 2 * D + 2 * (A * G) ≤ (2 * D₀ + 2 * (A * G)) * n := by
      nlinarith [mul_nonneg (mul_nonneg hA hG) (by linarith : (0:ℝ) ≤ n - 1)]
    calc _ ≤ (2 * D₀ + 2 * (A * G)) * n * v := mul_le_mul_of_nonneg_right this hv
      _ = _ := by ring
  have ez : ∫ X, z X ^ 2 ∂(Measure.pi fun _ => P) ≤ 4 * (F * A * v) / (n:ℝ) ^ 2 :=
    hz.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.gram_sq (by norm_num)) (by positivity))
  have ep : ∫ X, p X ^ 2 ∂(Measure.pi fun _ => P) ≤ F * B / n :=
    hp.2.trans (div_le_div_of_nonneg_right
      (h.integral_le h.bias_memLp.integrable_sq fun _ => sq_nonneg _) hn0.le)
  have eq : ∫ X, q X ^ 2 ∂(Measure.pi fun _ => P) ≤ 4 * (F * v) / (n:ℝ) ^ 2 :=
    hq.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.dblK_sq (by norm_num)) (by positivity))
  have hmL := h.lossErr_memLp (n := n)
  have hcongr : (fun X : Fin n → α => (genScore μ P φ K X - genRisk μ P φ K n) ^ 2 +
      (genLoss μ φ K X - genRisk μ P φ K n) ^ 2) =ᵐ[Measure.pi fun _ => P] fun X =>
      (lossErr μ P φ K X - 2 * p X - 2 * q X) ^ 2 + lossErr μ P φ K X ^ 2 := by
    filter_upwards [h.loss_eq hnp, h.score_eq hn] with X h1 h2
    rw [h2, h1]
    congr 1 <;> ring
  have hint : Integrable (fun X => (lossErr μ P φ K X - 2 * p X - 2 * q X) ^ 2 +
      lossErr μ P φ K X ^ 2) (Measure.pi fun _ : Fin n => P) :=
    ((hmL.sub (mp.const_mul 2)).sub (mq.const_mul 2)).integrable_sq.add hmL.integrable_sq
  refine ⟨hint.congr hcongr.symm, ?_⟩
  rw [integral_congr_ae hcongr]
  have hr0 : 0 ≤ ((n:ℝ) - 1) / n := div_nonneg (by linarith) hn0.le
  have hr1 : ((n:ℝ) - 1) / n ≤ 1 := (div_le_one hn0).mpr (by linarith)
  have hpt (X : Fin n → α) : (lossErr μ P φ K X - 2 * p X - 2 * q X) ^ 2 +
      lossErr μ P φ K X ^ 2 ≤ 48 * x X ^ 2 + 12 / (n:ℝ) ^ 2 * y X ^ 2 + 12 * z X ^ 2 +
        12 * p X ^ 2 + 12 * q X ^ 2 := by
    have e : lossErr μ P φ K X = 2 * x X + y X / n + ((n:ℝ) - 1) / n * z X := rfl
    set r := ((n:ℝ) - 1) / n
    have h1 : lossErr μ P φ K X ^ 2 ≤ 12 * x X ^ 2 + 3 * (y X / n) ^ 2 + 3 * z X ^ 2 := by
      have h2 : (r * z X) ^ 2 ≤ z X ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr0 hr1)
      rw [e]
      nlinarith [sq_nonneg (2 * x X - y X / n), sq_nonneg (2 * x X - r * z X),
        sq_nonneg (y X / n - r * z X)]
    have h3 : 12 / (n:ℝ) ^ 2 * y X ^ 2 = 12 * (y X / n) ^ 2 := by ring
    rw [h3]
    nlinarith [sq_nonneg (lossErr μ P φ K X + 2 * p X), sq_nonneg (lossErr μ P φ K X + 2 * q X),
      sq_nonneg (p X - q X)]
  have i1 := hx.1.const_mul 48
  have i2 := hy.1.const_mul (12 / (n:ℝ) ^ 2)
  have i3 := hz'.const_mul 12
  have i4 := hp.1.const_mul 12
  have i5 := mq.integrable_sq.const_mul 12
  have i6 : Integrable (fun X => 48 * x X ^ 2 + 12 / (n:ℝ) ^ 2 * y X ^ 2 + 12 * z X ^ 2)
      (Measure.pi fun _ => P) := (i1.add i2).add i3
  refine (integral_mono hint ((i6.add i4).add i5) hpt).trans ?_
  refine (integral_add₃ i6 i4 i5).trans_le ?_
  rw [integral_add₃ i1 i2 i3]
  simp only [integral_const_mul]
  have ey' := mul_le_mul_of_nonneg_left ey (by positivity : 0 ≤ 12 / (n:ℝ) ^ 2)
  have hR : genRisk μ P φ K n = B + v / n := rfl
  calc _ ≤ 48 * (F * A * B / n) + 12 / (n:ℝ) ^ 2 * ((2 * D₀ + 2 * (A * G)) * v) +
        12 * (4 * (F * A * v) / (n:ℝ) ^ 2) + 12 * (F * B / n) +
        12 * (4 * (F * v) / (n:ℝ) ^ 2) := by linarith
    _ = (48 * (F * A) + 12 * F) * (B / n) + (24 * D₀ + 24 * (A * G) + 48 * (F * A) + 48 * F) *
        (v / (n:ℝ) ^ 2) := by ring
    _ ≤ KerData.errConst F A D₀ G * (B / n) + KerData.errConst F A D₀ G * (v / (n:ℝ) ^ 2) := by
      have := mul_nonneg hF hA
      have := mul_nonneg hA hG
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (mul_le_mul_of_nonneg_right ?_ (by positivity)) <;> unfold KerData.errConst <;> linarith
    _ = _ := by rw [hR]; field_simp

end KerSetup
end OracleCount.KernelCv
