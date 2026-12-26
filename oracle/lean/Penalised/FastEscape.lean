module
public import Penalised.FastGain
import Mathlib.Tactic

/-! Divergence of the scaled loss at and below half price. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {α γ M : ℝ} {w p : ℕ → ℝ} {E : Fit}
  {l : Filter (Σ n : ℕ, Fin n → ℝ)}
local notation "Λ" => Fast.gap w
local notation "d" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

theorem Model.noise_ratio (h : Model f g α M) (γ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (X : Fin n → ℝ) {D : Bins} {u L : ℝ},
      FreePartition D → 0 < u → 0 < L →
      fluctuation α f X u L D ≤ K*fluctuation γ f X u L D := by
  have hc (a : ℝ) := h.dens.cont.continuousOn.rpow_const
    (s := Icc (0:ℝ) 1) (p := a) (fun x hx => Or.inl (h.regular.pos x hx).ne')
  have hcont := (hc α).div (hc γ) fun x hx => (rpow_pos_of_pos (h.regular.pos x hx) _).ne'
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont
  have hf := h.regular.pos z hz
  refine ⟨f z ^ α / f z ^ γ,by positivity,?_⟩
  intro n X D u L hv hu hl
  unfold fluctuation noise
  rw [← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (mul_pos hu hl).le
  apply Finset.sum_le_sum
  intro e he
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have ho := hv.proper e he
  obtain ⟨x,hx,hx'⟩ := Bias.avg_attained h.dens.cont ho
  have hi := Icc_subset_Icc ho.1 ho.2.2 (Ioo_subset_Icc_self hx)
  change Bias.avg f e ^ α ≤ _ * Bias.avg f e ^ γ
  rw [← hx']
  exact (div_le_iff₀ (rpow_pos_of_pos (h.regular.pos x hi) γ)).mp (hmax hi)

theorem Model.bias_nn (h : Model f g α M) (hg : 0 ≤ γ) {D : Bins} (hv : FreePartition D)
    (u : ℝ) : 0 ≤ Bias.scaledBias f γ u D := by
  apply mul_nonneg (sq_nonneg _)
  apply Finset.sum_nonneg
  intro e he
  have ho := hv.proper e he
  rw [← Bias.centered h.dens.cont ((Bias.phi_cont hg).comp h.dens.cont) ho (Bias.psi γ)]
  obtain ⟨z,hz,hz'⟩ := Bias.avg_attained h.dens.cont ho
  rw [← hz']
  have sub := Icc_subset_Icc ho.1 ho.2.2
  have hy := h.regular.pos z (sub (Ioo_subset_Icc_self hz))
  apply intervalIntegral.integral_nonneg ho.2.1.le
  intro x hx
  have hx' := h.regular.pos x (sub hx)
  rcases hg.eq_or_lt with heq|hl
  · subst γ; exact dev_nn hx' hy
  exact power_nonneg hl hx' hy.le

variable {ε : ℕ → ℝ}

/-- No restriction on the number of bins, including when the penalty vanishes. -/
theorem Model.loss_escape (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hl : letI := h.dens.prob; l ≤ probFilter μ)
    (hp : ∀ᶠ z in l, 0 ≤ p z.1) (hlo : ∀ r : ℝ, 1/2 < r → ∀ᶠ z in l, p z.1 ≤ r)
    (he : PriceRows f α w p E) (hmix : LightMix w ε) :
    Tendsto (fun z => (d z.1)^2*powerLoss γ (ε z.1) f z.2 (E z.1 z.2)) l atTop := by
  have := h.dens.prob
  obtain ⟨m,U,hm,h1,hm',hu,hf⟩ := power_range h.dens.cont h.regular.pos h.a_pos h.A
  obtain ⟨K,hK,hk⟩ := curvature_cap hm (h1.1.trans h1.2) γ
  obtain ⟨C,B,_,_,hrel⟩ := hw.relative h.dens h.means h.a_pos h.A_pos
  have hprob : ∀ᶠ z in probFilter μ, Relative f z.2 (w z.1) (C*relativeRate w z.1) := by
    change Tendsto (fun n => (μ n).real {X | ¬ Relative f X (w n) (C*relativeRate w n)})
      atTop (𝓝 0)
    exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hrel
      (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hr : Tendsto (fun n => C*relativeRate w n) atTop (𝓝 0) := by
    simpa using hw.relative_zero.const_mul C
  have ht := (probFilter_fst μ).mono_left hl
  obtain ⟨J,hj,hpow⟩ := power_modulus (γ-1)
  obtain ⟨P,hP,hratio⟩ := h.noise_ratio γ
  have hn := h.noise_escape hw hl hp hlo he
  have hsmall := hmix.small.const_mul (2*K*U*U)
  rw [mul_zero] at hsmall
  have hJ := hr.const_mul J
  rw [mul_zero] at hJ
  refine tendsto_atTop.mpr fun R => ?_
  filter_upwards [hprob.filter_mono hl,(probFilter_ae μ he).filter_mono hl,
    ht.eventually (eventually_ge_atTop 2),ht.eventually hmix.valid,
    ht.eventually (hr.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))),
    ht.eventually (hJ.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))),
    ht.eventually (hw.gap_top.eventually (eventually_gt_atTop 0)),
    ht.eventually (hw.scales.count_top.eventually (eventually_gt_atTop 0)),
    ht.eventually (hsmall.eventually (ge_mem_nhds zero_lt_one)),
    hn.eventually (eventually_ge_atTop (P*(2*(|R|+1))))]
    with z hx hz hnum hmz hrz hjz hL hd hs hnz
  have hN := le_of_mul_le_mul_left (hnz.trans (hratio z.2 hz.valid.1 hd hL)) hP
  have hb := h.bias_nn hg hz.valid.1 (d z.1)
  have hr' := (realized_sandwich h.dens h.means h.a_pos hnum hg hj hpow hrz hx hz.valid
    hd hL (scale_identity z.1 hL)).1
  have hs' := (abs_le.mp (power_loss_good h.dens.cont h.means h.a_pos hg hm
    h1 hm' hu hf hK hk hrz hx hz.valid hmz).1).1
  have hn' := mul_le_mul_of_nonneg_right hjz
    ((show 0 ≤ 2*(|R|+1) by positivity).trans hN)
  linarith only [hn',hr',hb,hN,hs,le_abs_self R,
    mul_le_mul_of_nonneg_left hs' (sq_nonneg (d z.1))]

end OracleCount.Penalised.Extreme.Fast
