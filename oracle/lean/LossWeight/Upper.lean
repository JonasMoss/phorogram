import LossWeight.Loss

/-! # The upper bound for the mean of the priced weighted loss -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.LossWeight
open GeneralPilot SharpRisk SharpCount AlmostSure Budget

variable {v f g : ℝ → ℝ} {a b t δ : ℝ} {n N m : ℕ}

/-- The sum of the weighted block values, with the weight at the left end of each block. -/
def blockSumW {n : ℕ} (v f : ℝ → ℝ) (t : ℝ) (X : Fin n → ℝ) (N m : ℕ) : ℝ :=
  ∑ J ∈ Finset.range N, v ((J:ℝ)/N) * blockP (t / v ((J:ℝ)/N)) f X N m J

theorem lossOf_cost (f : ℝ → ℝ) (hn : 0 < n) (X : Fin n → ℝ) (C : Bins) :
    ∑ e ∈ C, binCost f n (draw n X) e = n * lossOf f X C := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [lossOf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [binCost, binLossOf, cnt_draw, mul_div_mul_left _ _ hn']; rfl

theorem block_mem {J : ℕ} (hN : 0 < N) (hJ : J < N) {x : ℝ}
    (hx : x ∈ Icc ((J:ℝ)/N) (((J+1:ℕ):ℝ)/N)) : x ∈ Icc (0:ℝ) 1 ∧ (J:ℝ)/N ∈ Icc (0:ℝ) 1 ∧
      |x - (J:ℝ)/N| ≤ 1/N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : ((J+1:ℕ):ℝ)/N ≤ 1 := by rw [div_le_one hN']; exact_mod_cast hJ
  have h2 : 0 ≤ (J:ℝ)/N := by positivity
  have h3 := hx.2
  push_cast at h3
  rw [add_div] at h3
  refine ⟨⟨h2.trans hx.1, hx.2.trans h1⟩, ⟨h2, (hx.1.trans hx.2).trans h1⟩, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.2 hx.1)]; linarith

/-- The infimum is at most the sum over the blocks, up to the factor 1+δ. -/
theorem pricedW_le_blocks (hv : Weight v a b) (ht : 0 ≤ t) (hf : Continuous f) (hn : 0 < n)
    (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) (hδ : 0 ≤ δ)
    (hw : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x - y| ≤ 1/N → v x ≤ (1+δ) * v y) :
    pricedW v f t X ≤ (1+δ) * blockSumW v f t X N m := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h1 (J : ℕ) := opt_patchP (hv.div_nonneg ht ((J:ℝ)/N)) f X hN hm J m
  choose C hC hl using h1
  have hz : Monotone fun J : ℕ => (J:ℝ)/N := fun i j h => by dsimp only; gcongr
  obtain ⟨B, hB, h2⟩ := join_blocks hv hf hn X ht hδ (K := N) hz (by simp) (div_self hN'.ne')
    (P := C) (w := fun J => v ((J:ℝ)/N)) (fun J _ => by
      have h := hC J
      rw [node_first, node_end N J hm] at h
      push_cast
      exact ⟨h.proper, h.sep, h.covers⟩)
    (fun J hJ x hx => by
      obtain ⟨m1, m2, m3⟩ := block_mem hN hJ hx
      exact hw x m1 _ m2 m3)
  refine (pricedW_le hv f ht X hB).trans (h2.trans ?_)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun J _ => ?_) (by linarith)
  have hp := hv.pos' ((J:ℝ)/N)
  have h3 := mul_le_mul_of_nonneg_left (hl J) hp.le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, lossOf_cost f hn X, Finset.sum_const, nsmul_eq_mul]
  refine le_of_eq_of_le ?_ h3
  field_simp

theorem integral_blockSumW (hv : Weight v a b) (ht : 0 ≤ t) (hD : Dens f g) (hn : 0 < n)
    (hm : 0 < m) : Integrable (fun X => blockSumW v f t X N m) (iidLaw (densLaw f) n) ∧
      ∫ X, blockSumW v f t X N m ∂iidLaw (densLaw f) n =
        ∑ J ∈ Finset.range N, meanW v f t n N m J := by
  have h : ∀ J ∈ Finset.range N, Integrable (fun X => v ((J:ℝ)/N) *
      blockP (t / v ((J:ℝ)/N)) f X N m J) (iidLaw (densLaw f) n) := fun J hJ =>
    (integrable_blockP (hv.div_nonneg ht _) hD hn hm (Finset.mem_range.mp hJ)).const_mul _
  refine ⟨integrable_finsetSum _ h, ?_⟩
  simp only [blockSumW]
  rw [integral_finsetSum _ h]
  exact Finset.sum_congr rfl fun J _ => integral_const_mul _ _

theorem blocks_tendsto {T : ℕ} (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, 1/(blocks T n:ℝ) ≤ ρ := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  filter_upwards [cbrt_tendsto.eventually_ge_atTop (T/ρ), eventually_gt_atTop 0] with n h1 hn
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
  rw [div_le_iff₀ hρ] at h1
  rw [div_le_iff₀ hN]
  have h2 := mul_le_mul_of_nonneg_right (blocks_mul_ge hT n) hρ.le
  refine le_of_mul_le_mul_right ?_ hT'
  linarith

/-- The priced loss is at most n b times the loss of one bin plus t. -/
theorem pricedW_bdd (hv : Weight v a b) (h : H1Density f) (ht : 0 ≤ t) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ n : ℕ, 0 < n → ∀ X : Fin n → ℝ, pricedW v f t X ≤ D * n := by
  obtain ⟨D, hD0, hD⟩ := one_bin_bdd h
  have hb := hv.b_pos
  refine ⟨b*D + t, by positivity, fun n hn X => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := pricedW_le hv f ht X one_bin_free
  have h2 := lossW_le hv h.dens.cont X one_bin_free
  rw [lossW_ext, histLoss_ext] at h2
  have h3 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (hD n hn X) hb.le))
    (zero_le_one.trans hn1)
  have h4 := mul_le_mul_of_nonneg_left hn1 ht
  rw [Finset.card_singleton, Nat.cast_one, mul_one] at h1
  linarith

theorem integrable_pricedW (hv : Weight v a b) (h : H1Density f) (ht : 0 ≤ t) (hn : 0 < n) :
    Integrable (pricedW (n := n) v f t) (sampleLaw f n) := by
  have : IsProbabilityMeasure (densLaw f) := h.prob
  obtain ⟨D, -, hD⟩ := pricedW_bdd hv h ht
  exact Integrable.of_bound (measurable_pricedW hv h hn ht).aestronglyMeasurable (D*n)
    (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (pricedW_nonneg hv f ht X)]; exact hD n hn X)

theorem pricedW_ext (v f : ℝ → ℝ) (t : ℝ) (X : Fin n → ℝ) :
    pricedW v (ext f) t X = pricedW v f t X := by simp only [pricedW, lossW_ext]

theorem priceW_int (v f : ℝ → ℝ) (t : ℝ) :
    ∫ x in (0:ℝ)..1, dW v (ext f) (slopeOf f) t x = priceW v f t := unit_integral _

/-- **The upper bound** for the mean. -/
theorem pricedW_upper (hv : Weight v a b) (h : H1Density f) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ X, pricedW v f t X ∂sampleLaw f n) / (n:ℝ)^(1/3:ℝ) ≤
      priceW v f t + ε := by
  have hD := h.dens
  set G := priceW v f t with hG
  have hG0 : 0 ≤ G := priceW_nonneg hv h ht
  have hlim := mesh_limitW hv hD ht
  rw [show (∫ x in (0:ℝ)..1, dW v (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) t x) = G from
    priceW_int v f t] at hlim
  obtain ⟨q, h1, hq⟩ := ((hlim.eventually_lt_const
    (lt_add_of_pos_right _ (half_pos hε))).and (eventually_gt_atTop 0)).exists
  set δ := ε/2/(G+ε/2) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : (1+δ) * (G+ε/2) = G + ε := by
    rw [hδdef]; field_simp; ring
  obtain ⟨ρ, hρ, hw⟩ := hv.near hδ
  filter_upwards [(sumW_tendsto hv ht hD hq hq).eventually_lt_const h1, blocks_tendsto hq hρ,
    eventually_gt_atTop 0] with n h2 h3 hn
  have hm : 0 < q*q := Nat.mul_pos hq hq
  have hT : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  obtain ⟨i1, i2⟩ := integral_blockSumW (N := blocks q n) hv ht hD hn hm
  rw [h.law_ext] at i1 i2
  have h4 : ∫ X, pricedW v f t X ∂sampleLaw f n ≤
      ∫ X, (1+δ) * blockSumW v (ext f) t X (blocks q n) (q*q) ∂sampleLaw f n :=
    integral_mono (integrable_pricedW hv h ht hn) (i1.const_mul _) fun X => by
      rw [← pricedW_ext]
      exact pricedW_le_blocks hv ht hD.cont hn X (blocks_pos hq hn) hm hδ.le
        fun x hx y hy hxy => hw x hx y hy (hxy.trans h3)
  rw [integral_const_mul] at h4
  change _ ≤ (1+δ) * ∫ X, _ ∂iidLaw (densLaw f) n at h4
  rw [i2] at h4
  rw [div_lt_iff₀ hT] at h2
  rw [div_le_iff₀ hT, ← hδ1, mul_assoc]
  exact h4.trans (mul_le_mul_of_nonneg_left h2.le (by positivity))

end OracleCount.LossWeight
