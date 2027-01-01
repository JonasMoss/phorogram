import PrunedTree.GoodBasic

/-! # The Haar functions are complete

`square_le`: a bound for the energies of all levels bounds the integral of f². The averages over the dyadic intervals
around x tend to f(x) for almost every x, and then Fatou's lemma applies. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.PrunedTree.Good

variable {f : ℝ → ℝ}

/-- The average over the interval of level j that contains x. -/
def avg (f : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ := 2^j * mass f (j, ⌈x*2^j⌉₊ - 1)

theorem number_eq {j k : ℕ} {x : ℝ} (hx : x ∈ cell (j,k)) : ⌈x*2^j⌉₊ - 1 = k := by
  have h2 : (0:ℝ) < 2^j := by positivity
  have h3 : ⌈x*2^j⌉₊ = k+1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    exact ⟨by simpa using (div_lt_iff₀ h2).mp hx.1, by simpa using (le_div_iff₀ h2).mp hx.2⟩
  omega

theorem avg_meas (f : ℝ → ℝ) (j : ℕ) : Measurable (avg f j) :=
  ((measurable_of_countable fun k : ℕ => (2:ℝ)^j * mass f (j, k-1))).comp
    (Nat.measurable_ceil.comp (measurable_id.mul_const _))

theorem avg_square (f : ℝ → ℝ) (j : ℕ) :
    ∫⁻ x in Ioc 0 1, ENNReal.ofReal (avg f j x ^ 2) = ENNReal.ofReal (energy f j) := by
  rw [lintegral_cells _ j, energy, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [setLIntegral_congr_fun (cell_meas _) (g := fun _ => ENNReal.ofReal ((2^j * mass f (j,k))^2)) fun x hx => by
    simp only [avg, number_eq hx], setLIntegral_const, cell_vol, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

theorem avg_tendsto (hf : IntegrableOn f (Ioc 0 1)) :
    ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), Tendsto (fun j => avg f j x) atTop (𝓝 (f x)) := by
  have hg : Integrable ((Ioc (0:ℝ) 1).indicator f) := (integrable_indicator_iff measurableSet_Ioc).mpr hf
  have h := IsUnifLocDoublingMeasure.ae_tendsto_average volume hg.locallyIntegrable 1
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioc] with x hx hx1
  choose k hk hk2 using fun j => exists_cell j hx1
  have hd : Tendsto (fun j : ℕ => (1:ℝ)/2/2^j) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun j => by simp only [mem_Ioi]; positivity⟩
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have e : ∀ j, Metric.closedBall (((k j:ℝ)+1/2)/2^j) ((1:ℝ)/2/2^j) = Icc ((k j:ℝ)/2^j) (((k j:ℝ)+1)/2^j) := by
    intro j; rw [Real.closedBall_eq_Icc]; congr 1 <;> ring
  have := hx (l := atTop) (fun j => ((k j:ℝ)+1/2)/2^j) (fun j => (1:ℝ)/2/2^j) hd
    (Eventually.of_forall fun j => by rw [one_mul, e]; exact Ioc_subset_Icc_self (hk2 j))
  rw [indicator_of_mem hx1] at this
  refine this.congr fun j => ?_
  rw [e, avg, number_eq (hk2 j), setAverage_eq, integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ioc fun y hy => indicator_of_mem (cell_sub (hk j) hy) f]
  have e2 : volume.real (Icc ((k j:ℝ)/2^j) (((k j:ℝ)+1)/2^j)) = 1/2^j := by
    rw [Real.volume_real_Icc_of_le (by gcongr; linarith)]; ring
  rw [e2, smul_eq_mul, one_div, inv_inv]; rfl

/-- **Completeness.** -/
theorem square_le (hf : IntegrableOn f (Ioc 0 1)) (h2 : IntegrableOn (fun x => f x ^ 2) (Ioc 0 1)) {S : ℝ}
    (hS : ∀ j, energy f j ≤ S) : ∫ x in (0:ℝ)..1, f x ^ 2 ≤ S := by
  have h0 : 0 ≤ S := le_trans (by rw [energy]; positivity) (hS 0)
  rw [intervalIntegral.integral_of_le zero_le_one]
  rw [← ENNReal.ofReal_le_ofReal_iff h0,
    ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ => sq_nonneg _)]
  calc _ = ∫⁻ x in Ioc 0 1, liminf (fun j => ENNReal.ofReal (avg f j x ^ 2)) atTop := by
        refine lintegral_congr_ae ((avg_tendsto hf).mono fun x hx => ?_)
        exact ((ENNReal.continuous_ofReal.tendsto _).comp (hx.pow 2)).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ x in Ioc 0 1, ENNReal.ofReal (avg f j x ^ 2)) atTop :=
        lintegral_liminf_le fun j => ((avg_meas f j).pow_const 2).ennreal_ofReal
    _ ≤ ENNReal.ofReal S := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨j, hj⟩ := hb.exists
        exact hj.trans ((avg_square f j).trans_le (ENNReal.ofReal_le_ofReal (hS j)))

end OracleCount.PrunedTree.Good
