import RandomCuts.Costs

/-! # All bins get short

For almost all candidates the longest of all bins that d rounds could make tends to zero with d. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts

variable {M : ℕ}

/-- The sum of the powers of the lengths over all bins that candidates could make in d rounds. -/
def powers (s : ℕ) : ℕ → Tree (Fin M → ℝ) → ℝ≥0∞
  | 0, _ => 1
  | d+1, V => ∑ i, (ENNReal.ofReal (V [] i)^s * powers s d (below false V) +
      ENNReal.ofReal (1 - V [] i)^s * powers s d (below true V))

theorem powers_meas (s d : ℕ) : Measurable (powers (M := M) s d) := by
  induction d with
  | zero => exact measurable_const
  | succ d ih =>
    have hu (i : Fin M) : Measurable fun V : Tree (Fin M → ℝ) => V [] i :=
      (measurable_pi_apply i).comp (measurable_pi_apply [])
    exact Finset.measurable_sum _ fun i _ =>
      (((hu i).ennreal_ofReal.pow_const s).mul (ih.comp (below_meas false))).add
        ((((hu i).const_sub 1).ennreal_ofReal.pow_const s).mul (ih.comp (below_meas true)))

theorem longest_pow_le {s : ℕ} (hs : s ≠ 0) (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)}, Inside V →
    ENNReal.ofReal (longest d V)^s ≤ powers s d V := by
  induction d with
  | zero => intro V _; simp [longest, powers]
  | succ d ih =>
    intro V hV
    rcases isEmpty_or_nonempty (Fin M) with hM | hM
    · rw [longest, Real.iSup_of_isEmpty, powers, Finset.univ_eq_empty, Finset.sum_empty, ENNReal.ofReal_zero,
        zero_pow hs]
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => max (V [] i * longest d (below false V))
      ((1 - V [] i) * longest d (below true V)))
    rw [longest, ← hi, powers]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ENNReal.ofReal (V [] i)^s * powers s d (below false V) +
      ENNReal.ofReal (1 - V [] i)^s * powers s d (below true V)) (fun _ _ => zero_le) (Finset.mem_univ i))
    have h0 := (hV [] i).1.le
    have h1 := sub_nonneg.mpr (hV [] i).2.le
    rcases le_total ((1 - V [] i) * longest d (below true V)) (V [] i * longest d (below false V)) with h | h
    · rw [max_eq_left h, ENNReal.ofReal_mul h0, mul_pow]
      exact le_add_right (mul_le_mul_right (ih (hV.below _)) _)
    · rw [max_eq_right h, ENNReal.ofReal_mul h1, mul_pow]
      exact le_add_left (mul_le_mul_right (ih (hV.below _)) _)

theorem uniform_pow (s : ℕ) : ∫⁻ p, ENNReal.ofReal p^s ∂uniform = ENNReal.ofReal (1/(s+1)) ∧
    ∫⁻ p, ENNReal.ofReal (1-p)^s ∂uniform = ENNReal.ofReal (1/(s+1)) := by
  have key {φ : ℝ → ℝ} (hc : Continuous φ) (h0 : ∀ p ∈ Icc (0:ℝ) 1, 0 ≤ φ p) :
      ∫⁻ p, ENNReal.ofReal (φ p)^s ∂uniform = ENNReal.ofReal (∫ p in (0:ℝ)..1, φ p^s) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal]
    · refine setLIntegral_congr_fun measurableSet_Icc fun p hp => ?_
      exact (ENNReal.ofReal_pow (h0 p hp) s).symm
    · exact (hc.pow s).continuousOn.integrableOn_Icc
    · exact (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun p hp => pow_nonneg (h0 p hp) s)
  constructor
  · rw [key (φ := fun p => p) (by fun_prop) fun p hp => hp.1]; congr 1; simp [integral_pow]
  · rw [key (φ := fun p => 1-p) (by fun_prop) fun p hp => sub_nonneg.mpr hp.2]
    congr 1
    rw [intervalIntegral.integral_comp_sub_left (fun p => p^s) 1]
    simp [integral_pow]

theorem powers_mean (s d : ℕ) : ∫⁻ V, powers s d V ∂cutLaw M = ENNReal.ofReal (2*M/(s+1))^d := by
  induction d with
  | zero => simp [powers]
  | succ d ih =>
    have hp := powers_meas (M := M) s d
    have one (b : Bool) (i : Fin M) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
        ∫⁻ V, φ (V [] i) * powers s d (below b V) ∂cutLaw M =
          (∫⁻ p, φ p ∂uniform) * ENNReal.ofReal (2*M/(s+1))^d := by
      have h1 := (side (Measure.pi fun _ : Fin M => uniform) b).lintegral_comp
        (f := fun q : (Fin M → ℝ) × Tree (Fin M → ℝ) => φ (q.1 i) * powers s d q.2)
        (show Measurable fun q : (Fin M → ℝ) × Tree (Fin M → ℝ) => φ (q.1 i) * powers s d q.2 from
          (hφ.comp ((measurable_pi_apply i).comp measurable_fst)).mul (hp.comp measurable_snd))
      have h2 := lintegral_prod_mul (μ := Measure.pi fun _ : Fin M => uniform)
        (ν := treeLaw (Measure.pi fun _ : Fin M => uniform)) (f := fun U => φ (U i)) (g := powers s d)
        (hφ.comp (measurable_pi_apply i)).aemeasurable hp.aemeasurable
      have h3 := (measurePreserving_eval (fun _ : Fin M => uniform) i).lintegral_comp hφ
      change _ = ENNReal.ofReal (2*M/(s+1))^d at ih
      unfold cutLaw at ih ⊢
      rw [h1, h2, ih]
      exact congrArg (· * _) h3
    have hu (i : Fin M) : Measurable fun V : Tree (Fin M → ℝ) => V [] i :=
      (measurable_pi_apply i).comp (measurable_pi_apply [])
    have m1 : Measurable fun p : ℝ => ENNReal.ofReal p^s := by fun_prop
    have m2 : Measurable fun p : ℝ => ENNReal.ofReal (1-p)^s := by fun_prop
    simp only [powers]
    have k1 (i : Fin M) : Measurable fun V : Tree (Fin M → ℝ) =>
        ENNReal.ofReal (V [] i)^s * powers s d (below false V) := (m1.comp (hu i)).mul (hp.comp (below_meas false))
    have k2 (i : Fin M) : Measurable fun V : Tree (Fin M → ℝ) =>
        ENNReal.ofReal (1 - V [] i)^s * powers s d (below true V) := (m2.comp (hu i)).mul (hp.comp (below_meas true))
    rw [lintegral_finsetSum _ fun i _ => show Measurable fun V : Tree (Fin M → ℝ) =>
      ENNReal.ofReal (V [] i)^s * powers s d (below false V) +
        ENNReal.ofReal (1 - V [] i)^s * powers s d (below true V) from (k1 i).add (k2 i)]
    have e (i : Fin M) : ∫⁻ V, (ENNReal.ofReal (V [] i)^s * powers s d (below false V) +
        ENNReal.ofReal (1 - V [] i)^s * powers s d (below true V)) ∂cutLaw M =
        ENNReal.ofReal (2/(s+1)) * ENNReal.ofReal (2*M/(s+1))^d := by
      rw [lintegral_add_left (k1 i), one false i m1, one true i m2,
        (uniform_pow s).1, (uniform_pow s).2, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2; ring
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, pow_succ', ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring

/-- The longest possible bin tends to zero. -/
theorem longest_tendsto (M : ℕ) : ∀ᵐ V ∂cutLaw M, Tendsto (fun d => longest d V) atTop (𝓝 0) := by
  set s := 4*M+1 with hs
  have hr : ENNReal.ofReal (2*M/((s:ℕ)+1)) ≤ 2⁻¹ := by
    rw [show (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_div_iff₀ (by positivity) two_pos, hs]
    push_cast; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]
  have h1 : ∫⁻ V, ∑' d, powers s d V ∂cutLaw M ≠ ∞ := by
    rw [lintegral_tsum fun d => (powers_meas s d).aemeasurable]
    simp only [powers_mean]
    refine ne_top_of_le_ne_top (b := ∑' d : ℕ, (2:ℝ≥0∞)⁻¹^d) ?_ (tsum_le_tsum fun d => by dsimp only; gcongr)
    rw [ENNReal.tsum_geometric]; simp
  filter_upwards [ae_lt_top (Measurable.tsum fun d => powers_meas s d) h1, inside_ae] with V h2 hV
  have h3 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h2.ne
  have h4 : Tendsto (fun d => ENNReal.ofReal (longest d V)^s) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun d => longest_pow_le (by omega) d hV
  have h5 : Tendsto (fun d => ENNReal.ofReal (longest d V)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := 1/(s:ℝ))).tendsto 0 |>.comp h4
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at this
    refine this.congr fun d => ?_
    rw [Function.comp_apply, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel (by positivity),
      ENNReal.rpow_one]
  have h6 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h5
  exact h6.congr fun d => ENNReal.toReal_ofReal (longest_nonneg d hV)

end OracleCount.RandomCuts
