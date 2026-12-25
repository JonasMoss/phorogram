module

public import TameBins.ProfileLawsNear
import Mathlib.Tactic

/-!
# The laws of the contents

Lemma 16: `laws_goal : LawsGoal`. The laws `lawOf ρ p` are probability laws, continuous in `p` on
`[1, 3/2)`, and the sparse law for `p = 1`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Laws

variable {ρ : ℕ → ℝ → ℝ} {k : ℕ} {p q s t δ κ c ε : ℝ}

/-! ## The limit at `p = 1` -/

/-- The integral over `(0, δ)`. -/
theorem near_bounds (h : IsProfile ρ) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hp : 1 < p)
    (hp' : p < 21 / 20) (hδ : 0 < δ) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hcell : ∀ t ∈ Ioc 0 δ, |(∫ s in (1 - κ) * t..t, ρ k s * s ^ (-(20 / 21) : ℝ)) -
      c * ∫ s in (1 - κ) * t..t, s ^ (-(20 / 21) : ℝ)| ≤ ε * ∫ s in (1 - κ) * t..t,
        s ^ (-(20 / 21) : ℝ)) :
    (1 - 1 / p) * (∫ s in Ioc 0 δ, ρ k s * s ^ (-(1 / p))) ≤
      (1 - κ)⁻¹ * (c + ε) * δ ^ (1 - 1 / p) ∧
    (c * (1 - κ) - ε) * δ ^ (1 - 1 / p) ≤
      (1 - 1 / p) * ∫ s in Ioc 0 δ, ρ k s * s ^ (-(1 / p)) := by
  have hκ' : κ ∈ Ioo (0 : ℝ) 1 := ⟨hκ.1, hκ.2.trans (by norm_num)⟩
  have h0 : 0 < 1 - κ := by linarith [hκ'.2]
  have hu : 0 < 1 - 1 / p := by linarith [exponent hp]
  have iw : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / p))) volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' (exponent hp)
  have iρ : IntervalIntegrable (fun s => ρ k s * s ^ (-(1 / p))) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).2 (int_near h k hp hδ.le)
  have hsub : ∀ t ∈ Ioc 0 δ, uIcc ((1 - κ) * t) t ⊆ uIcc 0 δ := fun t ht => by
    have h1 : 0 ≤ (1 - κ) * t := mul_nonneg h0.le ht.1.le
    have h2 : (1 - κ) * t ≤ t := by nlinarith [hκ.1, ht.1]
    rw [uIcc_of_le h2, uIcc_of_le hδ.le]
    exact Icc_subset_Icc h1 ht.2
  have hI : (1 - 1 / p) * (∫ s in (0 : ℝ)..δ, s ^ (-(1 / p))) = δ ^ (1 - 1 / p) := by
    rw [integral_rpow (.inl (exponent hp)), show -(1 / p) + 1 = 1 - 1 / p by ring,
      Real.zero_rpow hu.ne', sub_zero, mul_div_cancel₀ _ hu.ne']
  rw [← intervalIntegral.integral_of_le hδ.le, ← hI]
  set K := (1 - κ)⁻¹ with hK
  have hK0 : 0 < K := inv_pos.2 h0
  have h1 := telescope hκ' hδ (iρ.sub (iw.const_mul (K * (c + ε)))) fun t ht => by
    rw [intervalIntegral.integral_sub (iρ.mono_set (hsub t ht))
      ((iw.const_mul _).mono_set (hsub t ht)), intervalIntegral.integral_const_mul]
    linarith [(cell h hκ hp hp' ht.1 hc hε (hcell t ht)).1]
  have h2 := telescope hκ' hδ ((iw.const_mul (c - K * ε)).sub (iρ.const_mul K)) fun t ht => by
    rw [intervalIntegral.integral_sub ((iw.const_mul _).mono_set (hsub t ht))
      ((iρ.const_mul _).mono_set (hsub t ht)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    linarith [(cell h hκ hp hp' ht.1 hc hε (hcell t ht)).2]
  rw [intervalIntegral.integral_sub iρ (iw.const_mul _), intervalIntegral.integral_const_mul,
    sub_nonpos] at h1
  rw [intervalIntegral.integral_sub (iw.const_mul _) (iρ.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sub_nonpos] at h2
  set I := ∫ s in (0 : ℝ)..δ, s ^ (-(1 / p))
  set N := ∫ s in (0 : ℝ)..δ, ρ k s * s ^ (-(1 / p))
  constructor
  · calc _ ≤ (1 - 1 / p) * (K * (c + ε) * I) := mul_le_mul_of_nonneg_left h1 hu.le
      _ = _ := by ring
  · have h3 := mul_le_mul_of_nonneg_left h2 h0.le
    have h4 : (1 - κ) * K = 1 := mul_inv_cancel₀ h0.ne'
    have h5 : (c * (1 - κ) - ε) * I ≤ N := by
      calc _ = (1 - κ) * ((c - K * ε) * I) := by linear_combination (ε * I) * h4
        _ ≤ (1 - κ) * (K * N) := h3
        _ = N := by rw [← mul_assoc, h4, one_mul]
    calc _ = (1 - 1 / p) * ((c * (1 - κ) - ε) * I) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hu.le

theorem weight_split (h : IsProfile ρ) (k : ℕ) (hp : 1 < p) (hp' : p < 5 / 4) (hδ : 0 < δ) :
    (∫ s in Ioc 0 δ, ρ k s * s ^ (-(1 / p))) ≤ weight ρ p k ∧
    weight ρ p k ≤ (∫ s in Ioc 0 δ, ρ k s * s ^ (-(1 / p))) + ∫ s in Ioi δ,
      (ρ 0 s * s ^ (-(1 / 1) : ℝ) + ρ 0 s * s ^ (-(1 / (5 / 4)) : ℝ)) := by
  have hfar := int_far h k hp.le (by linarith) hδ
  rw [weight, ← Ioc_union_Ioi_eq_Ioi hδ.le, setIntegral_union (by
    exact Set.disjoint_left.2 fun x hx hx' => hx.2.not_gt hx') measurableSet_Ioi
    (int_near h k hp hδ.le) hfar]
  constructor
  · refine le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ioi fun s hs => ?_)
    have hs : 0 < s := hδ.trans hs
    exact mul_nonneg (h.mem k s hs).1 (Real.rpow_nonneg hs.le _)
  · refine add_le_add le_rfl (setIntegral_mono_on hfar ((int_far h 0 le_rfl (by norm_num) hδ).add
      (int_far h 0 (by norm_num) (by norm_num) hδ)) measurableSet_Ioi fun s hs => ?_)
    exact (le_abs_self _).trans (dominated h k (by linarith) one_pos hp.le hp'.le (hδ.trans hs))

/-- **The weights near `p = 1`.** -/
theorem weight_lim (h : IsProfile ρ) (k : ℕ) :
    Tendsto (fun p : ℝ => (1 - 1 / p) * weight ρ p k) (𝓝[>] 1)
      (𝓝 (√(Real.exp 1) / 2 * if k = 0 then 1 else sparse k)) := by
  set c : ℝ := √(Real.exp 1) / 2 * if k = 0 then 1 else sparse k with hc
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (by
    split_ifs
    · exact zero_le_one
    · exact Greedy.sparse_nonneg k)
  have hu : Tendsto (fun p : ℝ => 1 - 1 / p) (𝓝[>] 1) (𝓝 0) := by
    have : ContinuousAt (fun p : ℝ => 1 - 1 / p) 1 := by fun_prop (disch := norm_num)
    simpa [ContinuousAt] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  have hpow : ∀ δ : ℝ, 0 < δ → Tendsto (fun p : ℝ => δ ^ (1 - 1 / p)) (𝓝[>] 1) (𝓝 1) :=
    fun δ hδ => by
      have := (Real.continuousAt_const_rpow (a := δ) (b := 0) hδ.ne').tendsto.comp hu
      simpa [Function.comp_def] using this
  -- the bounds for one `κ`, with `ε = κ`
  have key : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), ∃ δ T : ℝ, 0 < δ ∧ ∀ᶠ p : ℝ in 𝓝[>] 1,
      (1 - 1 / p) * weight ρ p k ≤ (1 - κ)⁻¹ * (c + κ) * δ ^ (1 - 1 / p) + (1 - 1 / p) * T ∧
      (c * (1 - κ) - κ) * δ ^ (1 - 1 / p) ≤ (1 - 1 / p) * weight ρ p k := by
    intro κ hκ
    obtain ⟨δ, hδ, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
      ((h.small k κ hκ).eventually (Metric.closedBall_mem_nhds _ hκ.1))
    have hδ : 0 < δ := hδ
    refine ⟨δ, ∫ s in Ioi δ, (ρ 0 s * s ^ (-(1 / 1) : ℝ) + ρ 0 s * s ^ (-(1 / (5 / 4)) : ℝ)),
      hδ, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 21 / 20 by norm_num)] with p hp
    have hu0 : 0 < 1 - 1 / p := by linarith [exponent hp.1]
    have h2 := near_bounds (k := k) (c := c) (ε := κ) h hκ hp.1 hp.2 hδ hc0 hκ.1.le fun t ht => by
      have h3 : |_ / _ - c| ≤ κ := h1 ht
      have h4 : (1 - κ) * t < t := by nlinarith [hκ.1, ht.1]
      have h5 : 0 < (1 - κ) * t := mul_pos (by linarith [hκ.2]) ht.1
      have h6 : 0 < ∫ s in (1 - κ) * t..t, s ^ (-(20 / 21) : ℝ) :=
        intervalIntegral.intervalIntegral_pos_of_pos_on (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le h4.le]
          exact continuousOn_id.rpow_const fun s hs => .inl (h5.trans_le hs.1).ne'))
          (fun s hs => Real.rpow_pos_of_pos (h5.trans hs.1) _) h4
      have h7 := mul_le_mul_of_nonneg_right h3 h6.le
      rwa [← abs_of_pos h6, ← abs_mul, abs_of_pos h6, sub_mul, div_mul_cancel₀ _ h6.ne'] at h7
    obtain ⟨h3, h4⟩ := weight_split h k hp.1 (hp.2.trans (by norm_num)) hδ
    refine ⟨?_, h2.2.trans (mul_le_mul_of_nonneg_left h3 hu0.le)⟩
    refine (mul_le_mul_of_nonneg_left h4 hu0.le).trans ?_
    rw [mul_add]
    exact add_le_add h2.1 le_rfl
  have hκ0 : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 : Tendsto (fun κ : ℝ => c * (1 - κ) - κ) (𝓝[>] 0) (𝓝 c) := by
      have : Continuous fun κ : ℝ => c * (1 - κ) - κ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨κ, hκ, h2⟩ := (hκ0.and (h1.eventually (lt_mem_nhds ha))).exists
    obtain ⟨δ, T, hδ, h3⟩ := key κ hκ
    have h4 := (hpow δ hδ).const_mul (c * (1 - κ) - κ)
    rw [mul_one] at h4
    filter_upwards [h3, h4.eventually (lt_mem_nhds h2)] with p h5 h6 using h6.trans_le h5.2
  · have h1 : Tendsto (fun κ : ℝ => (1 - κ)⁻¹ * (c + κ)) (𝓝[>] 0) (𝓝 c) := by
      have : ContinuousAt (fun κ : ℝ => (1 - κ)⁻¹ * (c + κ)) 0 := by fun_prop (disch := norm_num)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨κ, hκ, h2⟩ := (hκ0.and (h1.eventually (gt_mem_nhds ha))).exists
    obtain ⟨δ, T, hδ, h3⟩ := key κ hκ
    have h4 := ((hpow δ hδ).const_mul ((1 - κ)⁻¹ * (c + κ))).add (hu.mul_const T)
    rw [mul_one, zero_mul, add_zero] at h4
    filter_upwards [h3, h4.eventually (gt_mem_nhds h2)] with p h5 h6 using h5.1.trans_lt h6

/-! ## The laws -/

theorem weight_pos (h : IsProfile ρ) (hp : 1 < p) (hp' : p < 3 / 2) : 0 < weight ρ p 0 := by
  have h1 : ∀ s ∈ Ioi (0 : ℝ), 0 < ρ 0 s * s ^ (-(1 / p)) := fun s hs =>
    mul_pos (h.pos s hs) (Real.rpow_pos_of_pos hs _)
  rw [weight, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => (h1 s hs).le))
    (int_all h 0 hp hp')]
  refine lt_of_lt_of_le (b := volume (Ioi (0 : ℝ))) (by simp) (measure_mono fun s hs => ?_)
  exact ⟨(h1 s hs).ne', hs⟩

theorem weight_nonneg (h : IsProfile ρ) (p : ℝ) (k : ℕ) : 0 ≤ weight ρ p k :=
  setIntegral_nonneg measurableSet_Ioi fun s hs =>
    mul_nonneg (h.mem k s hs).1 (Real.rpow_nonneg (le_of_lt hs) _)

theorem weight_sum (h : IsProfile ρ) (hp : 1 < p) (hp' : p < 3 / 2) :
    HasSum (fun k => weight ρ p (k + 1)) (weight ρ p 0) := by
  have hs1 : ∀ s ∈ Ioi (0 : ℝ), HasSum (fun k => ρ (k + 1) s * s ^ (-(1 / p)))
      (ρ 0 s * s ^ (-(1 / p))) := fun s hs => (h.sum s hs).mul_right _
  have ae : ∀ {P : ℝ → Prop}, (∀ s ∈ Ioi (0 : ℝ), P s) → ∀ᵐ s ∂volume.restrict (Ioi 0), P s :=
    fun hP => (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hP)
  refine hasSum_integral_of_dominated_convergence (fun k s => ρ (k + 1) s * s ^ (-(1 / p)))
    (fun k => aesm h (k + 1) p subset_rfl measurableSet_Ioi) (fun k => ae fun s hs => ?_)
    (ae fun s hs => (hs1 s hs).summable) ?_ (ae hs1)
  · exact (Real.norm_of_nonneg (mul_nonneg (h.mem _ s hs).1 (Real.rpow_nonneg (le_of_lt hs) _))).le
  · exact (int_all h 0 hp hp').congr (ae fun s hs => (hs1 s hs).tsum_eq.symm)

theorem weight_cont (h : IsProfile ρ) (k : ℕ) (hp : 1 < p) (hp' : p < 3 / 2) :
    ContinuousAt (fun p => weight ρ p k) p := by
  obtain ⟨p₁, h1, h2⟩ := exists_between hp
  obtain ⟨p₂, h3, h4⟩ := exists_between hp'
  unfold weight
  refine continuousAt_of_dominated (bound := fun s => ρ 0 s * s ^ (-(1 / p₁)) +
    ρ 0 s * s ^ (-(1 / p₂))) (.of_forall fun q => aesm h k q subset_rfl measurableSet_Ioi) ?_
    ((int_all h 0 h1 (by linarith)).add (int_all h 0 (by linarith) h4)) ?_
  · filter_upwards [Ioo_mem_nhds h2 h3] with q hq
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs =>
      dominated h k (by linarith [hq.1]) (by linarith) hq.1.le hq.2.le hs)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_)
    have hs : 0 < s := hs
    have h5 : ContinuousAt (fun p : ℝ => -(1 / p)) p := by
      fun_prop (disch := linarith)
    exact continuousAt_const.mul (continuousAt_const.rpow h5 (.inl hs.ne'))

/-- **The laws** (Lemma 16). -/
theorem _root_.TameBins.Profile.laws_goal : LawsGoal := by
  intro ρ h
  refine ⟨fun p hp => ⟨weight_pos h hp.1 hp.2, fun k => int_all h k hp.1 hp.2⟩, fun p hp => ?_,
    fun k hk p hp => ?_⟩
  · rcases hp.1.eq_or_lt with h1 | h1
    · subst h1
      simp only [lawOf, ite_true]
      exact ⟨fun k => Greedy.sparse_nonneg _, Greedy.hasSum_sparse⟩
    · simp only [lawOf, h1.ne', ite_false]
      have h2 := weight_pos h h1 hp.2
      refine ⟨fun k => div_nonneg (weight_nonneg h p _) h2.le, ?_⟩
      have h3 := (weight_sum h h1 hp.2).div_const (weight ρ p 0)
      rwa [div_self h2.ne'] at h3
  · rcases hp.1.eq_or_lt with h1 | h1
    · subst h1
      refine ContinuousWithinAt.mono (continuousWithinAt_Ioi_iff_Ici.1 ?_) Ico_subset_Ici_self
      have hγ : √(Real.exp 1) / 2 ≠ 0 := by positivity
      have h2 := (weight_lim h k).div (weight_lim h 0) (by simpa using hγ)
      rw [ite_eq_right (by omega : k ≠ 0), ite_eq_left rfl, mul_one,
        mul_div_cancel_left₀ _ hγ] at h2
      have h3 : lawOf ρ 1 k = sparse k := by simp [lawOf]
      rw [ContinuousWithinAt, h3]
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hp : 1 < p := hp
      have h4 : 1 - 1 / p ≠ 0 := by linarith [exponent hp] |> ne_of_gt
      simp only [Pi.div_apply, lawOf, hp.ne', ite_false]
      exact mul_div_mul_left _ _ h4
    · refine ContinuousAt.continuousWithinAt ?_
      refine ((weight_cont h k h1 hp.2).div (weight_cont h 0 h1 hp.2)
        (weight_pos h h1 hp.2).ne').congr ?_
      filter_upwards [lt_mem_nhds h1] with q hq
      simp [lawOf, hq.ne']

end TameBins.Profile.Laws
