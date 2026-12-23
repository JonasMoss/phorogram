module

public import SharpRisk.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The universal constant

`sharpC` is an infimum over all grids. Lemma 3 of the note shows that every fine and long grid
comes close to it (`modelRisk_near`). Lemma 4 transfers this to all slopes and densities by scaling:
`modelRisk_ge` is the bound for every grid, `modelRisk_tendsto` is the limit. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

theorem ratio_nonneg (p : {p : ℕ × ℝ // 0 < p.1 ∧ 0 < p.2}) :
    0 ≤ modelRisk 1 1 p.1.2 p.1.1 / (p.1.1 * p.1.2) :=
  div_nonneg (modelRisk_nonneg 1 zero_le_one p.2.2.le _) (mul_nonneg (Nat.cast_nonneg _) p.2.2.le)

theorem sharpC_nonneg : 0 ≤ sharpC := Real.iInf_nonneg ratio_nonneg

/-- The infimum is a lower bound. -/
theorem sharpC_mul_le {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 0 < m) :
    sharpC * (m*δ) ≤ modelRisk 1 1 δ m := by
  have hp : (0:ℝ) < m * δ := by positivity
  rw [← le_div_iff₀ hp]
  exact ciInf_le (f := fun p : {p : ℕ × ℝ // 0 < p.1 ∧ 0 < p.2} =>
    modelRisk 1 1 p.1.2 p.1.1 / (p.1.1 * p.1.2)) ⟨0, forall_mem_range.2 ratio_nonneg⟩
    ⟨(m, δ), hm, hδ⟩

/-- Some grid comes close to the infimum. -/
theorem exists_near {ε : ℝ} (hε : 0 < ε) : ∃ (m : ℕ) (δ : ℝ), 0 < m ∧ 0 < δ ∧
    modelRisk 1 1 δ m ≤ (sharpC + ε) * (m*δ) := by
  have : Nonempty {p : ℕ × ℝ // 0 < p.1 ∧ 0 < p.2} := ⟨⟨(1, 1), one_pos, one_pos⟩⟩
  obtain ⟨⟨⟨m, δ⟩, hm, hδ⟩, h⟩ := exists_lt_of_ciInf_lt (show sharpC < sharpC + ε by linarith)
  have hm' : 0 < m := hm
  have hδ' : 0 < δ := hδ
  exact ⟨m, δ, hm, hδ, ((div_lt_iff₀ (by positivity)).1 h).le⟩

/-- Wider cells by a factor at most r cost at most r³ times as much. -/
theorem modelRisk_widen {δ δ' r : ℝ} (hδ' : 0 ≤ δ') (hr : 1 ≤ r) (h : δ' ≤ r*δ) (m : ℕ) :
    modelRisk 1 1 δ' m ≤ r^3 * modelRisk 1 1 δ m := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  rw [modelRisk, modelRisk, ← integral_const_mul]
  refine integral_mono (modelOpt_integrable _ _ _ _) ((modelOpt_integrable _ _ _ _).const_mul _)
    fun g => ?_
  change _ ≤ r^3 * opt (modelCost 1 1 δ g) m
  rw [← opt_smul _ (by positivity)]
  refine opt_mono fun i j hij _ => ?_
  have hd : (0:ℝ) ≤ (j:ℝ) - i := sub_nonneg.2 (Nat.cast_le.2 hij.le)
  have h1 : (((j:ℝ) - i) * δ')^3 ≤ (((j:ℝ) - i) * (r*δ))^3 := by gcongr
  have h2 : (0:ℝ) ≤ (∑ l ∈ Finset.Ico i j, g l)^2 / ((j:ℝ) - i) := by positivity
  have h3 : 1 ≤ r^3 := one_le_pow₀ hr
  have h4 := mul_le_mul_of_nonneg_right h3 h2
  unfold modelCost
  calc _ = (((j:ℝ) - i) * δ')^3 / 12 + 1 * ((∑ l ∈ Finset.Ico i j, g l)^2 / ((j:ℝ) - i)) := by
        ring
    _ ≤ (((j:ℝ) - i) * (r*δ))^3 / 12 +
        r^3 * ((∑ l ∈ Finset.Ico i j, g l)^2 / ((j:ℝ) - i)) := by linarith
    _ = _ := by ring

/-- The choice of the inner tolerance in Lemma 3. -/
theorem exists_tolerance {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ (1+e)^3 * (C+e) ≤ C + ε/2 := by
  have h : Tendsto (fun e : ℝ => (1+e)^3 * (C+e)) (𝓝[>] 0) (𝓝 C) :=
    (Continuous.tendsto' (by fun_prop) 0 C (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨e, h1, h2, h3⟩ := ((h.eventually_le_const (show C < C + ε/2 by linarith)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨e, h2, h3, h1⟩

/-- **One infimum is enough** (Lemma 3). -/
theorem modelRisk_near {ε : ℝ} (hε : 0 < ε) : ∃ δ₀ L : ℝ, 0 < δ₀ ∧ 0 < L ∧
    ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ →
      modelRisk 1 1 δ m ≤ (sharpC + ε) * (m*δ) := by
  obtain ⟨e, he, he1, hK⟩ := exists_tolerance hε sharpC
  obtain ⟨M, D, hM, hD, hA⟩ := exists_near he
  have hC := sharpC_nonneg
  set K := (1+e)^3 * (sharpC+e) with hKdef
  have hK0 : 0 ≤ K := by positivity
  set ρ := (2*(M*D))^3 / 12 + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨e*D, 2*ρ/ε, by positivity, by positivity, fun δ m hδ hδ0 hL => ?_⟩
  set q := ⌈D/δ⌉₊ with hq
  have hq0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have hq1 : D ≤ q*δ := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
  have hq2 : q*δ ≤ (1+e)*D := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ D/δ by positivity)
    have h' : (q:ℝ)*δ ≤ (D/δ+1)*δ := mul_le_mul_of_nonneg_right h.le hδ.le
    rw [add_mul, div_mul_cancel₀ _ hδ.ne'] at h'
    linarith
  have hB : modelRisk 1 1 δ (q*M) ≤ K * (M*D) := by
    calc _ ≤ modelRisk 1 1 (q*δ) M := modelRisk_refine hδ.le hq0 M
      _ ≤ (1+e)^3 * modelRisk 1 1 D M := modelRisk_widen (by positivity) (by linarith) hq2 M
      _ ≤ (1+e)^3 * ((sharpC+e) * (M*D)) := by gcongr
      _ = _ := by rw [hKdef]; ring
  set u := m / (q*M)
  set r := m % (q*M)
  have hqM : 0 < q*M := Nat.mul_pos hq0 hM
  have hm : u*(q*M) + r = m := Nat.div_add_mod' m (q*M)
  have hr : modelRisk 1 1 δ r ≤ ρ := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, modelRisk_zero]; exact hρ0.le
    · have h1 := modelRisk_one_step 1 1 δ h
      have h2 : (r:ℝ)*δ ≤ 2*(M*D) := by
        have h3 : (r:ℝ) ≤ q*M := by exact_mod_cast (Nat.mod_lt m hqM).le
        calc (r:ℝ)*δ ≤ (q*M)*δ := by gcongr
          _ = M*(q*δ) := by ring
          _ ≤ M*(2*D) := by
            refine mul_le_mul_of_nonneg_left (hq2.trans ?_) (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right (by linarith) hD.le
          _ = _ := by ring
      have h4 : ((r:ℝ)*δ)^3 ≤ (2*(M*D))^3 := by gcongr
      rw [hρ]; linarith
  have hu : (u:ℝ)*(M*D) ≤ m*δ := by
    have h1 : ((u*(q*M) : ℕ):ℝ) ≤ m := Nat.cast_le.2 (Nat.div_mul_le_self m (q*M))
    calc (u:ℝ)*(M*D) ≤ u*(M*(q*δ)) := by gcongr
      _ = ((u*(q*M) : ℕ):ℝ)*δ := by push_cast; ring
      _ ≤ _ := by gcongr
  have hmain : modelRisk 1 1 δ m ≤ K*(m*δ) + ρ := by
    calc modelRisk 1 1 δ m = modelRisk 1 1 δ (u*(q*M) + r) := by rw [hm]
      _ ≤ modelRisk 1 1 δ (u*(q*M)) + modelRisk 1 1 δ r :=
        modelRisk_add 1 1 hδ.le zero_le_one _ _
      _ ≤ u * modelRisk 1 1 δ (q*M) + ρ :=
        add_le_add (modelRisk_mul 1 1 hδ.le zero_le_one _ _) hr
      _ ≤ u * (K*(M*D)) + ρ := by gcongr
      _ = K*(u*(M*D)) + ρ := by ring
      _ ≤ _ := by gcongr
  have h5 : ρ ≤ ε/2*(m*δ) := by
    have := (div_le_iff₀ hε).1 hL
    linarith
  have h6 : K*(m*δ) ≤ (sharpC+ε/2)*(m*δ) := by gcongr
  linarith

/-! ### Scaling -/

/-- The factor that turns slope a and density b into the normalized problem. -/
theorem exists_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ b*t^3 = a^2 ∧ b*t = (a*b)^(2/3:ℝ) := by
  have hab : 0 < a*b := mul_pos ha hb
  have h3 : ((a*b)^(2/3:ℝ))^3 = (a*b)^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hab.le, ← Real.rpow_natCast]
    norm_num
  refine ⟨(a*b)^(2/3:ℝ) / b, by positivity, ?_, by field_simp⟩
  rw [div_pow, h3]
  field_simp

theorem modelRisk_scale {a b t : ℝ} (hb : 0 ≤ b) (h : b*t^3 = a^2) (δ : ℝ) (m : ℕ) :
    modelRisk a b δ m = b * modelRisk 1 1 (t*δ) m := by
  rw [modelRisk, modelRisk, ← integral_const_mul]
  congr 1
  ext g
  rw [← opt_smul _ hb]
  congr 1
  ext i j
  unfold modelCost
  rw [← h]
  ring

/-- **Every grid is above the constant** (Lemma 4(a)). -/
theorem modelRisk_ge {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) {m : ℕ} (hm : 0 < m) :
    sharpC * (a*b)^(2/3:ℝ) * (m*δ) ≤ modelRisk a b δ m := by
  rcases eq_or_ne (a*b) 0 with h | h
  · rw [h, Real.zero_rpow (by norm_num), mul_zero, zero_mul]
    exact modelRisk_nonneg a hb hδ.le m
  · obtain ⟨t, ht, h1, h2⟩ := exists_scale (ha.lt_of_ne' (left_ne_zero_of_mul h))
      (hb.lt_of_ne' (right_ne_zero_of_mul h))
    rw [modelRisk_scale hb h1, ← h2]
    have := mul_le_mul_of_nonneg_left (sharpC_mul_le (mul_pos ht hδ) hm) hb
    linarith

/-- Zero slope or zero density: the scaled risk is of order 1/q. -/
theorem modelRisk_degenerate {a b : ℝ} (hb : 0 ≤ b) (h : a*b = 0) {q : ℕ} (hq : 0 < q) :
    modelRisk a b (1/q) (q*q) / q ≤ (a^2/12 + b) / q := by
  have hq0 : (0:ℝ) < q := by positivity
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  gcongr
  rcases mul_eq_zero.1 h with rfl | rfl
  · simpa using modelRisk_one_step 0 b (1/q) (Nat.mul_pos hq hq)
  · have h1 := modelRisk_mul a 0 (show (0:ℝ) ≤ 1/q by positivity) le_rfl (q*q) 1
    have h2 := modelRisk_one_step a 0 (1/q) one_pos
    rw [mul_one] at h1
    calc _ ≤ ((q*q : ℕ):ℝ) * (a^2 * (((1:ℕ):ℝ)*(1/q))^3 / 12 + 0) := h1.trans (by gcongr)
      _ = a^2/12 / q := by push_cast; rw [add_zero]; field_simp
      _ ≤ a^2/12 := div_le_self (by positivity) hq1
      _ = _ := (add_zero _).symm

/-- **The limit for fine and long grids** (Lemma 4(b)). -/
theorem modelRisk_tendsto {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun q : ℕ => modelRisk a b (1/q) (q*q) / q) atTop
      (𝓝 (sharpC * (a*b)^(2/3:ℝ))) := by
  have hlow : ∀ᶠ q : ℕ in atTop, sharpC * (a*b)^(2/3:ℝ) ≤ modelRisk a b (1/q) (q*q) / q := by
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hq0 : (0:ℝ) < q := by positivity
    rw [le_div_iff₀ hq0]
    have h := modelRisk_ge ha hb (one_div_pos.2 hq0) (Nat.mul_pos hq hq)
    rwa [Nat.cast_mul, mul_assoc (q:ℝ), mul_one_div_cancel hq0.ne', mul_one] at h
  rcases eq_or_ne (a*b) 0 with h | h
  · rw [h, Real.zero_rpow (by norm_num), mul_zero] at hlow ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto
        (fun q : ℕ => (a^2/12 + b) / (q:ℝ)) atTop (𝓝 0)) hlow ?_
    filter_upwards [eventually_gt_atTop 0] with q hq using modelRisk_degenerate hb h hq
  · obtain ⟨t, ht, h1, h2⟩ := exists_scale (ha.lt_of_ne' (left_ne_zero_of_mul h))
      (hb.lt_of_ne' (right_ne_zero_of_mul h))
    refine tendsto_order.2 ⟨fun y hy => hlow.mono fun q hq => hy.trans_le hq, fun y hy => ?_⟩
    have hs : 0 < b*t := by rw [h2]; positivity
    set ε := (y - sharpC * (a*b)^(2/3:ℝ)) / (2*(b*t)) with hεdef
    have hε : 0 < ε := div_pos (sub_pos.2 hy) (by positivity)
    obtain ⟨δ₀, L, hδ₀, hL, hN⟩ := modelRisk_near hε
    have e1 : ∀ᶠ q : ℕ in atTop, t*(1/(q:ℝ)) ≤ δ₀ := by
      have : Tendsto (fun q : ℕ => t*(1/(q:ℝ))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul t
      exact this.eventually_le_const hδ₀
    have e2 : ∀ᶠ q : ℕ in atTop, L ≤ (q:ℝ)*t :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const ht).eventually_ge_atTop L
    filter_upwards [e1, e2, eventually_gt_atTop 0] with q h3 h4 hq
    have hq0 : (0:ℝ) < q := by positivity
    have h5 : ((q*q : ℕ):ℝ) * (t*(1/q)) = q*t := by push_cast; field_simp
    have h6 := hN (t*(1/q)) (q*q) (by positivity) h3 (by rwa [h5])
    rw [h5] at h6
    rw [div_lt_iff₀ hq0, modelRisk_scale hb h1]
    have h7 : ε*(b*t) = (y - sharpC*(b*t))/2 := by rw [hεdef, h2]; field_simp
    have h8 : (sharpC + ε)*(b*t) < y := by
      rw [← h2] at hy
      rw [add_mul, h7]; linarith
    calc _ ≤ b*((sharpC+ε)*(q*t)) := mul_le_mul_of_nonneg_left h6 hb
      _ = (sharpC+ε)*(b*t)*q := by ring
      _ < _ := mul_lt_mul_of_pos_right h8 hq0

end OracleCount.SharpRisk
