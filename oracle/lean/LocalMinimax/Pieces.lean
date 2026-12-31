import Mathlib

/-! # Equal pieces on which f and its slope hardly change

`pieces`: for continuous f > 0 and D on [0,1] some of M equal pieces have relative changes of f and D of at
most ε, and the sum of (f|D|)^(2/3)/M over these pieces is at least 1-ε times the integral. -/

open Set MeasureTheory
noncomputable section
namespace OracleCount.LocalMinimax

variable {f D ψ : ℝ → ℝ}

theorem mesh_osc (hψ : ContinuousOn ψ (Icc 0 1)) {e : ℝ} (he : 0 < e) :
    ∃ d > 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x - y| < d → |ψ x - ψ y| ≤ e := by
  have h := isCompact_Icc.uniformContinuousOn_of_continuous hψ
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuousOn_iff.mp h e he
  exact ⟨d, hd, fun x hx y hy hxy => (h x hx y hy hxy).le⟩

theorem piece_mem {M : ℕ} (hM : 0 < M) (m : Fin M) {x : ℝ}
    (hx : x ∈ Icc ((m:ℝ)/M) (((m:ℝ)+1)/M)) : x ∈ Icc (0:ℝ) 1 := by
  have h1 : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have h2 : ((m:ℕ):ℝ) + 1 ≤ M := by exact_mod_cast m.2
  exact ⟨le_trans (by positivity) hx.1, hx.2.trans ((div_le_one h1).mpr h2)⟩

/-- A left Riemann sum for a function with small oscillation. -/
theorem riemann {M : ℕ} (hM : 0 < M) (hψ : ContinuousOn ψ (Icc 0 1)) {e : ℝ}
    (h : ∀ m : Fin M, ∀ x ∈ Icc ((m:ℝ)/M) (((m:ℝ)+1)/M), |ψ x - ψ (m/M)| ≤ e) :
    ∫ x in (0:ℝ)..1, ψ x ≤ ∑ m : Fin M, (ψ (m/M) + e)/M := by
  have h1 : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hle (m : ℕ) : (m:ℝ)/M ≤ ((m+1:ℕ):ℝ)/M := by gcongr; simp
  have hi (m : ℕ) (hm : m < M) : IntervalIntegrable ψ volume ((m:ℝ)/M) (((m+1:ℕ):ℝ)/M) := by
    refine (hψ.mono fun x hx => ?_).intervalIntegrable
    rw [uIcc_of_le (hle m)] at hx
    push_cast at hx
    exact piece_mem hM ⟨m, hm⟩ hx
  have hs := intervalIntegral.sum_integral_adjacent_intervals (f := ψ) (μ := volume)
    (a := fun m : ℕ => (m:ℝ)/M) (n := M) hi
  simp only [Nat.cast_zero, zero_div, div_self h1.ne'] at hs
  rw [← hs, ← Fin.sum_univ_eq_sum_range (fun m : ℕ => ∫ x in ((m:ℝ)/M)..(((m+1:ℕ):ℝ)/M), ψ x)]
  refine Finset.sum_le_sum fun m _ => ?_
  refine (intervalIntegral.integral_mono_on (g := fun _ => ψ (m/M) + e) (hle m) (hi m m.2) (by simp)
    fun x hx => ?_).trans_eq ?_
  · push_cast at hx
    linarith [(abs_le.mp (h m x hx)).2]
  · simp; field_simp; ring

theorem pieces (hf : ContinuousOn f (Icc 0 1)) (hD : ContinuousOn D (Icc 0 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hJ : 0 < ∫ x in (0:ℝ)..1, (f x * |D x|)^(2/3:ℝ))
    {ε : ℝ} (hε : 0 < ε) : ∃ (M : ℕ) (G : Finset (Fin M)), 0 < M ∧
      (∀ m ∈ G, D (m/M) ≠ 0 ∧ ∀ x ∈ Icc ((m:ℝ)/M) (((m:ℝ)+1)/M),
        |f x - f (m/M)| ≤ ε * f (m/M) ∧ |D x - D (m/M)| ≤ ε * |D (m/M)|) ∧
      (1-ε) * ∫ x in (0:ℝ)..1, (f x * |D x|)^(2/3:ℝ) ≤
        ∑ m ∈ G, (f (m/M) * |D (m/M)|)^(2/3:ℝ) / M := by
  set J := ∫ x in (0:ℝ)..1, (f x * |D x|)^(2/3:ℝ) with hJdef
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf
  obtain ⟨x₁, hx₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf
  have hlo := hpos x₀ hx₀
  have hhi := hpos x₁ hx₁
  have hψ : ContinuousOn (fun x => (f x * |D x|)^(2/3:ℝ)) (Icc 0 1) :=
    (hf.mul hD.abs).rpow_const fun x _ => .inr (by norm_num)
  -- the threshold for the slope
  obtain ⟨τ, hτ, hτ2⟩ : ∃ τ > 0, (f x₁ * τ)^(2/3:ℝ) ≤ ε*J/2 := by
    have hc : Continuous fun t : ℝ => (f x₁ * t)^(2/3:ℝ) :=
      (continuous_const.mul continuous_id).rpow_const fun _ => .inr (by norm_num)
    have h0 : (f x₁ * 0)^(2/3:ℝ) < ε*J/2 := by
      rw [mul_zero, Real.zero_rpow (by norm_num)]; positivity
    obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp (hc.continuousAt.eventually_lt_const h0)
    refine ⟨d/2, by positivity, (h ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  obtain ⟨d1, hd1, o1⟩ := mesh_osc hf (mul_pos hε hlo)
  obtain ⟨d2, hd2, o2⟩ := mesh_osc hD (mul_pos hε hτ)
  obtain ⟨d3, hd3, o3⟩ := mesh_osc hψ (e := ε*J/2) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hd1 (lt_min hd2 hd3))
  let M := k+1
  have hM : 0 < M := k.succ_pos
  have hM0 : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hstep : 1/(M:ℝ) < min d1 (min d2 d3) := by simpa [M] using hk
  have hp (m : Fin M) : (m:ℝ)/M ∈ Icc ((m:ℝ)/M) (((m:ℝ)+1)/M) := ⟨le_rfl, by gcongr; linarith⟩
  have hp' (m : Fin M) := piece_mem hM m (hp m)
  have hd (m : Fin M) (x : ℝ) (hx : x ∈ Icc ((m:ℝ)/M) (((m:ℝ)+1)/M)) :
      |x - m/M| < min d1 (min d2 d3) := by
    rw [abs_of_nonneg (by linarith [hx.1])]
    have := hx.2; rw [add_div] at this; linarith
  let G : Finset (Fin M) := Finset.univ.filter fun m => τ ≤ |D (m/M)|
  refine ⟨M, G, hM, fun m hm => ?_, ?_⟩
  · have hm' : τ ≤ |D (m/M)| := (Finset.mem_filter.mp hm).2
    refine ⟨abs_pos.mp (hτ.trans_le hm'), fun x hx => ⟨?_, ?_⟩⟩
    · refine (o1 x (piece_mem hM m hx) _ (hp' m) ((hd m x hx).trans_le (min_le_left _ _))).trans ?_
      exact mul_le_mul_of_nonneg_left (hmin (hp' m)) hε.le
    · refine (o2 x (piece_mem hM m hx) _ (hp' m) ((hd m x hx).trans_le
        ((min_le_right _ _).trans (min_le_left _ _)))).trans ?_
      exact mul_le_mul_of_nonneg_left hm' hε.le
  · have h1 := riemann hM hψ (e := ε*J/2) fun m x hx =>
      o3 x (piece_mem hM m hx) _ (hp' m) ((hd m x hx).trans_le
        ((min_le_right _ _).trans (min_le_right _ _)))
    beta_reduce at h1
    have h2 : ∑ m : Fin M, ((f (m/M) * |D (m/M)|)^(2/3:ℝ) + ε*J/2)/M ≤
        ∑ m ∈ G, (f (m/M) * |D (m/M)|)^(2/3:ℝ) / M + ε*J := by
      have h3 : ∑ m ∈ G, (f (m/M) * |D (m/M)|)^(2/3:ℝ) / M =
          ∑ m : Fin M, if τ ≤ |D (m/M)| then (f (m/M) * |D (m/M)|)^(2/3:ℝ) / M else 0 :=
        Finset.sum_filter _ _
      have h4 : ε*J = ∑ _m : Fin M, ε*J/M := by simp; field_simp
      conv_rhs => rw [h3, h4, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      split_ifs with h
      · rw [← add_div]; gcongr; linarith [mul_pos hε hJ]
      · rw [zero_add]
        gcongr
        have : (f (m/M) * |D (m/M)|)^(2/3:ℝ) ≤ (f x₁ * τ)^(2/3:ℝ) := by
          refine Real.rpow_le_rpow (mul_nonneg (hpos _ (hp' m)).le (abs_nonneg _)) ?_ (by norm_num)
          exact mul_le_mul (hmax (hp' m)) (not_le.mp h).le (abs_nonneg _) hhi.le
        linarith
    have h5 := h1.trans h2
    rw [← hJdef] at h5
    linarith

end OracleCount.LocalMinimax
