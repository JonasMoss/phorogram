import Greedy.BlockSum

/-!
# The total cost of the mesh

The mesh can be chosen so that the costs of all its blocks, with the rounding errors, sum to at most the
best constant plus θ, in units of n^(1/3) (`mesh_choice`).
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval Topology
noncomputable section
namespace GreedyBlock

theorem meshMean_nonneg {A : ℝ} (hA : 0 < A) (g : ℝ → ℝ) (n N m : ℕ) {d ε : ℝ} (hd : 0 ≤ d) (hε : 0 < ε) (J : ℕ) :
    0 ≤ meshMean A g n N m d ε J := by
  have h1 : 0 ≤ ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x^2 :=
    intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)) fun x _ => sq_nonneg _
  have h2 : 0 ≤ ∫ x in (0:ℝ)..1, g x^2 := intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  unfold meshMean; positivity

theorem meshCost_nonneg {A : ℝ} (hA : 0 < A) (f g : ℝ → ℝ) (n N m : ℕ) {d ε : ℝ} (hd : 0 ≤ d) (hε : 0 < ε) (J : ℕ) :
    0 ≤ meshCost A f g n N m d ε J := by
  have h1 : 0 ≤ ∫ X, SharpRisk.blockOpt f X N m J ∂iidLaw (densLaw f) n :=
    integral_nonneg fun X => SharpRisk.blockOpt_nonneg f X N m J
  have := meshMean_nonneg hA g n N m hd hε J
  unfold meshCost; positivity

/-- The sum of the rounding errors. -/
theorem meshMean_sum {A : ℝ} (hA : 0 < A) {f g : ℝ → ℝ} (hD : Dens f g) {n N m T₀ : ℕ} {d₀ ε T : ℝ} (hN : 0 < N)
    (hT₀ : 0 < T₀) (hd : 0 < d₀) (hε : 0 < ε) (hT : 0 < T) (hT3 : T^3 = n) (n1 : T ≤ N*T₀) (n2 : (N:ℝ) ≤ 2*T) :
    ∑ J ∈ Finset.range N, meshMean A g n N m (d₀/T) ε J ≤
      T*((8*m*(∫ x in (-1:ℝ)..1, g x^2)*T₀ + 64*m^2*(m+1)/ε*A*(2+∫ x in (0:ℝ)..1, g x^2))*d₀ +
        (64*m^2*(m+1)/ε*A + 8*m^2*(1+1/ε))/T^2) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT' : (0:ℝ) < T₀ := by exact_mod_cast hT₀
  have hn' : (0:ℝ) < n := by rw [← hT3]; positivity
  set G := ∫ x in (0:ℝ)..1, g x^2 with hG
  set E := ∫ x in (-1:ℝ)..1, g x^2 with hE
  have hG0 : 0 ≤ G := intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
  have e1 : ∑ J ∈ Finset.range N, meshMean A g n N m (d₀/T) ε J =
      4*m*n*(d₀/T)/N*(∑ J ∈ Finset.range N, ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x^2) +
      N^2*(16*m^2*(m+1)/ε*A*((2+G)*(d₀/T)+1/n) + 2*m^2*(1+1/ε)/n) := by
    unfold meshMean
    rw [← hG, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp; ring
  have h1 : 4*m*n*(d₀/T)/N*(∑ J ∈ Finset.range N, ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x^2) ≤ T*(8*m*E*T₀*d₀) := by
    have h2 : (T:ℝ)/N ≤ T₀ := by rw [div_le_iff₀ hN']; linarith
    calc _ ≤ 4*m*n*(d₀/T)/N*(2*E) := mul_le_mul_of_nonneg_left (SharpRisk.window_sum hD hN) (by positivity)
      _ = T*(8*m*E*d₀)*(T/N) := by rw [← hT3]; field_simp; ring
      _ ≤ T*(8*m*E*d₀)*T₀ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have h2 : (N:ℝ)^2*(16*m^2*(m+1)/ε*A*((2+G)*(d₀/T)+1/n) + 2*m^2*(1+1/ε)/n) ≤
      (2*T)^2*(16*m^2*(m+1)/ε*A*((2+G)*(d₀/T)+1/n) + 2*m^2*(1+1/ε)/n) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN'.le n2 2) (by positivity)
  rw [e1]
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← hT3]; field_simp; ring

/-- **Choice of the mesh.** -/
theorem mesh_choice {A : ℝ} (hA : 0 < A) {f g : ℝ → ℝ} (hD : Dens f g) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (d₀ ε : ℝ) (T₀ m : ℕ), Mesh d₀ ε T₀ m ∧ ∀ᶠ n : ℕ in atTop,
      ∑ J ∈ Finset.range (SharpRisk.blocks T₀ n), meshCost A f g n (SharpRisk.blocks T₀ n) m (d₀/(n:ℝ)^(1/3:ℝ)) ε J ≤
        (n:ℝ)^(1/3:ℝ)*(SharpRisk.sharpC*(∫ x in (0:ℝ)..1, (f x*|g x|)^(2/3:ℝ)) + θ) := by
  set S := SharpRisk.sharpC*(∫ x in (0:ℝ)..1, (f x*|g x|)^(2/3:ℝ)) with hS
  obtain ⟨q, h1, hq⟩ := (((SharpRisk.mesh_limit hD).eventually_lt_const
    (lt_add_of_pos_right _ (by positivity : 0 < θ/4))).and (eventually_gt_atTop 0)).exists
  rw [← hS] at h1
  have hm : 0 < q*q := Nat.mul_pos hq hq
  have hm' : (0:ℝ) < ((q*q:ℕ):ℝ) := by exact_mod_cast hm
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨ε, e1, e2, e3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/3 ∧ (1+ε)*(1+3*ε)*(S+θ/4) ≤ S+θ/2 := by
    have h : Tendsto (fun ε : ℝ => (1+ε)*(1+3*ε)*(S+θ/4)) (𝓝[>] 0) (𝓝 (S+θ/4)) := by
      have : Continuous fun ε : ℝ => (1+ε)*(1+3*ε)*(S+θ/4) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h1, h2, h3⟩ := ((h.eventually_le_const (by linarith : S+θ/4 < S+θ/2)).and ((eventually_mem_nhdsWithin).and
      ((eventually_le_nhds (by norm_num : (0:ℝ) < 1/3)).filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨ε, h2, h3, h1⟩
  set m := q*q with hmq
  set k1 := 8*m*(∫ x in (-1:ℝ)..1, g x^2)*q + 64*(m:ℝ)^2*(m+1)/ε*A*(2+∫ x in (0:ℝ)..1, g x^2) with hk1
  set k2 := 64*(m:ℝ)^2*(m+1)/ε*A + 8*m^2*(1+1/ε) with hk2
  obtain ⟨d₀, d1, d2, d3⟩ : ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ ε*q/(2*m) ∧ k1*d₀ ≤ θ/4 := by
    have h : Tendsto (fun d : ℝ => k1*d) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun d : ℝ => k1*d := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨d, h1, h2, h3⟩ := ((h.eventually_le_const (by positivity : 0 < θ/4)).and ((eventually_mem_nhdsWithin).and
      ((eventually_le_nhds (by positivity : (0:ℝ) < ε*q/(2*m))).filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨d, h2, h3, h1⟩
  refine ⟨d₀, ε, q, m, ⟨d1, hq, hm, e1, e2, d2⟩, ?_⟩
  have hTT := SharpRisk.cbrt_tendsto
  have h2 : Tendsto (fun n : ℕ => k2/((n:ℝ)^(1/3:ℝ))^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hTT)
  filter_upwards [(SharpRisk.blockSum_tendsto hD hq hq).eventually_lt_const h1, eventually_gt_atTop 0,
    h2.eventually_le_const (by positivity : 0 < θ/4), (SharpRisk.blocks_mul_tendsto hq).eventually_le_const
      (by norm_num : (1:ℝ) < 2)] with n h3 hn h4 h5
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hn' _
  rw [Real.rpow_neg hn'.le, ← hT, ← div_eq_mul_inv, div_le_iff₀ hT0] at h5
  have hN := SharpRisk.blocks_pos hq hn
  have n2 : (SharpRisk.blocks q n:ℝ) ≤ 2*T := by
    refine le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) ?_) h5
    exact_mod_cast hq
  have h6 := meshMean_sum hA (m := m) hD hN hq d1 e1 hT0 cube_root (SharpRisk.blocks_mul_ge hq n) n2
  rw [← hk1, ← hk2] at h6
  unfold meshCost
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [div_lt_iff₀ hT0] at h3
  have h7 := mul_le_mul_of_nonneg_left h3.le (by positivity : 0 ≤ (1+ε)*(1+3*ε))
  have h8 := mul_le_mul_of_nonneg_left e3 hT0.le
  have h9 := mul_le_mul_of_nonneg_left (add_le_add d3 h4) hT0.le
  linarith

end GreedyBlock
