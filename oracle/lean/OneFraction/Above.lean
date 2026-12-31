import OneFraction.Core
import OneFraction.Flat
import PricedTree.Numbers
import Mathlib.Tactic

/-! # The usual rate above the critical price -/
open Real MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree SharpRisk Penalised TwoNormal PricedTree

variable {f g : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {η m M : ℝ}

theorem size_pos (s : Score) (hM : 0 < M) : 0 < size s M := by cases s <;> simp [size, hM]

/-- The error terms are small when all heights are close to the density. -/
theorem small_height {M ε : ℝ} (hε : 0 < ε) : ∃ a : ℝ, 0 < a ∧ heightError a M ≤ ε := by
  have h : Tendsto (fun a : ℝ => heightError a M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ => 288*max M (18/a)/a) atTop (𝓝 0) := by
      have h2 : Tendsto (fun a : ℝ => max M (18/a)) atTop (𝓝 (max M 0)) :=
        tendsto_const_nhds.max (tendsto_const_nhds.div_atTop tendsto_id)
      exact (h2.const_mul 288).div_atTop tendsto_id
    have h3 := (h1.sqrt).const_mul 6
    simpa [heightError] using h3
  obtain ⟨a, h1, h2⟩ := ((h.eventually_le_const hε).and (eventually_gt_atTop 0)).exists
  exact ⟨a, h2, h1⟩

theorem small_up {c v p : ℝ} (h : v*c < p) : ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1/8 ∧ (1+8*ω)*(1+ω)^3*c/(1-ω)*v < p := by
  have h1 : ContinuousAt (fun ω : ℝ => (1+8*ω)*(1+ω)^3*c/(1-ω)*v) 0 :=
    ((by fun_prop : ContinuousAt (fun ω : ℝ => (1+8*ω)*(1+ω)^3*c) 0).div (by fun_prop) (by norm_num)).mul
      continuousAt_const
  have h2 : (1+8*(0:ℝ))*(1+0)^3*c/(1-0)*v < p := by norm_num; linarith
  have h3 := (h1.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0:ℝ)) _).eventually_lt_const h2
  obtain ⟨ω, a, b, d⟩ := (h3.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1/8 by norm_num))).exists
  exact ⟨ω, b, d.le, a⟩

theorem density_pos (hf : H1Density f) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) : 0 < M := by
  by_contra h
  have h0 : ∫ x in (0:ℝ)..1, f x ≤ ∫ _ in (0:ℝ)..1, (0:ℝ) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun x hx => (hM x hx).trans (not_lt.1 h)
    by_contra hc
    have := hf.mass
    rw [intervalIntegral.integral_undef hc] at this; exact zero_ne_one this
  rw [hf.mass] at h0
  norm_num at h0

theorem above_likelihood (hf : H1Density f) (hm0 : 0 < m) (hs : Suits .likelihood m M f) (hF : Away F η) {price : ℝ}
    (hp : critical < price) : ∃ C : ℝ, ∀ w : ℕ → ℝ, Tendsto (fun n : ℕ => n*w n/log n) atTop atTop →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, ∀ fit : (Fin n → ℝ) → Bins, Fits .likelihood price (w n) (fun _ => one F) fit →
        ∫⁻ X, ENNReal.ofReal (histLoss f X (fit X)) ∂GeneralPilot.sampleLaw f n ≤ ENNReal.ofReal (C*(n:ℝ)^(-(2/3):ℝ)) := by
  have hprob' := hf.dens.prob
  have η0 := hF.pos
  have M0 := density_pos hf hs.1
  obtain ⟨v, v1, v2⟩ := _root_.exists_between hp
  have hv : Bounded v := (bounded_critical ⟨_, Grid.up_bounded⟩ v).2 v1.le
  obtain ⟨ω, hω0, hω, hωv⟩ := small_up (c := 1) (by rwa [mul_one] : v*1 < price)
  obtain ⟨κ, N₀, hκ, hN₀, hcut⟩ := cut_up (η := η*m/M) (δ := ω) (by positivity) hω0 (by linarith)
  set ε := min (ω*m/16) (κ*m/6)
  obtain ⟨a, ha, hθ⟩ := small_height (M := M) (show 0 < ε by positivity)
  set D := ext f
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  set S := slopeEnergy g
  have hS : 0 ≤ S := slopeEnergy_nonneg g
  have hDm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ D x := fun x hx => by simp only [D]; rw [ext_eq hx]; exact hs.2 rfl x hx
  have hDM : ∀ x ∈ Icc (0:ℝ) 1, D x ≤ M := fun x hx => by simp only [D]; rw [ext_eq hx]; exact hs.1 x hx
  have hω1 : 0 < 1-ω := by linarith
  set B := biasC m ω
  have B0 : 0 ≤ B := by simp only [B, biasC]; positivity
  have b (J : ℕ) : meanGain v J ≤ v-1 := (bounded_iff v).1 hv J
  refine rate_core .likelihood hf hm0 M0 hs hF ha (A := (1+8*ω)*(1+ω)^3*1/(1-ω)) (v := v) (P := v-1) (Q := B*S)
    (E := fun _ => payUp D F ω κ N₀) (ρ := fun n _ x c y => B*(n*-change (fun e => bias D e.1 e.2) x c y))
    (R := fun n _ => B*(n^(1/3:ℝ)*S)) (by positivity) hωv (by linarith [critical_bounds.1]) ((mean_nonneg v 0).trans (b 0))
    (.of_forall fun n J x y h0 h h1 => (best_mean hf.dens hm0 hDm hDM hF hcut h0 h h1 J).trans (b J))
    (fun n X => by positivity) (.of_forall fun n => ⟨integrable_const _, ?_⟩) ?_ ?_
  · rw [integral_const, probReal_univ, one_smul]; exact le_of_eq (by ring)
  · filter_upwards [scale_facts a] with n ⟨hn3, hL, hT, hLT, hT3, hsτ⟩ X t ht _
    have h := low_bias (τ := 1/(n:ℝ)^(1/3:ℝ)) hf.dens η0 (ht.balanced hF.one) one_pos
    change _ ≤ _*S at h
    rw [lowSum_smul, lowSum_smul]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans (le_of_eq ?_)) B0
    set T := (n:ℝ)^(1/3:ℝ)
    rw [← hT3]
    have : T ≠ 0 := by linarith
    field_simp
  · have hS2 : Tendsto (fun n : ℕ => 1/(n:ℝ)^(1/3:ℝ)*S*16^2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 1/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
      simpa using (h1.mul_const S).mul_const (16^2)
    have hlog : Tendsto (fun n : ℕ => a*log (n:ℝ)*(m/2)) atTop atTop :=
      ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha).atTop_mul_const (by positivity)
    filter_upwards [eventually_gt_atTop 0, hS2.eventually_le_const (show 0 < (ω*m)^2 by positivity), hlog.eventually_ge_atTop (N₀:ℝ)]
      with n hn hSn hNn X x y x0 xy y1 wxy a4 T0 T1 T2
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    obtain ⟨k1, k2, -⟩ := hF.halves xy
    obtain ⟨b1, -, b3, b4⟩ := good_cut (κ := κ) .likelihood hf.dens hm0 (fun z hz => hDm z ⟨x0.trans hz.1, hz.2.trans y1⟩) hF hω0 hω x0 xy y1 hn a4
      (by have := hθ.trans (min_le_left _ _); linarith) (by have := hθ.trans (min_le_right _ _); linarith) hSn T0 T1 T2
    have UM := (avg_range hf.dens.cont hDm hDM x0 k1 (k2.le.trans y1)).2
    refine (b1 M UM).trans (add_le_add_left (le_of_eq ?_) _)
    have hN : N₀ ≤ num X (Ico x y) := by
      have h1 : a*log n ≤ n*(y-x) := by rw [div_le_iff₀ hn'] at wxy; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ m/2 by positivity)
      exact_mod_cast hNn.trans (h2.trans b4)
    have e : payUp D F ω κ N₀ x y (num X (Ico x (cut F x y))) (num X (Ico (cut F x y) y)) = (1-ω)*cutSt D F X x y^2 := by
      simp only [payUp, upE, cutSt]
      rw [← num_split X k1 k2, ite_eq_left ⟨hN, b3⟩]
    rw [e]; simp only [size]; field_simp; rfl

theorem above_squares (hf : H1Density f) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hF : Away F η) {price : ℝ}
    (hp : critical*M < price) : ∃ C : ℝ, ∀ w : ℕ → ℝ, Tendsto (fun n : ℕ => n*w n/log n) atTop atTop →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, ∀ fit : (Fin n → ℝ) → Bins, Fits .squares price (w n) (fun _ => one F) fit →
        ∫⁻ X, ENNReal.ofReal (histLoss f X (fit X)) ∂GeneralPilot.sampleLaw f n ≤ ENNReal.ofReal (C*(n:ℝ)^(-(2/3):ℝ)) := by
  have hprob' := hf.dens.prob
  have η0 := hF.pos
  have M0 := density_pos hf hM
  obtain ⟨v, v1, v2⟩ := _root_.exists_between ((lt_div_iff₀ M0).2 hp)
  rw [lt_div_iff₀ M0] at v2
  have hv : Bounded v := (bounded_critical ⟨_, Grid.up_bounded⟩ v).2 v1.le
  have b (J : ℕ) : meanGain v J ≤ v-1 := (bounded_iff v).1 hv J
  have v0 : 0 ≤ v-1 := (mean_nonneg v 0).trans (b 0)
  obtain ⟨ω, hω0, hω, hωv⟩ : ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧ (1+ω)*((1+ω)*M*v) < price := by
    have h1 : ContinuousAt (fun ω : ℝ => (1+ω)*((1+ω)*M*v)) 0 := by fun_prop
    have h3 := (h1.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0:ℝ)) _).eventually_lt_const
      (show (1+(0:ℝ))*((1+0)*M*v) < price by linarith)
    obtain ⟨ω, a, b, d⟩ := (h3.and (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨ω, b, d.le, a⟩
  obtain ⟨θ, D₀, hθ0, -, hcut⟩ := flat_up M0 hω0 hω η0
  obtain ⟨a, ha, hθ⟩ := small_height (M := M) hθ0
  set D := ext f
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  set S := slopeEnergy g
  have hS : 0 ≤ S := slopeEnergy_nonneg g
  have hDM : ∀ x ∈ Icc (0:ℝ) 1, D x ≤ M := fun x hx => by simp only [D]; rw [ext_eq hx]; exact hM x hx
  have l0 : 0 < log (1/(1-η)) := log_pos (by rw [lt_div_iff₀ (by linarith [hF.lt_one])]; linarith)
  set Λ := 1/log (1/(1-η))
  have hΛ : 0 < Λ := by positivity
  let Jn : ℕ → ℕ := fun n => ⌊Λ*log n⌋₊
  have sw := swing_nonneg g 0 1
  refine rate_core .squares hf one_pos M0 ⟨hM, fun h => nomatch h⟩ hF ha (A := 1+ω) (v := (1+ω)*M*v) (P := (1+ω)*M*(v-1))
    (Q := (1+1/ω)*(2*(Λ*3*swing g 0 1) + S)) (E := payFlat D F θ D₀) (ρ := fun n X x c y => (1+1/ω)*extra D F X x c y)
    (R := fun n X => (1+1/ω)*lowSum (1/(n:ℝ)^(1/3:ℝ)) (extra D F X) (whole F (Jn n) 0 1) 0 1) (by positivity) hωv
    (by nlinarith [critical_bounds.1]) (by positivity)
    (.of_forall fun n J x y h0 h h1 => (flat_mean hf.dens hF hDM M0 hω0 hcut h0 h h1 J).trans
      (mul_le_mul_of_nonneg_left (b J) (by positivity)))
    (fun n X => mul_nonneg (by positivity) (lowSum_nonneg (extra_nonneg hF X) _ _ _ _)) ?_ ?_ ?_
  · filter_upwards [scale_facts a] with n ⟨hn3, hL, hT, hLT, hT3, hsτ⟩
    obtain ⟨h1, h2⟩ := extra_total (n := n) hf.dens hF (by omega) (1/(n:ℝ)^(1/3:ℝ)) (Jn n)
    refine ⟨h1.const_mul _, ?_⟩
    rw [integral_const_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
    set T := (n:ℝ)^(1/3:ℝ)
    have hj : (Jn n:ℝ) ≤ Λ*(3*T) := (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left hLT hΛ.le)
    have e : (n:ℝ)*((1/T)^2*slopeEnergy g) = T*S := by
      rw [← hT3]; have : T ≠ 0 := by linarith
      field_simp; rfl
    rw [e]
    have := mul_le_mul_of_nonneg_right hj sw
    linarith
  · have hlog : Tendsto (fun n : ℕ => a*log (n:ℝ)) atTop atTop :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
    filter_upwards [hlog.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hl hn X t ht hw
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [lowSum_smul]
    refine mul_le_mul_of_nonneg_left (lowSum_whole (extra_nonneg hF X) ht (Nat.le_floor ?_)) (by positivity)
    have h1 := depth_wide hF ht one_pos hw
    rw [sub_zero, mul_one] at h1
    have h2 : 1/(n:ℝ) ≤ (1-η)^depth t := (div_le_div_of_nonneg_right hl hn'.le).trans h1
    have h3 := log_le_log (by positivity) h2
    rw [log_pow, one_div, log_inv] at h3
    have h4 : log (1/(1-η)) = -log (1-η) := by rw [one_div, log_inv]
    have h5 : (depth t:ℝ)*log (1/(1-η)) ≤ log n := by rw [h4]; linarith
    calc (depth t:ℝ) ≤ log n/log (1/(1-η)) := (le_div_iff₀ l0).2 h5
      _ = _ := by simp only [Λ]; ring
  · have hlog : Tendsto (fun n : ℕ => a*log (n:ℝ)) atTop atTop :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
    filter_upwards [hlog.eventually_ge_atTop D₀, eventually_gt_atTop 0] with n hl hn X x y x0 xy y1 wxy _ T0 T1 _
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    obtain ⟨k1, -⟩ := hF.halves xy
    refine flat_cut hf.dens hF hω0 hn x0 xy y1 ?_ (T0.trans (mul_le_mul_of_nonneg_right hθ (sub_pos.2 xy).le))
      (T1.trans (mul_le_mul_of_nonneg_right hθ (sub_pos.2 k1).le))
    rw [div_le_iff₀ hn'] at wxy; linarith

/-- **The usual rate above the critical price.** Every bin has one prescribed cut, at the share F l r
of its width. The price per bin is above `critical` for likelihood and above `critical` times an upper
bound of the density for least squares. Then the best tree, and the best pruning of a fully grown tree,
have mean loss at most C n^(-2/3), if n w_n / log n → ∞ and n^(1/3) w_n → 0. For likelihood the density
is at least m > 0. For least squares it may have zeros. -/
theorem above (s : Score) (hf : H1Density f) (hm0 : 0 < m) (hs : Suits s m M f) (hF : Away F η) {price : ℝ}
    (hp : critical*size s M < price) :
    ∃ C : ℝ, ∀ w : ℕ → ℝ, Tendsto (fun n : ℕ => n*w n/log n) atTop atTop →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, ∀ fit : (Fin n → ℝ) → Bins, Fits s price (w n) (fun _ => one F) fit →
        ∫⁻ X, ENNReal.ofReal (histLoss f X (fit X)) ∂GeneralPilot.sampleLaw f n ≤ ENNReal.ofReal (C*(n:ℝ)^(-(2/3):ℝ)) := by
  cases s with
  | squares => exact above_squares hf hs.1 hF hp
  | likelihood => exact above_likelihood hf hm0 hs hF (by simpa [size] using hp)
end OracleCount.OneFraction
