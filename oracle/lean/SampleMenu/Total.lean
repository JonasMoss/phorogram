module

public import SampleMenu.PhaseTotal

/-! # The errors of all good blocks -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g r : ℝ → ℝ} {c l : ℝ} {G : ℕ → ℕ}

/-- The sizes of the grid, for large n. -/
structure Sizes (c l : ℝ) (G T n : ℕ) : Prop where
  two : 2 ≤ n
  G_pos : 0 < G
  lo : l/2 * cb n ≤ G
  up : (G:ℝ) ≤ (l+1) * cb n
  N_le : (blocks T n:ℝ) * T ≤ 2 * cb n
  gap : 10*(1/(c*G)) ≤ 1/blocks T n

theorem sizes (hc : 0 < c) (hl : 0 < l) (hG : Tendsto (fun n : ℕ => (G n:ℝ) / cb n) atTop (𝓝 l)) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀, ∀ᶠ n in atTop, Sizes c l (G n) T n := by
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge (40/(c*l))
  refine ⟨T₀+1, Nat.succ_pos _, fun T hT => ?_⟩
  have hT' : 0 < T := by omega
  have hTr : (0:ℝ) < T := by exact_mod_cast hT'
  have hTl : 40/(c*l) ≤ T := hT₀.trans (by exact_mod_cast (by omega : T₀ ≤ T))
  have h1 := (blocks_ratio T).mul_const (T:ℝ)
  rw [one_div_mul_cancel hTr.ne'] at h1
  filter_upwards [eventually_ge_atTop 2, hG.eventually_const_le (half_lt_self hl),
    hG.eventually_le_const (lt_add_one l), h1.eventually_le_const one_lt_two] with n h2 h3 h4 h5
  have hn : 0 < n := by omega
  have hcb := cb_pos hn
  rw [le_div_iff₀ hcb] at h3
  rw [div_le_iff₀ hcb] at h4
  have h6 : (blocks T n:ℝ) * T ≤ 2 * cb n := by
    rw [div_mul_eq_mul_div] at h5
    exact (div_le_iff₀ hcb).1 h5
  have hGr : (0:ℝ) < G n := lt_of_lt_of_le (by positivity) h3
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT' hn
  refine ⟨h2, by exact_mod_cast hGr, h3, h4, h6, ?_⟩
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hN, one_mul]
  rw [div_le_iff₀ (by positivity)] at hTl
  have h7 : (blocks T n:ℝ) * 40 ≤ 2 * cb n * (c*l) :=
    (mul_le_mul_of_nonneg_left hTl hN.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h6 (by positivity))
  have h8 := mul_le_mul_of_nonneg_left h3 hc.le
  linarith

/-- The counts of the shortest cells grow. -/
theorem count_atTop (hl : 0 < l) (hG : Tendsto (fun n : ℕ => (G n:ℝ) / cb n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n:ℝ) / G n) atTop atTop := by
  have h1 := (hG.inv₀ hl.ne').pos_mul_atTop (inv_pos.2 hl) ((tendsto_pow_atTop two_ne_zero).comp
    cb_atTop)
  refine h1.congr' ?_
  filter_upwards [cb_eventually] with n hc
  simp only [Function.comp]
  rw [inv_div]
  conv_rhs => rw [← cb_cube n]
  field_simp

/-- n w² is of order n^(1/3). -/
theorem Sizes.scale {T n : ℕ} {G : ℕ} (h : Sizes c l G T n) (hc : 0 < c) (hl : 0 < l) :
    1/(c*G) ≤ 2/(c*l)/cb n := by
  have hn : 0 < n := by have := h.two; omega
  have hcb := cb_pos hn
  have hG : (0:ℝ) < G := by exact_mod_cast h.G_pos
  have h1 := mul_le_mul_of_nonneg_left h.lo hc.le
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem Sizes.sq {T n : ℕ} {G : ℕ} (h : Sizes c l G T n) (hc : 0 < c) (hl : 0 < l) :
    n * (1/(c*G))^2 ≤ (2/(c*l))^2 * cb n := by
  have hn : 0 < n := by have := h.two; omega
  have hcb := cb_pos hn
  have hG : (0:ℝ) < G := by exact_mod_cast h.G_pos
  calc n * (1/(c*G))^2 ≤ n * (2/(c*l)/cb n)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h.scale hc hl) 2) n.cast_nonneg
    _ = (2/(c*l))^2 * cb n := by rw [← cb_cube n]; field_simp

theorem Sizes.cube {T n : ℕ} {G : ℕ} (h : Sizes c l G T n) (hc : 0 < c) (hl : 0 < l) :
    n * (1/(c*G))^3 ≤ (2/(c*l))^3 := by
  have hn : 0 < n := by have := h.two; omega
  have hcb := cb_pos hn
  have hG : (0:ℝ) < G := by exact_mod_cast h.G_pos
  calc n * (1/(c*G))^3 ≤ n * (2/(c*l)/cb n)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h.scale hc hl) 3) n.cast_nonneg
    _ = (2/(c*l))^3 := by rw [← cb_cube n]; field_simp

theorem phase_total (hD : Dens f g) (hr : Placement r c) (hc : 0 < c) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / cb n) atTop (𝓝 l)) {ε₁ ε : ℝ} (hε₁ : 0 < ε₁)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) : ∃ K T₀ : ℕ, 0 < K ∧ 0 < T₀ ∧ ∀ T ≥ T₀, ∀ R : ℝ, 0 < R →
    ∃ ϑ > 0, ∀ᶠ n in atTop, ∃ Φ : ℕ → (Fin n → ℝ) → ℝ, (∀ J X, 0 ≤ Φ J X) ∧
      (∀ J, Integrable (Φ J) (iidLaw (densLaw f) n)) ∧
      ∑ J ∈ goodN f r R ϑ G T K n, ∫ X, Φ J X ∂iidLaw (densLaw f) n ≤ ε₁ * cb n ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ J ∈ goodN f r R ϑ G T K n, ∀ s p, Placement s c →
        Mesh p (G n) → (∀ i ≤ G n, prim s (p i) = i / G n) →
        J ∉ farSet r s (1/(4*K)/G n) (blocks T n) →
        GoodBlock f X p (G n) (blocks T n) ε (cells r c G T n) (blockD r (blocks T n) (G n))
          (blockMean f r c G T K n 0) (fun J => Φ J X) J := by
  obtain ⟨M, hM, hone⟩ := phase_one (G := G) hD hr hc
  obtain ⟨T₁, hT₁, hsize⟩ := sizes hc hl hG
  have hS := supBd_pos g
  set S := supBd g
  have hM0 : 0 < M := by linarith
  let e := ε₁/8
  have he : 0 < e := by positivity
  let κ := e/(3*(l+3))
  have hκ : 0 < κ := by positivity
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (24*M*(l+3)/(ε^2*κ*e))
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge (16/ε)
  let K := K₁ + K₂ + 1
  have hK : 0 < K := Nat.succ_pos _
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hKa : 24*M/(ε^2*κ*K) * (l+3) ≤ e := by
    have h1 : 24*M*(l+3)/(ε^2*κ*e) ≤ K := hK₁.trans (by exact_mod_cast (by omega : K₁ ≤ K))
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hKb : 16/(K:ℝ) ≤ ε := by
    have h1 : 16/ε ≤ K := hK₂.trans (by exact_mod_cast (by omega : K₂ ≤ K))
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ hK']; linarith
  let Cp : ℝ := S*(l+1) + (2/(c*l))^2*S
  have hCp : 0 < Cp := by positivity
  let τ : ℝ := e/(((K:ℝ)+1)*(64*S*Cp + 4*M*(l+3)))
  have hτ : 0 < τ := by positivity
  have hτe : ((K:ℝ)+1)*(64*S*Cp + 4*M*(l+3))*τ = e := by simp only [τ]; field_simp
  obtain ⟨T₂, hT₂⟩ := exists_nat_ge (2*((K+1)*((2+4*M)/τ))/e)
  refine ⟨K, T₁ + T₂, hK, by omega, fun T hT R hR => ?_⟩
  have hT0 : 0 < T := by omega
  have hTr : (0:ℝ) < T := by exact_mod_cast hT0
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT0
  have hTe : 2*((K+1)*((2+4*M)/τ)) ≤ e * T := by
    rw [div_le_iff₀ he] at hT₂
    refine hT₂.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : T₂ ≤ T)) he.le
  let q : ℝ := 12*T*(R*T + 1)*(l+3)
  have hq : 0 < q := by positivity
  let ϑ : ℝ := min 1 (e/q)
  have hϑ : 0 < ϑ := lt_min one_pos (by positivity)
  have hϑ1 : ϑ ≤ 1 := min_le_left _ _
  have hϑe : 12*T*ϑ*(R*T + ϑ)*(l+3) ≤ e := by
    have h1 : ϑ * q ≤ e := (le_div_iff₀ hq).1 (min_le_right _ _)
    refine le_trans ?_ h1
    calc 12*T*ϑ*(R*T + ϑ)*(l+3) ≤ 12*T*ϑ*(R*T + 1)*(l+3) := by gcongr
      _ = _ := by simp only [q]; ring
  let σ : ℝ := e/(2*(K+1)*(l+3))
  have hσ : 0 < σ := by positivity
  let ε' : ℝ := e/(4*(K+1))
  have hε' : 0 < ε' := by positivity
  refine ⟨ϑ, hϑ, ?_⟩
  have hsz := hsize T (by omega)
  have hav : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (K+1),
      (∑ J ∈ goodN f r R ϑ G T K n, |blockMean f r c G T K n j J - blockMean f r c G T K n 0 J|)
        / blocks T n < ε' := (Finset.eventually_all _).2 fun j hj =>
    (phases_avg hD hr hc hT0 hK hG hl hϑ.le (hsz.mono fun n h => h.gap)
      (Finset.mem_range_succ_iff.1 hj)).eventually_lt_const hε'
  have hcnt := (count_atTop hl hG).atTop_div_const hR
  have hw0 : Tendsto (fun n => 1/(c*G n)) atTop (𝓝 0) :=
    ((crit_atTop hl hG).const_mul_atTop hc).const_div_atTop 1
  have hw1 := (hw0.const_mul 4).const_mul S
  rw [mul_zero, mul_zero] at hw1
  have hbig : Tendsto (fun y : ℝ => √(M/√y)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_sqrt_atTop.const_div_atTop M)
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rwa [Real.sqrt_zero] at h2
  obtain ⟨Y, hY⟩ := (hbig.eventually_le_const hσ).exists_forall_of_atTop
  filter_upwards [hsz, hav, hcnt.eventually_ge_atTop (max Y (max 1 K)),
    hw1.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n sz h2 h3 h4
  have hn : 0 < n := by have := sz.two; omega
  have hcb := cb_pos hn
  have hN := blocks_pos hT0 hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have hGr : (0:ℝ) < G n := by exact_mod_cast sz.G_pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set D := goodN f r R ϑ G T K n with hDd
  have hDN : D ⊆ Finset.range (blocks T n) := goodSet_sub
  -- cells of a good block
  have hdJ (J : ℕ) (hJ : J ∈ D) : max Y (max 1 K) ≤ n * blockD r (blocks T n) (G n) J := by
    classical
    have h5 := (Finset.mem_filter.1 hJ).2.2.1
    have hρ := hc.trans_le (rho_ge hr hc hN (Finset.mem_range.1 (hDN hJ)))
    refine h3.trans ?_
    rw [blockD, div_div, mul_one_div]
    gcongr
  have hex (J : ℕ) : ∃ Φ : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Φ X) ∧
      Integrable Φ (iidLaw (densLaw f) n) ∧ (J ∈ D → ∫ X, Φ X ∂iidLaw (densLaw f) n ≤
        phaseBound f g M n ((J:ℝ)/blocks T n)
        (blockD r (blocks T n) (G n) J) K (cells r c G T n J) ε (blockMean f r c G T K n 0 J) κ
        (3*(cells r c G T n J+1)*(4*T*ϑ*(R*T + ϑ))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ s p, Placement s c → Mesh p (G n) →
        (∀ i ≤ G n, prim s (p i) = i / G n) → J ∉ farSet r s (1/(4*K)/G n) (blocks T n) →
        GoodBlock f X p (G n) (blocks T n) ε (cells r c G T n) (blockD r (blocks T n) (G n))
          (blockMean f r c G T K n 0) (fun _ => Φ X) J) := by
    by_cases hJ : J ∈ D
    · obtain ⟨Φ, a1, a2, a3, a4⟩ := hone n K T R ϑ ε κ J sz.two hK hT0 sz.G_pos hϑ.le hε hε1 hKb
        hκ sz.gap (((le_max_left _ _).trans (le_max_right _ _)).trans (hdJ J hJ)) h4 hJ
      exact ⟨Φ, a1, a2, fun _ => ⟨a3, a4⟩⟩
    · exact ⟨fun _ => 0, fun _ => le_rfl, integrable_zero _ _ _, fun h => absurd h hJ⟩
  choose Φ hΦ0 hΦi hΦ using hex
  refine ⟨Φ, hΦ0, hΦi, ?_, ?_⟩
  swap
  · refine ae_all_iff.2 fun J => ?_
    by_cases hJ : J ∈ D
    · filter_upwards [(hΦ J hJ).2] with X hX _ s p a1 a2 a3 a4
      have := hX s p a1 a2 a3 a4
      exact ⟨this.pos, this.le, this.left, this.right_le, this.le_right, this.upper, this.lower⟩
    · exact ae_of_all _ fun X h => absurd h hJ
  -- the sum of the means
  let m (J : ℕ) : ℕ := cells r c G T n J
  let Q : ℝ := (K+1)*(2*σ + 4*M*τ) + 3*κ/2 + 24*M/(ε^2*κ*K) + 12*T*ϑ*(R*T + ϑ)
  have hb : ∀ J ∈ D, ∫ X, Φ J X ∂iidLaw (densLaw f) n ≤
      64*S*τ * ∑ j ∈ Finset.range (K+1), blockMean f r c G T K n j J +
      2 * ∑ j ∈ Finset.range (K+1), |blockMean f r c G T K n j J - blockMean f r c G T K n 0 J| +
      (K+1)*((2+4*M)/τ) + Q * (m J+1) := fun J hJ => by
    have h5 := hdJ J hJ
    have hnd1 : 1 ≤ n * blockD r (blocks T n) (G n) J :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans h5
    refine (hΦ J hJ).1.trans ((phaseBound_le hM hK hτ hε hκ (by linarith)
      (hY _ ((le_max_left _ _).trans h5)) (one_div_le_one_div_of_le hK'
        (((le_max_right _ _).trans (le_max_right _ _)).trans h5)) fun j hj =>
      (phase_bdd hD hr hc hT0 hK hϑ.le sz.G_pos rfl hn sz.gap hJ hj).1).trans_eq ?_)
    change 64*S*τ * ∑ j ∈ Finset.range (K+1), blockMean f r c G T K n j J +
      2 * ∑ j ∈ Finset.range (K+1), |blockMean f r c G T K n j J - blockMean f r c G T K n 0 J| +
      (K+1)*((2+4*M)/τ) + ((K+1)*(2*σ + 4*M*τ) + 3*κ/2 + 24*M/(ε^2*κ*K)) * (m J+1) +
      3*(m J+1)*(4*T*ϑ*(R*T + ϑ)) = _
    simp only [Q]
    ring
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum (a := 2), ← Finset.mul_sum (a := Q), Finset.sum_const, nsmul_eq_mul,
    Finset.sum_comm,
    Finset.sum_comm (s := D) (t := Finset.range (K+1))]
  have hNc : (blocks T n:ℝ) ≤ 2 * cb n := le_trans (le_mul_of_one_le_right hN'.le hT1) sz.N_le
  have f1 : ∑ j ∈ Finset.range (K+1), ∑ J ∈ D, blockMean f r c G T K n j J ≤
      (K+1) * (Cp * cb n) := by
    refine (Finset.sum_le_card_nsmul _ _ (Cp * cb n) fun j hj => ?_).trans_eq ?_
    · refine (sum_means hD hr hc hK sz.G_pos hN hn rfl sz.gap hDN
        (Finset.mem_range_succ_iff.1 hj)).trans ?_
      have a1 := mul_le_mul_of_nonneg_left sz.up hS.le
      have a2 := mul_le_mul_of_nonneg_right (sz.sq hc hl) hS.le
      simp only [Cp]
      linarith
    · rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have f2 : ∑ j ∈ Finset.range (K+1), ∑ J ∈ D,
      |blockMean f r c G T K n j J - blockMean f r c G T K n 0 J| ≤
      (K+1) * (ε' * (2 * cb n)) := by
    refine (Finset.sum_le_card_nsmul _ _ (ε' * (2 * cb n)) fun j hj => ?_).trans_eq ?_
    · exact ((div_le_iff₀ hN').1 (h2 j hj).le).trans (mul_le_mul_of_nonneg_left hNc hε'.le)
    · rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have f3 : (D.card:ℝ) ≤ blocks T n := by
    have := Finset.card_le_card hDN
    rw [Finset.card_range] at this
    exact_mod_cast this
  have f4 : ∑ J ∈ D, ((m J:ℝ)+1) ≤ (l+3) * cb n := by
    have a1 : ∑ J ∈ D, (m J:ℝ) ≤ G n :=
      (Finset.sum_le_sum fun J hJ => (block_fit hr hc sz.G_pos hN (Finset.mem_range.1 (hDN hJ))
        rfl sz.gap).2.2.2.2.2).trans (sum_rho hr hc hN hDN (G n))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith [sz.up]
  have hQ : 0 ≤ Q := by positivity
  have g1 : 64*S*τ * ((K+1) * (Cp * cb n)) + (K+1)*(4*M*τ) * ((l+3) * cb n) = e * cb n := by
    rw [← hτe]; ring
  have g2 : 2 * ((K+1) * (ε' * (2 * cb n))) = e * cb n := by
    simp only [ε']; field_simp; ring
  have g3 : (blocks T n:ℝ) * ((K+1)*((2+4*M)/τ)) ≤ e * cb n := by
    have a1 := mul_le_mul_of_nonneg_left hTe hN'.le
    have a2 := mul_le_mul_of_nonneg_left sz.N_le he.le
    linarith
  have g4 : (K+1)*(2*σ) * ((l+3) * cb n) = e * cb n := by simp only [σ]; field_simp
  have g5 : 3*κ/2 * ((l+3) * cb n) = e/2 * cb n := by simp only [κ]; field_simp
  have g6 := mul_le_mul_of_nonneg_right hKa hcb.le
  have g7 := mul_le_mul_of_nonneg_right hϑe hcb.le
  have k1 := mul_le_mul_of_nonneg_left f1 (by positivity : 0 ≤ 64*S*τ)
  have k3 := mul_le_mul_of_nonneg_right f3 (by positivity : 0 ≤ ((K:ℝ)+1)*((2+4*M)/τ))
  have k4 := mul_le_mul_of_nonneg_left f4 hQ
  have e8 : ε₁ * cb n = 8 * (e * cb n) := by simp only [e]; ring
  have e9 : 0 ≤ e * cb n := by positivity
  rw [e8]
  simp only [Q] at k4 ⊢
  linarith

end OracleCount.SampleMenu
