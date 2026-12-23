module

public import SampleMenu.Good
public import SampleMenu.BlockMean
public import SampleMenu.Compare

/-! # The windows of the good blocks

Block J has the lattice spacing d = 1/(G ρ), where ρ is the mean of r, and a window of
m = ⌊(1/N - 2 w)/d⌋ - 2 cells. `phases_avg`: on average over the good blocks, the mean cost of the
window does not depend on the phase, in the limit. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g r : ℝ → ℝ} {c l x R ϑ θ w : ℝ} {T K : ℕ} {G : ℕ → ℕ}

/-- The lattice spacing of the block J. -/
def blockD (r : ℝ → ℝ) (N G J : ℕ) : ℝ := 1 / (G * blockRho r N J)

/-- The number of cells of the window in the block J. -/
def blockM (r : ℝ → ℝ) (w : ℝ) (N G J : ℕ) : ℕ := ⌊(1/N - 2*w)/blockD r N G J⌋₊ - 2

section one
variable {N G J : ℕ} (hr : Placement r c) (hc : 0 < c) (hG : 0 < G) (hN : 0 < N) (hJ : J < N)
include hr hc hN hJ

theorem rho_ge : c ≤ blockRho r N J := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h := hr.sub_ge (x := (J:ℝ)/N) (y := ((J:ℝ)+1)/N) (by positivity) (by gcongr; linarith)
    ((div_le_one hN').2 (by exact_mod_cast hJ))
  rw [← sub_div, add_sub_cancel_left] at h
  have := mul_le_mul_of_nonneg_left h hN'.le
  rw [blockRho]
  refine le_trans (le_of_eq ?_) this
  field_simp

include hG in
theorem block_fit (hw : w = 1/(c*G)) (h10 : 10*w ≤ 1/N) :
    0 < blockD r N G J ∧ blockD r N G J ≤ w ∧ 0 < blockM r w N G J ∧
      FitBlock N w (blockM r w N G) (blockD r N G) J ∧
      ((blockM r w N G J:ℝ)+2) * blockD r N G J ≤ 1/N ∧
      (blockM r w N G J:ℝ) ≤ G/N * blockRho r N J := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hρ := rho_ge hr hc hN hJ
  have hρ0 : 0 < blockRho r N J := hc.trans_le hρ
  have hd : 0 < blockD r N G J := by unfold blockD; positivity
  have hdw : blockD r N G J ≤ w := by
    rw [hw, blockD, mul_comm c]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hρ hG'.le)
  have e : (blockM r w N G J:ℝ) ≤ 1/N/blockD r N G J → (blockM r w N G J:ℝ) ≤
      G/N * blockRho r N J := fun h => h.trans_eq (by rw [blockD]; field_simp)
  set d := blockD r N G J with hdd
  have ha : 8 ≤ (1/N - 2*w)/d := by rw [le_div_iff₀ hd]; linarith
  have h1 := Nat.floor_le (show 0 ≤ (1/N - 2*w)/d by linarith)
  have h2 := Nat.lt_floor_add_one ((1/N - 2*w)/d)
  have h3 : 8 ≤ ⌊(1/N - 2*w)/d⌋₊ := Nat.le_floor (by exact_mod_cast ha)
  have h4 : ((blockM r w N G J : ℕ):ℝ) + 2 = ⌊(1/N - 2*w)/d⌋₊ := by
    have : blockM r w N G J + 2 = ⌊(1/N - 2*w)/d⌋₊ := by rw [blockM, ← hdd]; omega
    exact_mod_cast this
  have h5 : ((blockM r w N G J : ℕ):ℝ) + 2 ≤ (1/N - 2*w)/d := h4.trans_le h1
  have h6 : (1/N - 2*w)/d < ((blockM r w N G J : ℕ):ℝ) + 3 := by linarith
  have hw0 : 0 < w := by linarith
  have h5' := (le_div_iff₀ hd).1 h5
  rw [div_lt_iff₀ hd] at h6
  refine ⟨hd, hdw, by rw [blockM, ← hdd]; omega, ⟨h5', ?_⟩, by linarith, e ?_⟩
  · linarith
  · rw [le_div_iff₀ hd]; linarith

end one

/-! ### Uniform bounds -/

/-- The mean cost of a window where f is nearly linear. -/
theorem mean_lin (hD : Dens f g) {n m : ℕ} (hn : 0 < n) {q : ℕ → ℝ} (hq : Win q m) (hm : 0 < m)
    {β α e h : ℝ} (hlen : q m - q 0 ≤ h) (hl : ∀ y ∈ Icc (q 0) (q m), |f y - (α + β*y)| ≤ e) :
    ∫ X, opt (meshCost f X q) m ∂iidLaw (densLaw f) n ≤
      n * (β^2 * h^3/12 + linErr β e h) + supBd g := by
  have := hD.prob
  have hlt := hq.lt 0 m hm le_rfl
  have hw := sub_pos.2 hlt
  have hh : 0 ≤ h := hw.le.trans hlen
  have he : 0 ≤ e := (abs_nonneg _).trans (hl (q 0) ⟨le_rfl, hlt.le⟩)
  obtain ⟨i1, h2⟩ := charge_mean hD hn hq.nonneg hlt hq.le_one
  refine (integral_mono (meshOpt_integrable hD hn hq) ((integrable_const
    (n * SharpRisk.bias f (q 0) (q m))).add i1) fun X => ?_).trans ?_
  · refine (opt_le_one _ hm).trans_eq ?_
    rw [meshCost_split hD.cont X hlt]; rfl
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) i1, integral_const, probReal_univ, one_smul]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg) h2
    have h3 := (abs_le.1 (bias_near hD.cont hlt hl)).2
    have h4 : (q m - q 0) * (2*|β| * (q m - q 0)*(2*e) + (2*e)^2) ≤ linErr β e h := by
      unfold linErr; gcongr
    have h5 : β^2 * (q m - q 0)^3/12 ≤ β^2 * h^3/12 := by gcongr
    linarith

theorem block_len (hT : 0 < T) {n : ℕ} (hn : 0 < n) : 1/(blocks T n:ℝ) ≤ T/cb n := by
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
  rw [div_le_div_iff₀ hN (cb_pos hn), one_mul, mul_comm]
  exact blocks_mul_ge hT n

theorem linErr_bound (hT : 0 < T) {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : |β| ≤ R) (hϑ : 0 ≤ ϑ) :
    n * linErr β (ϑ/cb n) (1/blocks T n) ≤ 4*T*ϑ*(R*T + ϑ) := by
  have hc := cb_pos hn
  have h1 := block_len hT hn
  have h0 : 0 ≤ 1/(blocks T n:ℝ) := by positivity
  have hR : 0 ≤ R := (abs_nonneg _).trans hβ
  calc n * linErr β (ϑ/cb n) (1/blocks T n) ≤
      n * (T/cb n * (2*R * (T/cb n) * (2*(ϑ/cb n)) + (2*(ϑ/cb n))^2)) := by
        unfold linErr; gcongr
    _ = _ := by rw [← cb_cube n]; field_simp; ring

theorem cube_bound (hT : 0 < T) {n : ℕ} (hn : 0 < n) : n * (1/(blocks T n:ℝ))^3 ≤ T^3 := by
  have hc := cb_pos hn
  have h1 := block_len hT hn
  calc n * (1/(blocks T n:ℝ))^3 ≤ n * (T/cb n)^3 := by gcongr
    _ = _ := by rw [← cb_cube n]; field_simp

/-- The mean cost of a phase in a good block is bounded. -/
theorem phase_bdd (hD : Dens f g) (hr : Placement r c) (hc : 0 < c) (hT : 0 < T) (hK : 0 < K)
    (hϑ : 0 ≤ ϑ) {n G : ℕ} (hG : 0 < G) (hw : w = 1/(c*G)) (hn : 0 < n)
    (h10 : 10*w ≤ 1/blocks T n) {J j : ℕ}
    (hJ : J ∈ goodSet f r R (ϑ/cb n) θ (blocks T n) G) (hj : j ≤ K) :
    0 ≤ phaseMean f n ((J:ℝ)/blocks T n) (blockD r (blocks T n) G J) K
        (blockM r w (blocks T n) G J) j ∧
    phaseMean f n ((J:ℝ)/blocks T n) (blockD r (blocks T n) G J) K
        (blockM r w (blocks T n) G J) j ≤
      R^2*T^3 + 4*T*ϑ*(R*T + ϑ) + supBd g := by
  have hN := blocks_pos hT hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  classical
  obtain ⟨hJ1, -, -, α, β, hβ, hl⟩ := Finset.mem_filter.1 hJ
  have hJ2 := Finset.mem_range.1 hJ1
  obtain ⟨hd, -, hm, -, hh, -⟩ := block_fit hr hc hG hN hJ2 hw h10
  have hu1 : (J:ℝ)/blocks T n + 1/blocks T n ≤ 1 := by
    rw [← add_div]; exact (div_le_one hN').2 (by exact_mod_cast hJ2)
  obtain ⟨w1, w2, w3⟩ := phase_win (show 0 ≤ (J:ℝ)/blocks T n by positivity) hu1 hd hK hh hj
  refine ⟨integral_nonneg fun X => meshOpt_nonneg f X w1, ?_⟩
  have h1 := mean_lin hD hn w1 hm (β := β) (α := α) (e := ϑ/cb n) (h := 1/blocks T n)
    (by linarith) fun y hy => hl y ⟨w2.trans hy.1, by linarith [hy.2]⟩
  refine h1.trans (add_le_add ?_ le_rfl)
  rw [mul_add]
  refine add_le_add ?_ (linErr_bound hT hn hβ hϑ)
  have h2 : β^2 ≤ R^2 := by rw [← sq_abs]; gcongr
  have h3 := cube_bound hT hn
  have h4 : 0 ≤ n * (1/(blocks T n:ℝ))^3 := by positivity
  calc n * (β^2 * (1/(blocks T n:ℝ))^3/12) = β^2 * (n * (1/(blocks T n:ℝ))^3)/12 := by ring
    _ ≤ R^2 * T^3/12 := by gcongr
    _ ≤ R^2 * T^3 := by
      have : 0 ≤ R^2 * (T:ℝ)^3 := by positivity
      linarith

/-! ### The limit at one point -/

section point
variable (hD : Dens f g) (hT : 0 < T) (hG : Tendsto (fun n : ℕ => (G n:ℝ) / cb n) atTop (𝓝 l))
  (hl : 0 < l) (hx : x ∈ Ico (0:ℝ) 1) (hd : HasDerivAt (prim r) (r x) x) (hr : 0 < r x)
include hT hG hl hx hd hr

theorem d_tendsto : Tendsto (fun n => cb n * blockD r (blocks T n) (G n) (idx (blocks T n) x))
    atTop (𝓝 (1/(l * r x))) := by
  have h1 := ((hG.inv₀ hl.ne').mul ((rho_tendsto hT hx hd).inv₀ hr.ne'))
  have e : l⁻¹ * (r x)⁻¹ = 1/(l * r x) := by rw [one_div, mul_inv]
  rw [e] at h1
  refine h1.congr fun n => ?_
  rw [blockD, inv_div, one_div, mul_inv, div_eq_mul_inv]; ring

include hD in
theorem phase_limit (hdf : HasDerivAt f (g x) x) (j K : ℕ) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n => phaseMean f n ((idx (blocks T n) x:ℝ)/blocks T n)
      (blockD r (blocks T n) (G n) (idx (blocks T n) x)) K m j) atTop
      (𝓝 (modelRisk |g x| (f x) (1/(l * r x)) m)) := by
  have hδ : 0 < 1/(l * r x) := by positivity
  have h1 := d_tendsto hT hG hl hx hd hr
  have hpos : ∀ᶠ n in atTop, 0 < blockD r (blocks T n) (G n) (idx (blocks T n) x) := by
    filter_upwards [h1.eventually_const_lt hδ, cb_eventually] with n h2 h3
    exact (mul_pos_iff_of_pos_left h3).1 h2
  have hcube : Tendsto (fun n : ℕ => (n:ℝ) *
      blockD r (blocks T n) (G n) (idx (blocks T n) x) ^ 3) atTop (𝓝 ((1/(l * r x))^3)) := by
    refine (h1.pow 3).congr fun n => ?_
    rw [mul_pow, cb_cube]
  have hw := width_tendsto hpos hcube
  let C : ℝ := (l+1)*T*(r x + 1)
  have hC : 0 ≤ C := by positivity
  let z (n : ℕ) : ℝ := (idx (blocks T n) x:ℝ)/blocks T n +
    j/K * blockD r (blocks T n) (G n) (idx (blocks T n) x)
  have hz : Tendsto z atTop (𝓝 x) := by
    simpa using (idx_left hT hx).add (hw.const_mul ((j:ℝ)/K))
  have hjK : 0 ≤ (j:ℝ)/K := by positivity
  have hb : NearBlock x (C + j/K + m) m z
      fun n => blockD r (blocks T n) (G n) (idx (blocks T n) x) := by
    refine ⟨by positivity, hpos, ?_, ?_, ?_⟩
    · filter_upwards [hpos] with n h2
      have : 0 ≤ (idx (blocks T n) x:ℝ)/blocks T n := by positivity
      have := mul_nonneg hjK h2.le
      simp only [z]; linarith
    · have h2 := hz.add (hw.const_mul (m:ℝ))
      rw [mul_zero, add_zero] at h2
      exact h2.eventually_le_const hx.2
    · filter_upwards [hpos, ratio_le hT hG, (rho_tendsto hT hx hd).eventually_lt_const
        (lt_add_one (r x)), (rho_tendsto hT hx hd).eventually_const_lt hr,
        eventually_gt_atTop 0, (tendsto_atTop_mono' _ (Eventually.of_forall fun n => le_rfl)
          (crit_atTop hl hG)).eventually_gt_atTop 0] with n h2 h3 h4 h5 hn hGn y hy
      have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
      have hi := idx_spec (blocks_pos hT hn) hx
      rw [add_div] at hi
      have h6 : 1/(blocks T n:ℝ) ≤
          C * blockD r (blocks T n) (G n) (idx (blocks T n) x) := by
        have h7 : (G n:ℝ)/blocks T n * blockRho r (blocks T n) (idx (blocks T n) x) ≤ C := by
          simp only [C]; gcongr
        have e : 1/(blocks T n:ℝ) = (G n:ℝ)/blocks T n *
            blockRho r (blocks T n) (idx (blocks T n) x) *
            blockD r (blocks T n) (G n) (idx (blocks T n) x) := by
          rw [blockD]; field_simp
        rw [e]; exact mul_le_mul_of_nonneg_right h7 h2.le
      have h8 := mul_nonneg hjK h2.le
      have h9 : 0 ≤ (m:ℝ) * blockD r (blocks T n) (G n) (idx (blocks T n) x) := by positivity
      have h10 : 0 ≤ C * blockD r (blocks T n) (G n) (idx (blocks T n) x) := by positivity
      have h11 := hy.1
      have h12 := hy.2
      simp only [z, pt] at h11 h12
      rw [abs_le]
      constructor <;> linarith [hi.2.1, hi.2.2]
  exact hb.risk hD hm hδ hdf hcube

end point

/-- **The means of two phases agree on average.** -/
theorem phases_avg (hD : Dens f g) (hr : Placement r c) (hc : 0 < c) (hT : 0 < T) (hK : 0 < K)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / cb n) atTop (𝓝 l)) (hl : 0 < l) (hϑ : 0 ≤ ϑ)
    (h10 : ∀ᶠ n in atTop, 10*(1/(c*G n)) ≤ 1/blocks T n) {j : ℕ} (hj : j ≤ K) :
    Tendsto (fun n => (∑ J ∈ goodSet f r R (ϑ/cb n) θ (blocks T n) (G n),
      |phaseMean f n ((J:ℝ)/blocks T n) (blockD r (blocks T n) (G n) J) K
          (blockM r (1/(c*G n)) (blocks T n) (G n) J) j -
        phaseMean f n ((J:ℝ)/blocks T n) (blockD r (blocks T n) (G n) J) K
          (blockM r (1/(c*G n)) (blocks T n) (G n) J) 0|)/blocks T n) atTop (𝓝 0) := by
  have hG0 : ∀ᶠ n in atTop, 0 < G n := by
    filter_upwards [(crit_atTop hl hG).eventually_gt_atTop 0] with n h
    exact_mod_cast h
  have hbn : ∀ᶠ n in atTop, 0 < blocks T n := (eventually_gt_atTop 0).mono fun n => blocks_pos hT
  have h := avg_tendsto (φ := fun _ => 0) (C := R^2*T^3 + 4*T*ϑ*(R*T + ϑ) + supBd g) hbn
    (fun n => goodSet_sub (f := f) (r := r) (R := R) (e := ϑ/cb n) (θ := θ) (N := blocks T n)
      (G := G n)) (F := fun n J => |phaseMean f n ((J:ℝ)/blocks T n)
        (blockD r (blocks T n) (G n) J) K (blockM r (1/(c*G n)) (blocks T n) (G n) J) j -
        phaseMean f n ((J:ℝ)/blocks T n) (blockD r (blocks T n) (G n) J) K
          (blockM r (1/(c*G n)) (blocks T n) (G n) J) 0|) ?_ ?_
  · simpa using h
  · filter_upwards [hG0, h10, eventually_gt_atTop 0] with n h1 h2 hn J hJ
    have a := phase_bdd hD hr hc hT hK hϑ h1 rfl hn h2 hJ hj
    have b := phase_bdd hD hr hc hT hK hϑ h1 rfl hn h2 hJ (Nat.zero_le K)
    rw [abs_abs, abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · have hdr : ∀ᵐ x ∂unitVol, HasDerivAt (prim r) (r x) x := by
      unfold unitVol
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae hr.int.ae_hasDerivAt_integral] with x hx h1
      have hx' : x ∈ uIcc (0:ℝ) 1 := by
        rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx
      exact h1 hx' 0 left_mem_uIcc
    filter_upwards [ae_hasDeriv hD, hdr, hr.low] with x h1 h2 h3
    have hr0 : 0 < r x := hc.trans_le h3
    refine ⟨h1.1, ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_gt ((l+1)*T*(r x + 1))
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h4 : ∀ m ∈ Finset.range M, ∀ᶠ n in atTop, 0 < m →
        |phaseMean f n ((idx (blocks T n) x:ℝ)/blocks T n)
          (blockD r (blocks T n) (G n) (idx (blocks T n) x)) K m j -
          phaseMean f n ((idx (blocks T n) x:ℝ)/blocks T n)
          (blockD r (blocks T n) (G n) (idx (blocks T n) x)) K m 0| < ε := fun m _ => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Eventually.of_forall fun _ h => absurd h (lt_irrefl _)
      have h5 := (phase_limit hD hT hG hl h1.1 h2 hr0 h1.2.1 j K hm).sub
        (phase_limit hD hT hG hl h1.1 h2 hr0 h1.2.1 0 K hm)
      rw [sub_self] at h5
      filter_upwards [(Metric.tendsto_nhds.1 h5) ε hε] with n h6 _
      rwa [Real.dist_eq, sub_zero] at h6
    filter_upwards [(Finset.eventually_all _).2 h4, hG0, h10, eventually_gt_atTop 0,
      ratio_le hT hG, (rho_tendsto hT h1.1 h2).eventually_lt_const (lt_add_one (r x)),
      (rho_tendsto hT h1.1 h2).eventually_const_lt hr0] with n h5 h6 h7 hn h8 h9 h9'
    classical
    have hN := blocks_pos hT hn
    have hi := (idx_spec hN h1.1).1
    obtain ⟨-, -, hm, -, -, hm2⟩ := block_fit hr hc h6 hN hi rfl h7
    rw [avg_at hN goodSet_sub _ h1.1, Real.dist_eq, sub_zero]
    split_ifs with h10'
    · rw [abs_abs]
      refine h5 _ (Finset.mem_range.2 ?_) hm
      have h11 : (G n:ℝ)/blocks T n * blockRho r (blocks T n) (idx (blocks T n) x) ≤
          (l+1)*T*(r x + 1) := by gcongr
      exact_mod_cast (hm2.trans h11).trans_lt hM
    · rwa [abs_zero]

end OracleCount.SampleMenu
