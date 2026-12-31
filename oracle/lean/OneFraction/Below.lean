import OneFraction.Gap
import OneFraction.Above
import OneFraction.Flat
import Mathlib.Tactic

/-! # Failure below the critical price -/
open Real MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree SharpRisk Penalised TwoNormal PricedTree

variable {f g : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {η m M τ : ℝ} {n : ℕ}

theorem small_low {c v p : ℝ} (h : p < v*c) : ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1/16 ∧ p < (1-8*ω)*(1-ω)^3*c*v := by
  have h1 : ContinuousAt (fun ω : ℝ => (1-8*ω)*(1-ω)^3*c*v) 0 := by fun_prop
  have h2 : p < (1-8*(0:ℝ))*(1-0)^3*c*v := by norm_num; linarith
  have h3 := (h1.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0:ℝ)) _).eventually_const_lt h2
  obtain ⟨ω, a, b, d⟩ := (h3.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1/16 by norm_num))).exists
  exact ⟨ω, b, d.le, a⟩

theorem lower_height (s : Score) {p v z : ℝ} (hv : 0 < v) (hz : 0 < z) (h : p < v*size s z) :
    ∃ c, 0 < c ∧ c < z ∧ p < v*size s c := by
  cases s with
  | likelihood => exact ⟨z/2, by positivity, by linarith, h⟩
  | squares =>
    simp only [size] at h ⊢
    obtain ⟨c, h1, h2⟩ := _root_.exists_between (max_lt hz ((div_lt_iff₀' hv).2 h))
    exact ⟨c, (le_max_left _ _).trans_lt h1, h2, (div_lt_iff₀' hv).1 ((le_max_right _ _).trans_lt h1)⟩

theorem near_interval (hf : Continuous f) {x₀ c : ℝ} (hx : x₀ ∈ Icc (0:ℝ) 1) (h : c < f x₀) :
    ∃ x₁ x₂, 0 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ ≤ 1 ∧ ∀ x ∈ Icc x₁ x₂, c ≤ f x := by
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (hf.continuousAt.eventually_const_lt h)
  refine ⟨max 0 (x₀-δ/2), min 1 (x₀+δ/2), le_max_left _ _, ?_, min_le_left _ _, fun x hx => (h1 ?_).le⟩
  · exact max_lt (lt_min one_pos (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  · have := (le_max_right _ _).trans hx.1
    have := hx.2.trans (min_le_right _ _)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- A cut never lowers the score. -/
theorem change_nonneg (s : Score) (X : Fin n → ℝ) (hF : Away F η) {x y : ℝ} (hxy : x < y) :
    0 ≤ change (part s X) x (cut F x y) y := by
  have hu : (CutTree.node (F x y) leaf leaf).Uses (one F) x y := ⟨rfl, trivial, trivial⟩
  have hb := hu.balanced hF.one
  have h := (part_gain (X := X) (m := 1) s hF.pos hb hxy).1
  rw [sum_bins hF.pos hb hxy] at h
  simp only [nodeSum, add_zero] at h
  change part s X (x,y) ≤ part s X (x,y) + change (part s X) x (cut F x y) y at h
  linarith

theorem total_num (X : Fin n → ℝ) (hF : Away F η) (c : ℝ) (k : ℕ) {l r : ℝ} (hlr : l < r) :
    total F τ (fun x y => c*num X (Ico x y)) k l r = c*num X (Ico l r) := by
  induction k generalizing l r with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2, -⟩ := hF.halves hlr
    unfold total; split_ifs
    · rfl
    · rw [ih h1, ih h2, num_split X h1 h2]; push_cast; ring

theorem num_le (X : Fin n → ℝ) (S : Set ℝ) : num X S ≤ n := by
  unfold num; exact (Finset.card_le_univ _).trans_eq (by simp)

theorem payLow_le {κ x₁ x₂ p : ℝ} (hp : 0 < p)
    (hq : ∀ l r, x₁ ≤ l → l < r → r ≤ x₂ → p ≤ share f F l r ∧ share f F l r ≤ 1-p) (l r : ℝ) (a b : ℕ) :
    payLow f F κ x₁ x₂ l r a b ≤ κ^2/p^2*(a+b:ℕ) := by
  unfold payLow
  split_ifs with h
  · obtain ⟨q1, q2⟩ := hq l r h.1.1 h.1.2.1 h.1.2.2
    set q := share f F l r
    rcases Nat.eq_zero_or_pos (a+b) with h0 | h0
    · rw [h0]; simp [st]
    have N0 : (0:ℝ) < (a+b:ℕ) := by exact_mod_cast h0
    set N : ℝ := ((a+b:ℕ):ℝ)
    have qq : p^2 ≤ q*(1-q) := by nlinarith
    have pp : 0 < q*(1-q) := lt_of_lt_of_le (by positivity) qq
    rw [st_sq (mul_pos N0 pp)]
    have h2 : ((a:ℝ)-N*q)^2 ≤ (κ*N)^2 := sq_le_sq' (by linarith [(abs_le.1 h.2).1]) (abs_le.1 h.2).2
    calc ((a:ℝ)-N*q)^2/(N*(q*(1-q))) ≤ (κ*N)^2/(N*p^2) := by gcongr
      _ = κ^2/p^2*N := by field_simp
  · positivity

/-- All best gains together are at most of order n. -/
theorem total_crude {κ x₁ x₂ p v : ℝ} (hF : Away F η) (hv : 0 ≤ v) (hp : 0 < p)
    (hq : ∀ l r, x₁ ≤ l → l < r → r ≤ x₂ → p ≤ share f F l r ∧ share f F l r ≤ 1-p) (X : Fin n → ℝ) (J k : ℕ) :
    total F τ (fun x y => best F (payLow f F κ x₁ x₂) v J x y (seen F X J x y)) k 0 1 ≤ (2^J-1)*(κ^2/p^2)*n := by
  have p1 : (1:ℝ) ≤ 2^J := one_le_pow₀ one_le_two
  have h := total_mono (F := F) (τ := τ) (G := fun x y => best F (payLow f F κ x₁ x₂) v J x y (seen F X J x y))
    (H := fun x y => (2^J-1)*(κ^2/p^2)*num X (Ico x y)) hF one_pos (fun x y _ hxy _ => by
      refine (best_crude (by positivity) hv (payLow_le hp hq) J x y _).trans (le_of_eq ?_)
      rw [tot_seen hF.proper X J hxy]; ring) k
  refine h.trans ?_
  rw [total_num X hF _ k one_pos]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast num_le X _) (mul_nonneg (by linarith) (by positivity))

set_option maxHeartbeats 2000000 in
/-- **Failure below the critical price.** Every bin has one prescribed cut. The price per bin is below
`critical` for likelihood, and below `critical` times the density at one point for least squares. Then
the mean loss of the best tree, and of the best pruning of a fully grown tree, is not O(n^(-2/3)). The least
width may be anything of smaller order than n^(-1/3). For likelihood the density is at least m > 0. For least
squares it may have zeros. -/
theorem below (s : Score) (hf : H1Density f) (hm0 : 0 < m) (hm : s = .likelihood → ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x)
    (hF : Away F η) {price x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0:ℝ) 1) (hp0 : 0 ≤ price)
    (hp : price < critical*size s (f x₀)) {w : ℕ → ℝ}
    (hw2 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 0)) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ fit : (Fin n → ℝ) → Bins, Fits s price (w n) (fun _ => one F) fit →
      ENNReal.ofReal (C*(n:ℝ)^(-(2/3):ℝ)) ≤ ∫⁻ X, ENNReal.ofReal (histLoss f X (fit X)) ∂GeneralPilot.sampleLaw f n := by
  have hprob := hf.prob
  have hprob' := hf.dens.prob
  have η0 := hF.pos
  have η2 : η ≤ 1 := hF.lt_one.le
  have η1 : η ≤ 1/2 := by linarith [hF.low 0 0, hF.high 0 0]
  set D := ext f
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  set S := slopeEnergy g
  have hS : 0 ≤ S := slopeEnergy_nonneg g
  obtain ⟨M, hDM⟩ : ∃ M, ∀ x ∈ Icc (0:ℝ) 1, D x ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image hf.dens.cont).bddAbove
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
  have M0 : 0 < M := density_pos hf fun x hx => ext_eq (f := f) hx ▸ hDM x hx
  have fx0 : 0 < f x₀ := by
    cases s with
    | likelihood => exact hm0.trans_le (hm rfl x₀ hx₀)
    | squares =>
      have := hp0.trans_lt hp
      exact (pos_iff_pos_of_mul_pos this).1 (by linarith [critical_bounds.1])
  -- a price between the given one and the critical one
  have c0 := size_pos s fx0
  obtain ⟨v, v1, v2⟩ := _root_.exists_between ((div_lt_iff₀ c0).2 hp)
  rw [div_lt_iff₀ c0] at v1
  have v0 : 0 < v := by
    by_contra h
    nlinarith [not_lt.1 h]
  have hv : ¬Bounded v := fun h => absurd ((bounded_critical ⟨_, Grid.up_bounded⟩ v).1 h) (not_le.2 v2)
  obtain ⟨c, hc0, hcf, hcv⟩ := lower_height s v0 fx0 v1
  obtain ⟨x₁, x₂, hx1, hx12, hx2, hcx⟩ := near_interval (f := D) hf.dens.cont hx₀ (by simp only [D]; rwa [ext_eq hx₀])
  obtain ⟨ω, hω0, hω, hωv⟩ := small_low hcv
  obtain ⟨m, hm0, hDl, hDm⟩ : ∃ m, 0 < m ∧ (∀ x ∈ Icc x₁ x₂, m ≤ D x) ∧ (s = .likelihood → ∀ x ∈ Icc (0:ℝ) 1, m ≤ D x) := by
    cases s with
    | likelihood =>
      have h : ∀ x ∈ Icc (0:ℝ) 1, m ≤ D x := fun x hx => by simp only [D]; rw [ext_eq hx]; exact hm rfl x hx
      exact ⟨m, hm0, fun x hx => h x ⟨hx1.trans hx.1, hx.2.trans hx2⟩, fun _ => h⟩
    | squares => exact ⟨c, hc0, hcx, fun h => nomatch h⟩
  -- the constants
  set p := η*m/M
  have p0 : 0 < p := by positivity
  have hq : ∀ l r, x₁ ≤ l → l < r → r ≤ x₂ → p ≤ share D F l r ∧ share D F l r ≤ 1-p := fun l r a b c =>
    share_in hf.dens.cont hm0 (fun x hx => hDl x ⟨a.trans hx.1, hx.2.trans c⟩)
      (fun x hx => hDM x ⟨(hx1.trans a).trans hx.1, hx.2.trans (c.trans hx2)⟩) hF (hx1.trans a) b (c.trans hx2)
  set κ := p/2
  have hκ : 0 < κ := by positivity
  set ε := min (min (ω*m/16) (κ*m/6)) (m/2)
  obtain ⟨a, ha, hθ⟩ := small_height (M := M) (show 0 < ε by positivity)
  obtain ⟨K, hK, hnoise⟩ := sample_noise ha M0
  set A := (1-8*ω)*(1-ω)^3*size s c
  have A0 : 0 < A := mul_pos (mul_pos (by linarith) (pow_pos (by linarith) 3)) (size_pos s hc0)
  set B := biasC m ω
  have B0 : 0 ≤ B := by simp only [B, biasC]; positivity
  set H := 2*(1+4/m)
  have H0 : 0 < H := by positivity
  have hΛ : 0 ≤ log (1/η) := log_nonneg (by rw [one_div]; exact (one_le_inv₀ η0).2 η2)
  set Q := B*S + price*(1/η) + 1 + H*(S + K*((1+4*log (1/η))*(1/η) + 1 + 3))
  have Q0 : 0 ≤ Q := by positivity
  set G := (max C 0*H+Q+A+1)*(2/(A*(x₂-x₁)))
  have x0 : 0 < x₂-x₁ := sub_pos.2 hx12
  have G0 : 0 ≤ G := by positivity
  obtain ⟨J, C₀, hbest⟩ := best_low p0 hκ le_rfl hv v0.le G
  set R := (2^J-1)*(κ^2/p^2)
  have R0 : 0 ≤ R := mul_nonneg (by linarith [one_le_pow₀ (M₀ := ℝ) (n := J) one_le_two]) (by positivity)
  have hTop : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hS2 : Tendsto (fun n : ℕ => 1/(n:ℝ)^(1/3:ℝ)*S*16^2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hTop
    simpa using (h1.mul_const S).mul_const (16^2)
  filter_upwards [hnoise D g hf.dens hDM, scale_facts a, scale_facts (a/(η^J*η)),
    hw2.eventually_le_const (show 0 < η^J*η by positivity),
    hS2.eventually_le_const (show 0 < (ω*m)^2 by positivity), hTop.eventually_ge_atTop (4/(x₂-x₁)),
    hTop.eventually_ge_atTop (C₀/(m*η)), hTop.eventually_ge_atTop (A*R), eventually_ge_atTop 1]
    with n ⟨Bad, hBad, hBadp, hcalm⟩ ⟨hn3, hL, hT, hLT, hT3, hsτ⟩ ⟨_, _, _, _, _, hsJ⟩ hwη hSn hT4 hTC hTR _ fit hfit
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set T := (n:ℝ)^(1/3:ℝ)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hL0 : 0 < log (n:ℝ) := by linarith
  have hw : a*log n/n ≤ η^J*(η*(1/T)) := by
    have q : 0 < η^J*η := by positivity
    have := mul_le_mul_of_nonneg_left hsJ q.le
    calc a*log n/n = η^J*η*(a/(η^J*η)*log n/n) := by field_simp
      _ ≤ _ := this
      _ = _ := by ring
  have hs0 : 0 < a*log n/n := by positivity
  have hτ : 0 < 1/T := by positivity
  have hτ1 : η*(1/T) ≤ 1 := by rw [mul_one_div, div_le_one hT0]; linarith
  have hwJ : w n ≤ η^J*(η*(1/T)) := by
    rw [← mul_assoc, mul_one_div, le_div_iff₀ hT0]; linarith
  have eT : (n:ℝ)*(1/T)^2 = T := by rw [← hT3]; field_simp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1-η)^k ≤ 1/T := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1-η by linarith)
      (show 1-η < 1 by linarith)).eventually_le_const hτ).exists
  set W := fun X : Fin n → ℝ => total F (1/T) (fun x y => best F (payLow D F κ x₁ x₂) v J x y (seen F X J x y)) k 0 1
  obtain ⟨W_i, W_m⟩ := total_int (F := F) (τ := 1/T) (P := iidLaw (densLaw D) n)
    (G := fun X x y => best F (payLow D F κ x₁ x₂) v J x y (seen F X J x y))
    (fun l r => seen_int J l r (best F (payLow D F κ x₁ x₂) v J l r)) k 0 1
  change Integrable W _ at W_i
  change ∫ X, W X ∂_ = _ at W_m
  have hWlow : (max C 0*H+Q+A+1)*T ≤ A*∫ X, W X ∂iidLaw (densLaw D) n := by
    have h := total_ge (F := F) (k := k) (G := fun x y => ∫ X, best F (payLow D F κ x₁ x₂) v J x y (seen F X J x y) ∂iidLaw (densLaw D) n)
      (x₁ := x₁) (x₂ := x₂) hF hτ G0 one_pos (by simpa using hτ1) (by simpa using hk)
      (fun x y _ _ _ _ => integral_nonneg fun X => best_nonneg _ _ _ _)
      (fun x y h0 hxy h1 k1 _ k2 k3 => hbest D g F x₁ x₂ hf.dens hF.proper hx1 hx2 (share_unit hf.dens hF) hq
        (share_mass hf.dens hF) n x y k2 hxy k3 (by
          have h2 : m*(y-x) ≤ (densLaw D).real (Ico x y) := by
            rw [densLaw_Ico hf.dens h0 hxy.le h1]
            have : m ≤ Penalised.Extreme.Fast.Bias.avg D (x,y) := by
              obtain ⟨z, hz, ez⟩ := Penalised.Extreme.Fast.Bias.avg_attained hf.dens.cont (e := (x,y)) ⟨h0, hxy, h1⟩
              rw [← ez]; exact hDl z ⟨k2.trans hz.1.le, hz.2.le.trans k3⟩
            simp only [Penalised.Extreme.Fast.Bias.avg] at this
            rwa [le_div_iff₀ (sub_pos.2 hxy)] at this
          have h3 : C₀ ≤ T*(m*η) := (div_le_iff₀ (by positivity)).1 hTC
          have h4 : T*(m*η) ≤ n*(m*(η*(1/T))) := by
            have : (n:ℝ)*(m*(η*(1/T))) = T*(m*η)*T := by rw [← hT3]; field_simp
            rw [this]; exact le_mul_of_one_le_right (by positivity) hT
          exact h3.trans (h4.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left k1 hm0.le).trans h2) hn'.le))))
    rw [← W_m, min_eq_right hx2, max_eq_right hx1, max_eq_right x0.le] at h
    have i1 : hit x₁ 0 1 ≤ 1 := by unfold hit; split_ifs <;> norm_num
    have i2 : hit x₂ 0 1 ≤ 1 := by unfold hit; split_ifs <;> norm_num
    set I := ∫ X, W X ∂iidLaw (densLaw D) n
    have h2 : G*(x₂-x₁)*T ≤ I + 2*G := by
      have h3 := mul_le_mul_of_nonneg_right h hT0.le
      have h4 : 1/T*(I + G*(hit x₁ 0 1 + hit x₂ 0 1))*T = I + G*(hit x₁ 0 1 + hit x₂ 0 1) := by field_simp
      rw [h4] at h3
      nlinarith
    have h3 : 4 ≤ T*(x₂-x₁) := (div_le_iff₀ x0).1 hT4
    have h4 : G*(x₂-x₁)*T/2 ≤ I := by nlinarith
    have h5 : A*(G*(x₂-x₁)*T/2) = (max C 0*H+Q+A+1)*T := by simp only [G]; field_simp
    rw [← h5]; exact mul_le_mul_of_nonneg_left h4 A0.le
  rw [hf.law_ext] at hBadp W_i hWlow
  let U : (Fin n → ℝ) → ℝ := fun X => ((A*W X - Q*T) - Bad.indicator (fun _ => A*(R*n)) X)/(n*H)
  have iB : Integrable (Bad.indicator fun _ : Fin n → ℝ => A*(R*n)) (GeneralPilot.sampleLaw f n) := (integrable_const _).indicator hBad
  have i1 : Integrable (fun X => A*W X - Q*T) (GeneralPilot.sampleLaw f n) := (W_i.const_mul A).sub (integrable_const _)
  have hU : Integrable U (GeneralPilot.sampleLaw f n) := (i1.sub iB).div_const _
  have hUm : C*(n:ℝ)^(-(2/3):ℝ) ≤ ∫ X, U X ∂GeneralPilot.sampleLaw f n := by
    have e : ∫ X, U X ∂GeneralPilot.sampleLaw f n =
        ((A*∫ X, W X ∂GeneralPilot.sampleLaw f n - Q*T) - (GeneralPilot.sampleLaw f n).real Bad*(A*(R*n)))/(n*H) := by
      change ∫ X, ((A*W X - Q*T) - Bad.indicator (fun _ => A*(R*n)) X)/(n*H) ∂GeneralPilot.sampleLaw f n = _
      rw [integral_div, integral_sub i1 iB, integral_sub (W_i.const_mul A) (integrable_const _), integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_indicator_const _ hBad, smul_eq_mul]
    have h1 : (GeneralPilot.sampleLaw f n).real Bad*(A*(R*n)) ≤ T := by
      refine (mul_le_mul_of_nonneg_right hBadp (by positivity)).trans ?_
      have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have : 1/(n:ℝ)^2*(A*(R*n)) = A*R/n := by field_simp
      rw [this]
      exact (div_le_self (by positivity) n1).trans hTR
    rw [e, le_div_iff₀ (by positivity)]
    have h2 : C*(n:ℝ)^(-(2/3):ℝ)*(n*H) = C*H*T := by
      have : (n:ℝ)^(-(2/3):ℝ)*n = T := by rw [← rpow_add_one hn'.ne']; norm_num [T]
      rw [← this]; ring
    have h3 : C*H*T ≤ max C 0*H*T := by gcongr; exact le_max_left _ _
    have h4 : 0 ≤ A*T := by positivity
    rw [h2]; linarith
  have key : ∀ᵐ X ∂GeneralPilot.sampleLaw f n, U X ≤ histLoss f X (fit X) := by
    filter_upwards [sample_unit hf n] with X hX
    by_cases hXB : X ∈ Bad
    · refine le_trans ?_ (histLoss_nonneg f X _)
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      rw [indicator_of_mem hXB]
      have h1 : W X ≤ R*n := total_crude hF v0.le p0 hq X J k
      have := mul_le_mul_of_nonneg_left h1 A0.le
      have : 0 ≤ Q*T := by positivity
      linarith
    · have hb := fits_best η0 hF.one hfit X
      have hfree : FreePartition (fit X) := by
        obtain ⟨⟨t, ht, -, e⟩, -⟩ := hb
        rw [e]; exact bins_free η0 (ht.balanced hF.one)
      have hg := gap (X := X) (E := payLow D F κ x₁ x₂) (A := A) (B := B) (v := v) (J := J) (k := k) s hf.dens hm0 hDm hF hK.le B0 hp0
        hωv.le hn hX hτ hτ1 (hcalm X hXB) hs0 (hθ.trans (min_le_right _ _)) hk hwJ hw (fun x y h0 hxy h1 _ h2 T0 T1 T2 => by
          obtain ⟨k1, k2, -⟩ := hF.halves hxy
          have e := num_split X k1 k2
          unfold payLow
          rw [← e]
          split_ifs with hin
          · obtain ⟨⟨j1, -, j3⟩, -⟩ := hin
            obtain ⟨-, b2, b3, -⟩ := good_cut (κ := κ) s hf.dens hm0 (fun z hz => hDl z ⟨j1.trans hz.1, hz.2.trans j3⟩)
              hF hω0 (by linarith) h0 hxy h1 hn h2
              (by have := hθ.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith)
              (by have := hθ.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith) hSn T0 T1 T2
            refine b2 c hc0.le ?_
            obtain ⟨z, hz, ez⟩ := Penalised.Extreme.Fast.Bias.avg_attained hf.dens.cont (e := (x,cut F x y)) ⟨h0, k1, k2.le.trans h1⟩
            rw [← ez]
            exact hcx z ⟨j1.trans hz.1.le, hz.2.le.trans (k2.le.trans j3)⟩
          · have g1 := change_nonneg s X hF hxy
            have g2 : 0 ≤ -change (fun e => bias D e.1 e.2) x (cut F x y) y := by
              rw [(change_bias hf.dens.cont hF hxy).1]
              have := hF.proper.pos x y
              have := sub_pos.2 (hF.proper.lt x y)
              have := sub_pos.2 hxy
              positivity
            have := mul_nonneg B0 (mul_nonneg hn'.le g2)
            have := mul_nonneg hn'.le g1
            linarith) hb
      simp only [U, indicator_of_notMem hXB, sub_zero]
      rw [div_le_iff₀ (by positivity), histLoss_ise hf hfree]
      have e2 : 1/(η*(1/T)) = 1/η*T := by field_simp
      rw [eT, e2, one_div_one_div] at hg
      change A*W X ≤ B*(T*S) + price*(1/η*T) + 1 + H*(n*ise D X (fit X) +
        (T*S + K*((1+4*log (1/η))*(1/η*T) + T + log n))) at hg
      have h1 : H*(K*log n) ≤ H*(K*(3*T)) := by gcongr
      simp only [Q]
      linarith
  calc ENNReal.ofReal (C*(n:ℝ)^(-(2/3):ℝ)) ≤ ENNReal.ofReal (∫ X, max (U X) 0 ∂GeneralPilot.sampleLaw f n) :=
        ENNReal.ofReal_le_ofReal (hUm.trans (integral_mono hU hU.pos_part fun X => le_max_left _ _))
    _ = ∫⁻ X, ENNReal.ofReal (max (U X) 0) ∂GeneralPilot.sampleLaw f n :=
        ofReal_integral_eq_lintegral_ofReal hU.pos_part (ae_of_all _ fun X => le_max_right _ _)
    _ ≤ _ := lintegral_mono_ae (key.mono fun X hX => ENNReal.ofReal_le_ofReal (max_le hX (histLoss_nonneg f X _)))
end OracleCount.OneFraction
