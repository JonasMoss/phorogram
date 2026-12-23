module

public import SampleMenu.Uniform

/-! # One error for all menus near r

`menu_uniform`: n times the least losses on the menus of all placements close to r differ from the
value for r by at most one random error, whose mean is at most ε n^(1/3). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g r : ℝ → ℝ} {c l w : ℝ} {G : ℕ → ℕ}

/-- The two one-sided bounds give a distance. -/
theorem two_sided {y VA Vt ΦA Φt a b v ε : ℝ} (hε : 0 ≤ ε) (_hy : 0 ≤ y) (hVt : 0 ≤ Vt)
    (hV : VA ≤ Vt) (hΦ0 : 0 ≤ ΦA) (hΦ : ΦA ≤ Φt) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv0 : 0 ≤ v)
    (hv : Vt ≤ VA + v) (h1 : y ≤ (1+3*ε)*VA + ΦA + a + b) (h2 : VA ≤ (1+3*ε)*y + ΦA) :
    |y - Vt| ≤ 3*ε*Vt + Φt + a + b + v := by
  have h3 : 0 ≤ 3*ε*Vt := by positivity
  have h4 : (1+3*ε)*VA ≤ (1+3*ε)*Vt := mul_le_mul_of_nonneg_left hV (by positivity)
  rw [abs_le]
  constructor
  · by_cases h5 : Vt ≤ y
    · linarith
    · have := mul_le_mul_of_nonneg_left (not_le.1 h5).le (by positivity : 0 ≤ 3*ε)
      linarith
  · linarith

theorem menu_uniform (hD : Dens f g) (hr : Placement r c) (hc : 0 < c) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / cb n) atTop (𝓝 l)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∃ E : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ E X) ∧
      Integrable E (iidLaw (densLaw f) n) ∧ ∫ X, E X ∂iidLaw (densLaw f) n ≤ ε₀ * cb n ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ s, Placement s c → l1 s r ≤ η →
        |n * knotLoss f X (placed s (G n)) - n * knotLoss f X (placed r (G n))| ≤ E X := by
  have hS := supBd_pos g
  set S := supBd g
  let e := ε₀/14
  have he : 0 < e := by positivity
  let Cp : ℝ := S*(l+1) + (2/(c*l))^2*S
  have hCp : 0 < Cp := by positivity
  let ε : ℝ := min (1/3) (e/(3*Cp))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεe : 3*ε*Cp ≤ e := by
    have := (le_div_iff₀ (by positivity : 0 < 3*Cp)).1 (min_le_right (1/3) (e/(3*Cp)))
    simp only [ε]; linarith
  obtain ⟨M, hM, hfew⟩ := few_bins hD
  have hM0 : 0 < M := by linarith
  let Lc : ℝ := 2 + c*(l+1)
  have hLc : 0 < Lc := by positivity
  let A₁ : ℝ := M*Lc/(e/2)
  have hA₁ : 0 < A₁ := by positivity
  have hA₁e : M*Lc/A₁ = e/2 := by simp only [A₁]; field_simp
  let W₂ : ℝ := 64*(2/(c*l))^2
  have hW₂ : 0 < W₂ := by positivity
  obtain ⟨R₁, hR₁⟩ := ((((tail_tendsto hD).const_mul 4).const_mul W₂).eventually_le_const
    (show W₂*(4*0) < e/2 by rw [mul_zero, mul_zero]; positivity)).exists
  let C₁ : ℝ := A₁ + 512*(2/(c*l))^3*(R₁:ℝ)^2
  have hC₁ : 0 < C₁ := by positivity
  obtain ⟨K, T₀, hK, hT₀, htot⟩ := phase_total hD hr hc hl hG he hε (min_le_left _ _)
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  obtain ⟨T₁, hT₁, hsize⟩ := sizes hc hl hG
  obtain ⟨T₂, hT₂⟩ := exists_nat_ge (2*C₁/e)
  let T := T₀ + T₁ + T₂
  have hT : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hTe : 2*C₁ ≤ e*T := by
    rw [div_le_iff₀ he] at hT₂
    refine hT₂.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : T₂ ≤ T)) he.le
  obtain ⟨R, hR, hbad⟩ := bad_fraction hD hr hG hl (show 0 < e/(Lc*C₁) by positivity)
  obtain ⟨ϑ, hϑ, hΦ⟩ := htot T (by omega) R hR
  let Vm : ℝ := R^2*T^3 + 4*T*ϑ*(R*T + ϑ) + S
  have hVm : 0 < Vm := by positivity
  let Bc : ℝ := c*(l+1)*T
  have hBc : 0 < Bc := by positivity
  let η : ℝ := e/(4*K*(l+1)*(Bc*C₁ + Vm))
  have hη : 0 < η := by positivity
  refine ⟨η, hη, ?_⟩
  have hw0 : Tendsto (fun n => 1/(c*G n)) atTop (𝓝 0) :=
    ((crit_atTop hl hG).const_mul_atTop hc).const_div_atTop 1
  have hw1 := (hw0.const_mul 8).const_mul S
  rw [mul_zero, mul_zero] at hw1
  filter_upwards [hsize T (by omega), hΦ, hbad T hT (1/(4*K)) ϑ (by positivity) hϑ,
    hw1.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    ((count_atTop hl hG).atTop_div_const hc).eventually_ge_atTop 1, ratio_le hT hG]
    with n sz h1 h2 h3 h4 h5
  obtain ⟨Φ, hΦ0, hΦi, hΦe, hΦX⟩ := h1
  have := hD.prob
  have hn : 0 < n := by have := sz.two; omega
  have hcb := cb_pos hn
  have hGr : (0:ℝ) < G n := by exact_mod_cast sz.G_pos
  have hN := blocks_pos hT hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  set D := goodN f r R ϑ G T K n with hDd
  have hDN : D ⊆ Finset.range (blocks T n) := goodSet_sub
  have hgap := sz.gap
  set N := blocks T n
  set w := 1/(c*G n) with hwd
  have hw : 0 < w := by positivity
  have hnw : 1 ≤ n * w := h4.trans_eq (by rw [hwd]; field_simp)
  obtain ⟨B, hB, b1, b2⟩ := bins_exist hw hN hgap
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hNB : 0 < N*B := Nat.mul_pos hN hB
  have hNB' : (N:ℝ)*B ≤ c * G n := by
    rw [le_div_iff₀ (by exact_mod_cast hNB)] at b1
    push_cast at b1
    have : 2*w*(N*B) = 2*((N*B)/(c*G n)) := by rw [hwd]; ring
    rw [this] at b1
    have h6 : (N*B)/(c*G n) ≤ 1 := by linarith [show 0 ≤ (N*B:ℝ)/(c*G n) by positivity]
    exact (div_le_one (by positivity)).1 h6
  have hNc : (N:ℝ) ≤ 2 * cb n := le_trans (le_mul_of_one_le_right hN'.le hT1) sz.N_le
  have hNBc : ((N*B:ℕ):ℝ) ≤ Lc * cb n := by
    have := mul_le_mul_of_nonneg_left sz.up hc.le
    push_cast; simp only [Lc]; linarith
  have hNLc : (N:ℝ) ≤ Lc * cb n := by
    have : 0 ≤ c*(l+1)*cb n := by positivity
    simp only [Lc]; linarith
  have hBB : (B:ℝ) ≤ Bc := by
    have h6 : (B:ℝ) ≤ c * (G n / N) := by
      rw [mul_div_assoc', le_div_iff₀ hN']; linarith
    refine h6.trans ((mul_le_mul_of_nonneg_left h5 hc.le).trans_eq ?_)
    simp only [Bc]; ring
  -- the two lists of bins
  obtain ⟨χ, c0, c1, -, Z, z0, z1, z2, z3⟩ := hfew n (N*B) w A₁ R₁ (fun i => (i:ℝ)/((N*B:ℕ):ℝ))
    sz.two hw hnw h3 hNB (fun i hi => grid_cond hNB b1 hi) hA₁
  obtain ⟨χ', c0', c1', -, Z', z0', z1', z2', z3'⟩ := hfew n N w A₁ R₁
    (fun J => ((J:ℝ)+1)/N - 7*w) sz.two hw hnw h3 hN (fun J hJ => by
      have a1 : ((J:ℝ)+1)/N ≤ 1 := (div_le_one hN').2 (by exact_mod_cast hJ)
      have a2 : ((J:ℝ)+1)/N = (J:ℝ)/N + 1/N := add_div _ _ _
      have a3 : ((J:ℝ)+4)/N = (J:ℝ)/N + 4*(1/N) := by ring
      refine ⟨by rw [a2]; linarith, by linarith, by rw [a2, a3]; linarith⟩) hA₁
  have hC : A₁ + n*(8*w)^3*(R₁:ℝ)^2 ≤ C₁ := by
    have a1 := sz.cube hc hl
    rw [← hwd] at a1
    have a2 := mul_le_mul_of_nonneg_right a1 (sq_nonneg (R₁:ℝ))
    simp only [C₁]; linarith
  have htail0 : 0 ≤ ∫ t in (0:ℝ)..1, tail g R₁ t :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => tail_nonneg _ _ _
  have hZ (L : ℕ) (hL : (L:ℝ) ≤ Lc * cb n) :
      M * L / A₁ + n*(8*w)^2 * (4 * ∫ t in (0:ℝ)..1, tail g R₁ t) ≤ e * cb n := by
    have a1 := sz.sq hc hl
    rw [← hwd] at a1
    have a2 : n*(8*w)^2 ≤ W₂ * cb n := by simp only [W₂]; linarith
    have a3 : M * L / A₁ ≤ e/2 * cb n := by
      rw [← hA₁e]
      calc M * L / A₁ ≤ M * (Lc * cb n) / A₁ := by gcongr
        _ = _ := by ring
    have a4 := mul_le_mul_of_nonneg_right a2 (by positivity :
      0 ≤ 4 * ∫ t in (0:ℝ)..1, tail g R₁ t)
    have a5 := mul_le_mul_of_nonneg_right hR₁ hcb.le
    linarith
  -- the constants
  let V (J : ℕ) : ℝ := blockMean f r c G T K n 0 J
  have hV (J : ℕ) (hJ : J ∈ D) : 0 ≤ V J ∧ V J ≤ Vm :=
    phase_bdd hD hr hc hT hK hϑ.le sz.G_pos rfl hn hgap hJ (Nat.zero_le K)
  have hVt : ∑ J ∈ D, V J ≤ Cp * cb n := by
    refine (sum_means hD hr hc hK sz.G_pos hN hn rfl hgap hDN (Nat.zero_le K)).trans ?_
    have a1 := mul_le_mul_of_nonneg_left sz.up hS.le
    have a2 := mul_le_mul_of_nonneg_right (sz.sq hc hl) hS.le
    simp only [Cp]
    linarith
  have hVt0 : 0 ≤ ∑ J ∈ D, V J := Finset.sum_nonneg fun J hJ => (hV J hJ).1
  let far : ℝ := 4*K*G n*η
  have hfar0 : 0 ≤ far := by positivity
  let F (X : Fin n → ℝ) : ℝ := 3*ε*∑ J ∈ D, V J + ∑ J ∈ D, Φ J X + (N*C₁ + Z' X) +
    ((e/(Lc*C₁)*N + far)*B*C₁ + Z X) + far*Vm
  have hΦs : Integrable (fun X => ∑ J ∈ D, Φ J X) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun J _ => hΦi J
  have i1 := (integrable_const (μ := iidLaw (densLaw f) n) (3*ε*∑ J ∈ D, V J)).add hΦs
  have i2 := i1.add ((integrable_const (N*C₁)).add z1')
  have i3 := i2.add ((integrable_const ((e/(Lc*C₁)*N + far)*B*C₁)).add z1)
  have i4 : Integrable F (iidLaw (densLaw f) n) := i3.add (integrable_const (far*Vm))
  have hF0 (X : Fin n → ℝ) : 0 ≤ F X := by
    have a1 : 0 ≤ ∑ J ∈ D, Φ J X := Finset.sum_nonneg fun J _ => hΦ0 J X
    have a2 := z0 X
    have a3 := z0' X
    simp only [F]; positivity
  refine ⟨fun X => 2 * F X, fun X => mul_nonneg zero_le_two (hF0 X), i4.const_mul 2, ?_, ?_⟩
  · have e1 : ∫ X, F X ∂iidLaw (densLaw f) n = 3*ε*∑ J ∈ D, V J +
        ∑ J ∈ D, ∫ X, Φ J X ∂iidLaw (densLaw f) n +
        (N*C₁ + ∫ X, Z' X ∂iidLaw (densLaw f) n) + ((e/(Lc*C₁)*N + far)*B*C₁ +
        ∫ X, Z X ∂iidLaw (densLaw f) n) + far*Vm := by
      have a1 := integral_add i3 (integrable_const (far*Vm))
      have a2 := integral_add i2 ((integrable_const ((e/(Lc*C₁)*N + far)*B*C₁)).add z1)
      have a3 := integral_add i1 ((integrable_const (N*C₁)).add z1')
      have a4 := integral_add (integrable_const (μ := iidLaw (densLaw f) n)
        (3*ε*∑ J ∈ D, V J)) hΦs
      have a5 := integral_add (integrable_const (μ := iidLaw (densLaw f) n)
        ((e/(Lc*C₁)*N + far)*B*C₁)) z1
      have a6 := integral_add (integrable_const (μ := iidLaw (densLaw f) n) (N*C₁)) z1'
      simp only [Pi.add_apply, integral_const, probReal_univ, one_smul] at a1 a2 a3 a4 a5 a6
      refine a1.trans ?_
      rw [a2, a3, a4, a5, a6, integral_finsetSum _ fun J _ => hΦi J]
    rw [integral_const_mul, e1]
    have k1 : 3*ε*∑ J ∈ D, V J ≤ e * cb n := by
      have a1 := mul_le_mul_of_nonneg_left hVt (by positivity : 0 ≤ 3*ε)
      have a2 := mul_le_mul_of_nonneg_right hεe hcb.le
      linarith
    have k2 : N*C₁ ≤ e * cb n := by
      have a1 := mul_le_mul_of_nonneg_left hTe hN'.le
      have a2 := mul_le_mul_of_nonneg_left sz.N_le he.le
      linarith
    have k3 := z2'.trans (hZ N hNLc)
    have k4 := z2.trans (hZ (N*B) hNBc)
    have k5 : e/(Lc*C₁)*N*B*C₁ ≤ e * cb n := by
      have a1 : e/(Lc*C₁)*N*B*C₁ = e/Lc*((N*B:ℕ):ℝ) := by push_cast; field_simp
      rw [a1]
      calc e/Lc*((N*B:ℕ):ℝ) ≤ e/Lc*(Lc * cb n) := by gcongr
        _ = _ := by field_simp
    have k6 : far*B*C₁ + far*Vm ≤ e * cb n := by
      have a1 : far*B*C₁ + far*Vm ≤ far*(Bc*C₁ + Vm) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBB hC₁.le) hfar0
        linarith
      refine a1.trans ?_
      have a2 : far ≤ 4*K*((l+1)*cb n)*η := by
        simp only [far]; gcongr; exact sz.up
      refine (mul_le_mul_of_nonneg_right a2 (by positivity)).trans_eq ?_
      simp only [η]; field_simp
    have e8 : ε₀ * cb n = 14 * (e * cb n) := by simp only [e]; ring
    rw [e8]
    linarith
  · have key : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ s, Placement s c → l1 s r ≤ η →
        |n * knotLoss f X (placed s (G n)) - ∑ J ∈ D, V J| ≤ F X := by
      filter_upwards [hΦX, c1, c1'] with X x1 x2 x3 s hs hsr
      obtain ⟨p, hp, hpm, hpe⟩ := hs.exists_mesh hc sz.G_pos
      rw [hpe]
      set Q := farSet r s (1/(4*K)/G n) N
      have hA : D \ Q ⊆ D := Finset.sdiff_subset
      have hAN := hA.trans hDN
      have hgood : ∀ J ∈ D \ Q, GoodBlock f X p (G n) N ε (cells r c G T n)
          (blockD r N (G n)) V (fun J => Φ J X) J := fun J hJ =>
        x1 J (Finset.mem_sdiff.1 hJ).1 s p hs hp hpm (Finset.mem_sdiff.1 hJ).2
      have hfit : ∀ J ∈ D \ Q, FitBlock N w (cells r c G T n) (blockD r N (G n)) J :=
        fun J hJ => (block_fit hr hc sz.G_pos hN (Finset.mem_range.1 (hAN hJ)) rfl hgap).2.2.2.1
      have hQ : (Q.card:ℝ) ≤ far := by
        have a1 := (far_card hr hs hN (1/(4*K)/G n)).trans hsr
        have a2 : (Q.card:ℝ) * (1/(4*K)/G n) = Q.card/(4*K*G n) := by field_simp
        rw [a2, div_le_iff₀ (by positivity)] at a1
        simp only [far]; linarith
      have hsum : ∑ J ∈ D, V J = ∑ J ∈ D \ Q, V J + ∑ J ∈ D ∩ Q, V J := by
        rw [← Finset.sdiff_inter_self_left, Finset.sum_sdiff Finset.inter_subset_left]
      have hint : ∑ J ∈ D ∩ Q, V J ≤ far*Vm := by
        refine (Finset.sum_le_card_nsmul _ _ Vm fun J hJ =>
          (hV J (Finset.mem_inter.1 hJ).1).2).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hQ) hVm.le
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have hint0 : 0 ≤ ∑ J ∈ D ∩ Q, V J := Finset.sum_nonneg fun J hJ =>
        (hV J (Finset.mem_inter.1 hJ).1).1
      -- bins at the end of the blocks
      have hlast := z3' X (D \ Q) hAN
      have hlast' : ∑ J ∈ D \ Q, (χ' J X + winBias g n w (((J:ℝ)+1)/N - 7*w)) ≤ N*C₁ + Z' X := by
        refine hlast.trans (add_le_add ?_ le_rfl)
        have a1 : ((D \ Q).card:ℝ) ≤ N := by
          have := Finset.card_le_card hAN
          rw [Finset.card_range] at this
          exact_mod_cast this
        have a2 : 0 ≤ A₁ + n*(8*w)^3*(R₁:ℝ)^2 := by positivity
        exact mul_le_mul a1 hC a2 hN'.le
      -- bins in the other blocks
      have hout := z3 X (outside N B (D \ Q)) (outside_sub N B _)
      rw [← crudeSum_eq g n N B w (fun i => χ i X) (D \ Q)] at hout
      have hout' : crudeSum g n N B w (fun i => χ i X) (D \ Q) ≤
          (e/(Lc*C₁)*N + far)*B*C₁ + Z X := by
        refine hout.trans (add_le_add ?_ le_rfl)
        rw [outside_card]
        have a1 : ((Finset.range N \ (D \ Q)).card:ℝ) ≤ e/(Lc*C₁)*N + far := by
          have a3 : Finset.range N \ (D \ Q) ⊆ (Finset.range N \ D) ∪ Q := fun J hJ => by
            obtain ⟨u1, u2⟩ := Finset.mem_sdiff.1 hJ
            by_cases u3 : J ∈ Q
            · exact Finset.mem_union_right _ u3
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨u1, fun u4 =>
                u2 (Finset.mem_sdiff.2 ⟨u4, u3⟩)⟩)
          have a4 := (Finset.card_le_card a3).trans (Finset.card_union_le _ _)
          have a5 : ((Finset.range N \ (D \ Q)).card:ℝ) ≤ (Finset.range N \ D).card + Q.card := by
            exact_mod_cast a4
          exact a5.trans (add_le_add h2 hQ)
        have a2 : 0 ≤ A₁ + n*(8*w)^3*(R₁:ℝ)^2 := by positivity
        push_cast
        have a6 : 0 ≤ e/(Lc*C₁)*N + far := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_right a1 hB'.le) hC a2 (by positivity)
      have hup := sample_upper (g := g) (χ := fun i => χ i X) (χ' := fun J => χ' J X) hD.cont hp
        hN hAN (fun i hi => placed_gap hs hc sz.G_pos hp hpm hwd hi) hw hB b1 b2 x2
        (fun J hJ => x3 J (Finset.mem_range.1 (hAN hJ))) hgood hfit
      have hlo := sample_lower hD.cont hp hN hAN hw hε.le hgood hfit
      have hy : 0 ≤ n * knotLoss f X (meshSet p (G n)) := le_knotLoss hp X fun P _ =>
        mul_nonneg n.cast_nonneg (histLoss_nonneg f X P)
      refine two_sided (a := N*C₁ + Z' X) (b := (e/(Lc*C₁)*N + far)*B*C₁ + Z X) (v := far*Vm)
        hε.le hy hVt0 (by linarith) (Finset.sum_nonneg fun J _ => hΦ0 J X)
        (Finset.sum_le_sum_of_subset_of_nonneg hA fun J _ _ => hΦ0 J X)
        (add_nonneg (by positivity) (z0' X)) (add_nonneg (by positivity) (z0 X)) (by positivity)
        (by linarith) (by linarith) hlo
    filter_upwards [key] with X hX s hs hsr
    have a1 := abs_le.1 (hX s hs hsr)
    have a2 := abs_le.1 (hX r hr (by simp only [l1, sub_self, abs_zero,
      intervalIntegral.integral_zero]; exact hη.le))
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end OracleCount.SampleMenu
