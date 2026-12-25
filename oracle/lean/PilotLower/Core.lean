module

public import PilotLower.Deduce
public import PilotLower.Levels
public import PilotLower.Path
public import GridH1.LowerCoarse

/-! # The lower bound for all pilots at once, for a density on the line

`lower_coarse` of `GridH1` for pilots. The slope of the error is at most r + a, where r is fixed and a
is a step function on blocks of length about n^(-1/3) that may depend on the sample. Both have to be
small in mean square. On one event the bound holds for all these pilots. -/

open MeasureTheory Set Filter Real
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.PilotLower
open SharpRisk GridGeneral GridH1 PilotFine
variable {f g : ℝ → ℝ} {lam : ℝ}

/-- One set of samples on which E holds, Φ is small, and an almost sure statement is true. -/
theorem good_set {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set Ω} {Φ : Ω → ℝ} {H : Ω → Prop} {δ x : ℝ} (hE : P.real Eᶜ ≤ δ/2) (hΦ : Integrable Φ P)
    (hΦ0 : ∀ X, 0 ≤ Φ X) (hx : 0 < x) (hm : ∫ X, Φ X ∂P ≤ δ/2*x) (hH : ∀ᵐ X ∂P, H X) :
    ∃ W : Set Ω, P.real Wᶜ ≤ δ ∧ ∀ X ∈ W, X ∈ E ∧ Φ X < x ∧ H X := by
  refine ⟨{X | X ∈ E ∧ Φ X < x ∧ H X}, ?_, fun X hX => hX⟩
  have h1 : P.real {X | X ∈ E ∧ Φ X < x ∧ H X}ᶜ ≤ P.real (Eᶜ ∪ {X | x ≤ Φ X}) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hH] with X hX hnot
    by_contra hn
    obtain ⟨h2, h3⟩ := not_or.mp hn
    exact hnot ⟨not_not.mp h2, not_le.mp h3, hX⟩
  have h2 : x*P.real {X | x ≤ Φ X} ≤ ∫ X, Φ X ∂P :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hΦ0) hΦ x
  have h3 : P.real {X | x ≤ Φ X} ≤ δ/2 := by
    refine le_of_mul_le_mul_left ?_ hx
    linarith [h2.trans hm]
  linarith [h1.trans (measureReal_union_le _ _)]

theorem flat_small {ψ : ℝ → ℝ} {θ A B R₀ : ℝ} (hψ : SqInt ψ) (h0 : ∀ x, 0 ≤ ψ x) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ 1) (hR : ∫ x in (0:ℝ)..1, ψ x ^ 2 ≤ R₀) :
    ∃ O, MeasurableSet O ∧
      (∀ y ∉ O, ∀ l r, A ≤ l → l ≤ y → y ≤ r → r ≤ B → ∫ x in l..r, ψ x ≤ θ*(r-l)) ∧
      volume.real (O ∩ Icc A B) ≤ 4/θ*√R₀ := by
  obtain ⟨O, h1, h2, h3⟩ := exists_flat hψ h0 hθ hAB.le
  refine ⟨O, h1, h2, ?_⟩
  have hsq : ∫ x in A..B, ψ x ^ 2 ≤ R₀ := (intervalIntegral.integral_mono_interval hA hAB.le hB
    (Eventually.of_forall fun x => sq_nonneg _) (hψ.sq _ _)).trans hR
  have hint : ∫ x in A..B, ψ x ≤ √R₀ := by
    refine le_sqrt_of_sq_le ((integral_cauchy hAB (hψ.int _ _) (hψ.sq _ _)).trans ?_)
    have h3 : 0 ≤ ∫ x in A..B, ψ x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall hAB.le fun _ => sq_nonneg _
    calc _ ≤ 1*∫ x in A..B, ψ x ^ 2 := by gcongr; linarith
      _ ≤ _ := by linarith
  have hI : 0 ≤ ∫ x in A..B, ψ x := intervalIntegral.integral_nonneg_of_forall hAB.le h0
  have h4 : volume.real (O ∩ Icc A B) ≤ 4/θ * ∫ x in A..B, ψ x :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono inter_subset_left).trans h3)
  exact h4.trans (by gcongr)

/-- The numbers for the error of the pilot. -/
theorem small_numbers {c₀ C₁ C₂ C₃ c ω : ℝ} (hc₀ : 0 < c₀) (hc : 0 < c) (hω : 0 < ω) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ 24*x ≤ c₀ ∧ C₁*√x+C₂*x ≤ c ∧ C₃*√x ≤ ω := by
  have h1 {F : ℝ → ℝ} (hF : Continuous F) (h0 : F 0 = 0) {y : ℝ} (hy : 0 < y) :
      ∀ᶠ x in 𝓝[>] (0:ℝ), F x ≤ y :=
    ((hF.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds).eventually_le_const hy
  have h7 : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  obtain ⟨x, h2, h3, h4, h5, h6⟩ := (h7.and
    ((h1 continuous_id rfl one_pos).and ((h1 (F := fun x => 24*x) (by fun_prop) (by simp) hc₀).and
    ((h1 (F := fun x => C₁*√x+C₂*x) (by fun_prop) (by simp) hc).and
      (h1 (F := fun x => C₃*√x) (by fun_prop) (by simp) hω))))).exists
  exact ⟨x, h2, h3, h4, h5, h6⟩

set_option maxHeartbeats 4000000 in
/-- **The lower bound for all pilots at once**, for G at least a large multiple of n^(1/3). -/
theorem pilot_coarse (hf : PosDens f g lam) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {E₀ R δ : ℝ}
    (hE₀ : 1 ≤ E₀) (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ c D ε : ℝ, 0 < c ∧ 1 ≤ D ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, (n:ℝ)^(1/3:ℝ) ≤ 2^b →
    (2:ℝ)^b ≤ 2*(n:ℝ)^(1/3:ℝ) → ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E₀*(n:ℝ)^(3/4:ℝ) →
    ∀ r φ : ℝ → ℝ, SqInt r → (∀ x, 0 ≤ r x) → ∫ x in (0:ℝ)..1, r x ^ 2 ≤ ε →
    SqInt φ → ∫ x in (0:ℝ)..1, φ x ^ 2 ≤ R →
    ∃ W : Set (Fin n → ℝ), (iidLaw (densLaw f) n).real Wᶜ ≤ δ ∧ ∀ X ∈ W, ∀ a : ℕ → ℝ,
      (∀ i, 0 ≤ a i) → ∑ i ∈ Finset.range (2^b), a i ^ 2 ≤ ε*2^b →
      ∀ p, Err f (fun x => r x + blockFun b a x) p → SlopeBound (fun x => φ x + blockFun b a x) p →
      c*gridOrder n G ≤ gridMinOf p G X := by
  have hprob := hf.prob
  have hlam := hf.pos
  have hlam1 := hf.lam_le_one
  obtain ⟨a₀, lo, hi₁, A, B, A₀, L₀, d₀, ρ, γ, V₀, κ₀, η₀, β, δ₀, c₀, O, c₂, D₂, ω, ha₀, hA0, hB1, S,
    hc₂, hD₂, hω, hwin⟩ := good_windows hf.toDens hne
  have ha' := abs_pos.mpr ha₀
  have hAB := S.spot.lt
  have hlo := S.spot.pos
  have hhi₁ := S.spot.hi_pos
  have hd₀ := S.par.hd
  have hL₀ := S.par.wide.one
  have hη₀ : 0 < η₀ := by linarith [S.par.hη]
  have hβ := S.hβ
  have hγ := S.par.hγ
  have hρ := S.par.hρ
  -- the numbers for the windows
  let θ := |a₀|/64
  have hθ : 0 < θ := by positivity
  let P₀ := 6*((8*L₀+2)/lo)^2/lo*(4*L₀+1)
  have hP₀ : 0 < P₀ := by positivity
  let κe := min ((η₀/2*√d₀/2)^2/4/P₀) (θ^2/2)
  have hκe : 0 < κe := lt_min (by positivity) (by positivity)
  have hκe1 : 6*(((8*L₀+2)/lo)^2*κe)/lo*(4*L₀+1) ≤ (η₀/2*√d₀/2)^2/4 := by
    have h1 : κe ≤ (η₀/2*√d₀/2)^2/4/P₀ := min_le_left _ _
    rw [le_div_iff₀ hP₀] at h1
    refine le_of_eq_of_le ?_ h1
    unfold P₀; ring
  have hκe2 : 2*κe ≤ θ^2 := by
    have : κe ≤ θ^2/2 := min_le_right _ _
    linarith
  let κ' := min (1/2) (η₀*√d₀/2)
  have hκ' : 0 < κ' := lt_min (by norm_num) (by positivity)
  obtain ⟨R₀, hR₀, hR₀1, hR₀c, hR₀w, hR₀o⟩ := small_numbers (c₀ := c₀)
    (C₁ := (16*L₀+3*d₀)/d₀*(hi₁*(128/|a₀|))) (C₂ := (16*L₀+3*d₀)/d₀*(1/κe)) (C₃ := 4/θ)
    (c := c₂/2) (ω := ω) S.hc₀ (by positivity) hω
  have hR₀w' : (16*L₀+3*d₀)/d₀*(hi₁*(128/|a₀| * √R₀) + 1/κe*R₀) ≤ c₂/2 := by
    refine le_of_eq_of_le ?_ hR₀w; ring
  let c₁ := c₂/2*(κ'/2)*β*√d₀
  have hc₁ : 0 < c₁ := by positivity
  let D₁ := 2/κ'
  have hD₁ : 0 < D₁ := by positivity
  let C₁ := lo*(η₀/2)^2*(1/d₀)
  have hC₁ : 0 < C₁ := by positivity
  -- the scale
  let α := |a₀|/4
  have hα : 0 < α := by positivity
  let M₁ := 1+8*E₀/|a₀|
  have hM₁ : 1 ≤ M₁ := by have : 0 < 8*E₀/|a₀| := by positivity
                          unfold M₁; linarith
  have hαM : 2*E₀ ≤ α*M₁ := by
    have : α*M₁ = |a₀|/4+2*E₀ := by unfold α M₁; field_simp; ring
    rw [this]; linarith
  let M := E₀^2*M₁
  have hE2 : 1 ≤ E₀^2 := one_le_pow₀ hE₀
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hE2 hM₁
  obtain ⟨hi₀, sp₀⟩ := hf.spot
  let hi := max hi₀ (2*M)
  have hMhi : 2*M ≤ hi := le_max_right _ _
  have hi1 : 1 ≤ hi := by linarith
  have sp : Spot f lam hi 0 1 := sp₀.widen (le_max_left _ _)
  obtain ⟨cr, S₀, hcr, hS₀, hgood⟩ := GridH1.reward_mean lam hi (max 1 (4*α*M^2)) hlam (by linarith)
    (le_max_left _ _)
  obtain ⟨A₂₀, hA₂₀, hcharged⟩ := pilot_rewarded cr hcr
  let A₂ := 6*A₂₀
  have hA₂ : 0 < A₂ := by positivity
  obtain ⟨M₀, hM₀, hcell⟩ := cell_sup
  let R₁ := max R 5
  have hR₁ : 0 ≤ R₁ := hR.trans (le_max_left _ _)
  obtain ⟨cl, A₃, L₃, hcl, hA₃, hL₃, htail⟩ := pilot_tail hf hE₀ hR₁
  let κ := c₁/(8*hi)
  have hκ : 0 < κ := by positivity
  let η := δ*κ/8
  have hη : 0 < η := by positivity
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, 4*A₂*A₃*(8*M/cl*(3/4:ℝ)^k₀) ≤ η := by
    have h1 : Tendsto (fun k : ℕ => 4*A₂*A₃*(8*M/cl*(3/4:ℝ)^k)) atTop
        (nhds (4*A₂*A₃*(8*M/cl*0))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_mul _
    rw [mul_zero, mul_zero] at h1
    exact (h1.eventually_le_const hη).exists
  let C₄ := 64*hi*M₀ + (66*C₁ + 6*A₂ + 4*A₂*A₃*L₃ + 2*A₂*L₃)
  have hC₄ : 0 < C₄ := by unfold C₄; positivity
  let Λ := max 1 (max (4*D₁) (max S₀ (max (1/cl) (C₄/η))))
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hΛD : 4*D₁ ≤ Λ := (le_max_left _ _).trans (le_max_right _ _)
  have hΛS : S₀ ≤ Λ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hΛl : 1/cl ≤ Λ := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hΛC : C₄ ≤ η*Λ := by
    have : C₄/η ≤ Λ := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    rw [div_le_iff₀ hη] at this; linarith
  let L := 2*M₁*(E₀*Λ)^2
  have hEΛ : Λ ≤ E₀*Λ := le_mul_of_one_le_left (by linarith) hE₀
  have hΛ2 : Λ ≤ (E₀*Λ)^2 := by nlinarith
  have hLΛ : Λ ≤ L := by unfold L; nlinarith
  have hL1 : 1 ≤ L := by linarith
  let D := max (L^4) (max D₂ (max hi₁ (4/ρ)))
  have hDL : L^4 ≤ D := le_max_left _ _
  have hDD : D₂ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDh : hi₁ ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDρ : 4/ρ ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let b₀ := 2*A₂+6+4*A₂*k₀
  have hb₀ : 0 < b₀ := by positivity
  refine ⟨κ/(16*M*b₀), D, R₀/4, by positivity, (one_le_pow₀ hL1).trans hDL, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have ht4 : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hwin (δ/2) (by positivity), htail, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (2*hi), ht4.eventually_ge_atTop (E₀/lam),
    ht.eventually_ge_atTop (16*M*b₀/κ), ht.eventually_ge_atTop (1/d₀),
    ht.eventually_ge_atTop (8/γ), ht.eventually_ge_atTop (4/(B-A))]
    with n hwin htail hT1 hThi hnE hTb hTd hTγ hTAB b hb hb' G hG hGn r φ hr hr0 hrε hφ hφR
  obtain ⟨-, hn, -⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ)
  have hT' : 0 < T := by linarith
  have hLL : L ≤ L^4 := le_self_pow₀ hL1 (by norm_num)
  have hDG {x : ℝ} (hx : x ≤ D) : x*T ≤ G :=
    (mul_le_mul_of_nonneg_right hx hT'.le).trans hG
  have hTG : T ≤ G := by have := hDG (hL1.trans (hLL.trans hDL)); linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have htie := critical_tie_mul hE₀ hn1 hG0 hGn
  have hqL : L^2 ≤ criticalSize n G := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (criticalSize_pos hn1 hG0).le ?_
    rw [criticalSize_pow, le_div_iff₀ hn0, hn]
    calc (L^2)^5*T^3 = L^10*T^3 := by ring
      _ ≤ L^12*T^3 := by gcongr; linarith
      _ = (L^4*T)^3 := by ring
      _ ≤ _ := by gcongr; exact hDG hDL
  have hlq : 1 ≤ cl*criticalSize n G := by
    have h1 : L ≤ L^2 := le_self_pow₀ hL1 (by norm_num)
    have h2 : 1/cl ≤ criticalSize n G := by linarith
    rw [div_le_iff₀ hcl] at h2; linarith
  have hGlam : (G:ℝ) ≤ lam*n := by
    rw [div_le_iff₀ hlam] at hnE
    calc (G:ℝ) ≤ E₀*(n:ℝ)^(3/4:ℝ) := hGn
      _ ≤ ((n:ℝ)^(1/4:ℝ)*lam)*(n:ℝ)^(3/4:ℝ) := by gcongr
      _ = lam*((n:ℝ)^(1/4:ℝ)*(n:ℝ)^(3/4:ℝ)) := by ring
      _ = lam*n := by rw [← rpow_add hn0]; norm_num
  have hGle : G ≤ n := by
    have : (G:ℝ) ≤ n := hGlam.trans (mul_le_of_le_one_left hn0.le hlam1)
    exact_mod_cast this
  obtain ⟨O', hO'm, hO', hO'v⟩ := flat_small hr hr0 hθ hA0.le hAB hB1.le
    (hrε.trans (by linarith : R₀/4 ≤ R₀))
  obtain ⟨E, -, hEp, hE⟩ := hwin G (hDG hDD) O' hO'm (hO'v.trans hR₀o)
  obtain ⟨Q, w⟩ := scale_exists_mul hE₀ hT1 hn hTG htie hΛ1 hM₁ hα hαM hqL
  change Scale n G Q T Λ M α at w
  have hQ : 0 < Q := by have := w.two; omega
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  let d : Walker := ⟨gridTime f G, n, G, Q, √((n:ℝ)/G)*√(Q:ℝ), α*((n:ℝ)/G^2*(Q:ℝ)^2),
    if 0 < a₀ then 1 else -1, ENNReal.ofReal cr⟩
  have hd : d.Good lam hi := by
    refine hgood d (gridClock hf sp.upper hn1 hG0) hQ ?_ w.low ?_ w.long ?_ le_rfl rfl
    · change (if 0 < a₀ then (1:ℝ) else -1) = 1 ∨ (if 0 < a₀ then (1:ℝ) else -1) = -1
      split <;> simp
    · refine w.high.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
      exact mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    · exact hΛS.trans w.height
  obtain ⟨Kc, hKi, hK0, hKm, hKa⟩ := hcell hf sp n G hn1 hG0 (hThi.trans hTG) hGlam
  let ψf (i : (Fin (2^b) → ℕ) × Finset ℕ) (x : ℝ) := φ x + profileFun b i.1 x
  let Nf (i : (Fin (2^b) → ℕ) × Finset ℕ) := Allowed A B (O ∪ O') G Q b i.2
  obtain ⟨Z, hZi, hZ0, hZm, hZa⟩ := hcharged hf d hd rfl hGle rfl (family b) ψf Nf
    (family_nonempty b) fun i _ => hφ.add (blockFun_sqInt b _)
  obtain ⟨K, V, hKL, hVi, hV0, hVm, hVa⟩ := htail b hb hb' G hTG hGn hGle hlq φ hφ
    (hφR.trans (le_max_left _ _))
  set Rr := √(T*G/Q)
  have hRr : 0 < Rr := by positivity
  set μ := iidLaw (densLaw f) n
  let F₁ (X : Fin n → ℝ) := 64*hi*(∑ e ∈ Finset.range G, Kc e X)/(Q:ℝ)^2
  let F₂ := 64*(C₁*T)/(Q:ℝ)^2
  let F₃ (X : Fin n → ℝ) := 2*Z X/(Q:ℝ)
  let F₄ := 2*(C₁*T)
  let F₅ (X : Fin n → ℝ) := 4*A₂*∑ k ∈ Finset.Ico k₀ K, V k X
  let Φ (X : Fin n → ℝ) := F₁ X + F₃ X + F₅ X + (F₂ + F₄ + 2*A₂*K)
  have i1 : Integrable F₁ μ := ((integrable_finsetSum _ fun e _ => hKi e).const_mul _).div_const _
  have i3 : Integrable F₃ μ := (hZi.const_mul 2).div_const _
  have i5 : Integrable F₅ μ := (integrable_finsetSum _ fun k _ => hVi k).const_mul _
  have hΦi : Integrable Φ μ := ((i1.add i3).add i5).add (integrable_const _)
  have hΦ0 (X) : 0 ≤ Φ X := by
    have h1 := Finset.sum_nonneg fun e (_ : e ∈ Finset.range G) => hK0 e X
    have h2 := Finset.sum_nonneg fun k (_ : k ∈ Finset.Ico k₀ K) => hV0 k X
    have h4 := hZ0 X
    simp only [Φ, F₁, F₂, F₃, F₄, F₅]; positivity
  have hΦe : ∫ X, Φ X ∂μ = 64*(hi*(∑ e ∈ Finset.range G, ∫ X, Kc e X ∂μ)/(Q:ℝ)^2) +
      64*(C₁*T)/(Q:ℝ)^2 + 2*(∫ X, Z X ∂μ)/(Q:ℝ) + 2*(C₁*T) +
      4*A₂*(∑ k ∈ Finset.Ico k₀ K, ∫ X, V k X ∂μ) + 2*A₂*K := by
    have e1 := integral_add ((i1.add i3).add i5) (integrable_const (μ := μ) (F₂ + F₄ + 2*A₂*(K:ℝ)))
    have e2 := integral_add (i1.add i3) i5
    have e3 := integral_add i1 i3
    have j1 : ∫ X, F₁ X ∂μ = 64*(hi*(∑ e ∈ Finset.range G, ∫ X, Kc e X ∂μ)/(Q:ℝ)^2) := by
      simp only [F₁]
      rw [integral_div, integral_const_mul, integral_finsetSum _ fun e _ => hKi e]; ring
    have j3 : ∫ X, F₃ X ∂μ = 2*(∫ X, Z X ∂μ)/(Q:ℝ) := by
      simp only [F₃]; rw [integral_div, integral_const_mul]
    have j5 : ∫ X, F₅ X ∂μ = 4*A₂*(∑ k ∈ Finset.Ico k₀ K, ∫ X, V k X ∂μ) := by
      simp only [F₅]; rw [integral_const_mul, integral_finsetSum _ fun k _ => hVi k]
    have j6 : ∫ _, (F₂ + F₄ + 2*A₂*(K:ℝ)) ∂μ = F₂ + F₄ + 2*A₂*K := by
      rw [integral_const, probReal_univ, one_smul]
    have e4 : ∫ X, Φ X ∂μ = ∫ X, F₁ X ∂μ + ∫ X, F₃ X ∂μ + ∫ X, F₅ X ∂μ +
        ∫ _, (F₂ + F₄ + 2*A₂*(K:ℝ)) ∂μ :=
      e1.trans (congrArg (· + _) (e2.trans (congrArg (· + _) e3)))
    rw [e4, j1, j3, j5, j6]
    simp only [F₂, F₄]; ring
  have hsT := mul_self_sqrt hT'.le
  have hs1 : 1 ≤ √T := one_le_sqrt.mpr hT1
  have hΦm : ∫ X, Φ X ∂μ ≤ δ/2*(κ*Rr/2) := by
    rw [hΦe]
    refine (error_mean (R := Rr) (T := T) (Λ := Λ) (GQ := (G:ℝ)/(Q:ℝ)^2) (M₀ := M₀) (C₁ := C₁)
      (A₃ := A₃) (L := L₃) (ρ := 8*M/cl*(3/4:ℝ)^k₀) (η := η) hQ' (by linarith) hM₀ hC₁.le hA₂.le
      hT'.le (by linarith) ?_ le_rfl (by positivity) ?_ ?_ ?_ w.cells w.time hA₃ hL₃ hk₀ hΛC
      hRr.le).trans (le_of_eq (by unfold η; ring))
    · have h1 : ∑ e ∈ Finset.range G, ∫ X, Kc e X ∂μ ≤ G*M₀ := by
        refine (Finset.sum_le_sum fun e _ => hKm e).trans ?_
        simp
      have : 0 < hi := by linarith
      calc _ ≤ hi*(G*M₀)/(Q:ℝ)^2 := by gcongr
        _ = _ := by ring
    · refine hZm.trans ?_
      have hlog : 1+log (n:ℝ) ≤ 3*T := by
        have : log (n:ℝ) ≤ 3*(T-1) := by
          rw [hn, log_pow]; push_cast
          linarith [log_le_sub_one_of_pos hT']
        linarith
      have hcard := family_card hb'
      change A₂₀*Q*(1+log (n:ℝ)+log (family b).card) ≤ _
      calc _ ≤ A₂₀*Q*(18*T) := by gcongr; linarith
        _ = _ := by unfold A₂; ring
    · calc _ ≤ ∑ k ∈ Finset.Ico k₀ K, A₃*(gridOrder n G/cl*(1/√((2:ℝ)^k)) + √T) :=
            Finset.sum_le_sum fun k _ => hVm k
        _ = A₃*(gridOrder n G/cl*∑ k ∈ Finset.Ico k₀ K, 1/√((2:ℝ)^k) + (K-k₀:ℕ)*√T) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
        _ ≤ A₃*(2*M*Rr/cl*(4*(3/4:ℝ)^k₀) + L₃*√T*√T) := by
          have h2 := root_tail k₀ K
          have h3 : ((K-k₀:ℕ):ℝ) ≤ K := by exact_mod_cast Nat.sub_le _ _
          have h4 := h3.trans hKL
          have h5 := w.order
          have h6 : 0 ≤ ∑ k ∈ Finset.Ico k₀ K, 1/√((2:ℝ)^k) :=
            Finset.sum_nonneg fun _ _ => by positivity
          gcongr
        _ = _ := by rw [mul_assoc L₃, hsT]; ring
    · refine hKL.trans (mul_le_mul_of_nonneg_left ?_ hL₃)
      nlinarith
  obtain ⟨W, hW, hWX⟩ := good_set hEp hΦi hΦ0 (by positivity : 0 < κ*Rr/2) hΦm
    (((hKa.and hZa).and hVa).and (hf.reg n))
  refine ⟨W, hW, fun X hXW a ha haε p hp hpφ => ?_⟩
  obtain ⟨hXE, hΦX, ⟨⟨hK, hZX⟩, hVX⟩, hX⟩ := hWX X hXW
  obtain ⟨P, hP, hcount, hstrict⟩ := min_no_empty hp.cont X hG0
  obtain ⟨m, t, s⟩ := hP.1.gridSeq hG0
  have hm := seq_le_twice s hG0 X hstrict
  have hm' : (m:ℝ) ≤ 2*gridMinOf p G X + 1 := by rw [hcount]; exact_mod_cast hm
  have hψR : ∫ x in (0:ℝ)..1, (r x + blockFun b a x)^2 ≤ R₀ := by
    have h1 := sq_add_le hr (blockFun_sqInt b a) (zero_le_one (α := ℝ))
    have h2 := blockFun_mean haε
    linarith
  have hS := hE X hXE
  obtain ⟨C, hC, hCl⟩ := hS.cheap
  have hloss := hp.loss_small hf.toDens hG0 hP hC hCl
    ((mul_le_mul_of_nonneg_left hψR (by norm_num)).trans hR₀c)
  have hin := S.inside n X P hP.1.free hloss
  obtain ⟨mk, I, hMk⟩ := marks_exist (κ' := κ') S hf.toDens ha₀ hp hT' hn hG0 (by
      rw [div_le_iff₀ hd₀] at hTd
      have : T ≤ T^2 := le_self_pow₀ hT1 (by norm_num)
      nlinarith) (by
      rw [div_le_iff₀ hγ] at hTγ
      rw [div_le_iff₀ hT']; linarith) (by
      rw [mul_div_assoc', div_le_one hG']; exact hDG hDh) (by
      have := hDG hDρ
      rw [div_mul_eq_mul_div, div_le_iff₀ hρ] at this
      rw [div_le_iff₀ hG']; linarith) (by
      rw [div_le_iff₀ (by linarith)] at hTAB
      rw [div_le_iff₀ hT']; linarith) hS hκe hκe1 hψR hR₀c hR₀w' hP hκ' (min_le_left _ _)
      (min_le_right _ _)
  -- the member of the family
  have ha1 : ∑ i ∈ Finset.range (2^b), a i ^ 2 ≤ 1*2^b :=
    haε.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨pr, hpr, hprle, hprsq⟩ := exists_profile b (K := 5*2^b) ha1 (by push_cast; norm_num)
  let Sa := (Finset.range (2^b)).filter fun j => a j ≤ θ
  have hfam : (pr, Sa) ∈ family b :=
    Finset.mem_product.mpr ⟨hpr, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have hpψ : SlopeBound (ψf (pr, Sa)) p := hpφ.mono (hφ.add (blockFun_sqInt b a))
    (hφ.add (blockFun_sqInt b _)) fun x hx => add_le_add le_rfl (hprle x hx)
  have hcalm : Calm g a₀ A B (O ∪ O') := fun y hy => S.calm y fun h => hy (mem_union_left _ h)
  have hsafe (i : ℕ) (hi' : i < m) (hNi : Nf (pr, Sa) (t i) (t (i+1))) :
      SafeBin d X (t i) (t (i+1)) := by
    have hbin := s.mem i hi'
    obtain ⟨e, he, h1, h2⟩ := hNi.1
    have h3 := he.inside hG0 hin hbin w.two h1 h2
    have h4 := (hP.1.proper _ hbin).2.1
    refine hp.safe hf.toDens (d := d) hP hn1 hG0 hQ ha₀ rfl le_rfl hbin
      (he.near hf.toDens hcalm hG0 hin hbin w.two h1 h2) ?_
    have h5 := allowed_mean (a := a) hr hG0 w.two (fun y hy => hO' y fun h => hy (show y ∈ O ∪ O' from .inr h))
      (fun j hj => (Finset.mem_filter.mp hj).2) hNi h3.1 h3.2 h4.le
    refine h5.trans (le_of_eq ?_)
    change 2*(|a₀|/64)*_ = _
    ring
  have hN (i : ℕ) (hi' : i < m) (e : ℕ) (he : mk e) (h1 : t i+Q ≤ e) (h2 : e+Q ≤ t (i+1)) :
      Nf (pr, Sa) (t i) (t (i+1)) ∧ Finset.Ico (t i) (t (i+1)) ⊆ I :=
    ⟨hMk.allowed hr hr0 ha hT' hb hb' hθ.le hκe2 (s.mem i hi') (hP.1.proper _ (s.mem i hi')).2.2
      he w.two h1 h2, (hMk.bins _ _ e Q (s.mem i hi') he w.two h1 h2).1⟩
  have hst := hMk.many (√((n:ℝ)/G)*√(Q:ℝ)/4) (by linarith [w.height]) (by linarith [w.height'])
  set lv := ∑ j ∈ Finset.range (m-1), lev (ψf (pr, Sa)) lam 1 n G (t j) (t (j+2)) with hlv
  have hch (dir : Bool) : (rewarded d (Nf (pr, Sa)) X (times f X) m t dir:ℝ) ≤
      Z X + A₂*d.Q*(m+lv) := by
    refine (hZX _ hfam p hp.cont hpψ P hP m t s hsafe dir).trans ?_
    have h1 : A₂₀ ≤ A₂ := by unfold A₂; linarith
    change Z X + A₂₀*Q*(m+(lv:ℝ)) ≤ Z X + A₂*Q*(m+(lv:ℝ))
    gcongr
  have hlvV := hVX _ (hprsq.trans (mul_le_mul_of_nonneg_right
    (le_trans (by norm_num) (le_max_right R 5)) (by positivity))) p hp.cont hpψ P hP m t s k₀
  have hpath := pilot_path (d := d) (k₀ := k₀) (K := K) (V := fun k => V k X) (lv := lv)
    (Kc := fun e => Kc e X) (p := mk) (N := Nf (pr, Sa)) hf sp hi1 hMhi w hd rfl rfl hA₂ hX.mem hP s
    hst hN hMk.sub hMk.mem hK (fun e => hK0 e X) hMk.loss hch hlvV
  have hp' : κ*Rr ≤ Φ X + b₀*(m+1) := by
    refine hpath.trans (le_of_eq ?_)
    simp only [Φ, F₁, F₂, F₃, F₄, F₅, b₀, d]; ring
  have h1 : κ*Rr/2 ≤ b₀*(2*gridMinOf p G X + 2) := by
    have : b₀*((m:ℝ)+1) ≤ b₀*(2*gridMinOf p G X + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hb₀.le
    linarith
  have h2 := w.order
  have hTJ := le_gridOrder hn1 hG0 hT' hn hTG
  have h3 : 16*M*b₀ ≤ κ*gridOrder n G := by
    rw [div_le_iff₀ hκ] at hTb
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h4 : κ*gridOrder n G ≤ κ*(2*M*Rr) := by gcongr
  have h5 : M*(κ*Rr/2) ≤ M*(b₀*(2*gridMinOf p G X + 2)) := by gcongr
  linarith

end OracleCount.PilotLower
