module

public import GridH1.CellSup
public import GridH1.LowerPath
public import GridH1.StripEvent

/-! # The lower bound in probability for G at least a large multiple of n^{1/3} -/

open MeasureTheory Set Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {lam : ℝ}

theorem _root_.OracleCount.Spot.widen {lo hi hi' A B : ℝ} (s : Spot f lo hi A B) (h : hi ≤ hi') :
    Spot f lo hi' A B :=
  ⟨s.left, s.lt, s.right, s.pos, s.lower, fun x hx => (s.upper x hx).trans h⟩

/-- The mean of the error terms is a small part of the final order. -/
theorem error_mean {R T Λ GQ E₁ E₂ E₃ Vs K hi M₀ C₁ A₂ A₃ L ρ η Q : ℝ} (hQ : 1 ≤ Q)
    (hhi : 0 ≤ hi) (hM₀ : 0 ≤ M₀) (hC₁ : 0 ≤ C₁) (hA₂ : 0 ≤ A₂) (hT : 0 ≤ T) (hΛ : 0 < Λ)
    (h1 : E₁ ≤ hi*M₀*GQ) (h2 : E₂ ≤ C₁*T) (h20 : 0 ≤ E₂) (h3 : E₃ ≤ 3*A₂*Q*T)
    (h4 : Vs ≤ A₃*(ρ*R + L*T)) (h5 : K ≤ L*T) (hGQ : Λ*GQ ≤ R) (hTR : Λ*T ≤ R)
    (hA₃ : 0 ≤ A₃) (hL : 0 ≤ L) (hρ : 4*A₂*A₃*ρ ≤ η)
    (hη : 64*hi*M₀ + (66*C₁ + 6*A₂ + 4*A₂*A₃*L + 2*A₂*L) ≤ η*Λ) (hR : 0 ≤ R) :
    64*E₁ + 64*E₂/Q^2 + 2*E₃/Q + 2*E₂ + 4*A₂*Vs + 2*A₂*K ≤ 2*η*R := by
  have hQ0 : 0 < Q := by linarith
  have a1 : 64*E₂/Q^2 ≤ 64*(C₁*T) := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ Q^2 := one_le_pow₀ hQ
    have : 0 ≤ C₁*T := by positivity
    nlinarith
  have a2 : 2*E₃/Q ≤ 6*A₂*T := by
    rw [div_le_iff₀ hQ0]; linarith
  have a3 : 4*A₂*Vs ≤ 4*A₂*(A₃*(ρ*R + L*T)) := by gcongr
  have a4 : 2*A₂*K ≤ 2*A₂*(L*T) := by gcongr
  have a5 : 4*A₂*A₃*ρ*R ≤ η*R := by gcongr
  have b1 : GQ ≤ R/Λ := by rw [le_div_iff₀ hΛ]; linarith
  have b2 : T ≤ R/Λ := by rw [le_div_iff₀ hΛ]; linarith
  have b3 : 64*hi*M₀*GQ ≤ 64*hi*M₀*(R/Λ) := by gcongr
  have b4 : (66*C₁ + 6*A₂ + 4*A₂*A₃*L + 2*A₂*L)*T ≤
      (66*C₁ + 6*A₂ + 4*A₂*A₃*L + 2*A₂*L)*(R/Λ) := by gcongr
  have b5 : (64*hi*M₀ + (66*C₁ + 6*A₂ + 4*A₂*A₃*L + 2*A₂*L))*(R/Λ) ≤ η*Λ*(R/Λ) := by gcongr
  have b6 : η*Λ*(R/Λ) = η*R := by field_simp
  linarith

set_option maxHeartbeats 2000000 in
theorem lower_coarse (hf : PosDens f g lam) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hV : VisitBound f g) {δ : ℝ} (hδ : 0 < δ) : ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*gridOrder n G} ≤ δ := by
  have hprob := hf.prob
  have hlam := hf.pos
  have hlam1 := hf.lam_le_one
  obtain ⟨a, p, c₁, D₁, ha, hc₁, hD₁, hstrip⟩ := strip_event hf.toDens hne
  have ha' := abs_pos.mpr ha
  let α := |a|/4
  have hα : 0 < α := by positivity
  let M := 1+8/|a|
  have hM : 1 ≤ M := by have : 0 < 8/|a| := by positivity
                        unfold M; linarith
  have hαM : 2 ≤ α*M := by
    have : α*M = |a|/4+2 := by unfold α M; field_simp; ring
    rw [this]; linarith
  obtain ⟨hi₀, sp₀⟩ := hf.spot
  let hi := max hi₀ (2*M)
  have hMhi : 2*M ≤ hi := le_max_right _ _
  have hi1 : 1 ≤ hi := by linarith
  have sp : Spot f lam hi 0 1 := sp₀.widen (le_max_left _ _)
  obtain ⟨cr, S₀, hcr, hS₀, hgood⟩ := reward_mean lam hi (max 1 (4*α*M^2)) hlam (by linarith)
    (le_max_left _ _)
  obtain ⟨A₂, hA₂, hcharged⟩ := rewarded_bound cr hcr
  obtain ⟨M₀, hM₀, hcell⟩ := cell_sup
  obtain ⟨A₃, L₃, hA₃, hL₃, htail⟩ := level_tail hf hV
  let C₁ := 4*(∫ x in (0:ℝ)..1, g x ^ 2) + 4
  have hC₁ : 0 < C₁ := by
    have := intervalIntegral.integral_nonneg_of_forall (μ := volume) (zero_le_one' ℝ)
      fun x => sq_nonneg (g x)
    unfold C₁; positivity
  let κ := c₁/(8*hi)
  have hκ : 0 < κ := by positivity
  let η := δ*κ/8
  have hη : 0 < η := by positivity
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, 4*A₂*A₃*(8*M/lam*(3/4:ℝ)^k₀) ≤ η := by
    have h1 : Tendsto (fun k : ℕ => 4*A₂*A₃*(8*M/lam*(3/4:ℝ)^k)) atTop
        (nhds (4*A₂*A₃*(8*M/lam*0))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_mul _
    rw [mul_zero, mul_zero] at h1
    exact (h1.eventually_le_const hη).exists
  let C₄ := 64*hi*M₀ + (66*C₁ + 6*A₂ + 4*A₂*A₃*L₃ + 2*A₂*L₃)
  have hC₄ : 0 < C₄ := by unfold C₄; positivity
  let Λ := max 1 (max (4*D₁) (max S₀ (max (1/lam) (C₄/η))))
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hΛD : 4*D₁ ≤ Λ := (le_max_left _ _).trans (le_max_right _ _)
  have hΛS : S₀ ≤ Λ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hΛl : 1/lam ≤ Λ := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hΛC : C₄ ≤ η*Λ := by
    have : C₄/η ≤ Λ := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    rw [div_le_iff₀ hη] at this; linarith
  let L := 2*M*Λ^2
  have hΛ2 : Λ ≤ Λ^2 := by nlinarith
  have hLΛ : Λ ≤ L := by unfold L; nlinarith
  have hL1 : 1 ≤ L := by linarith
  let b₀ := 2*A₂+6+4*A₂*k₀
  have hb₀ : 0 < b₀ := by positivity
  refine ⟨κ/(16*M*b₀), L^4, by positivity, one_le_pow₀ hL1, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hstrip (δ/2) (by positivity), htail, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (2*hi), ht.eventually_ge_atTop (1/lam^4),
    ht.eventually_ge_atTop (16*M*b₀/κ)] with n hstr htail hT1 hThi hTlam hTb G hG hGn
  obtain ⟨-, hn, -⟩ := cube_scale n
  have hG4 : (G:ℝ)^4 ≤ (n:ℝ)^3 := by
    calc _ ≤ ((n:ℝ)^(3/4:ℝ))^4 := by gcongr
      _ = _ := by rw [← rpow_mul_natCast (by positivity), ← rpow_natCast]; norm_num
  set T := (n:ℝ)^(1/3:ℝ)
  have hT' : 0 < T := by linarith
  have hLL : L ≤ L^4 := le_self_pow₀ hL1 (by norm_num)
  have hDG {x : ℝ} (hx : x ≤ L) : x*T ≤ G :=
    (mul_le_mul_of_nonneg_right (hx.trans hLL) hT'.le).trans hG
  have hTG : T ≤ G := by have := hDG hL1; linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hqL : L^2 ≤ criticalSize n G := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (criticalSize_pos hn1 hG0).le ?_
    rw [criticalSize_pow, le_div_iff₀ hn0, hn]
    calc (L^2)^5*T^3 = L^10*T^3 := by ring
      _ ≤ L^12*T^3 := by gcongr <;> first | linarith | norm_num
      _ = (L^4*T)^3 := by ring
      _ ≤ _ := by gcongr
  have hlq : 1 ≤ lam*criticalSize n G := by
    have h1 : L ≤ L^2 := le_self_pow₀ hL1 (by norm_num)
    have h2 : 1/lam ≤ criticalSize n G := by linarith
    rw [div_le_iff₀ hlam] at h2; linarith
  have hGlam : (G:ℝ) ≤ lam*n := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (hG4.trans ?_)
    rw [div_le_iff₀ (by positivity)] at hTlam
    have h1 : 1 ≤ lam^4*n := by
      rw [hn]
      have : T ≤ T^3 := le_self_pow₀ hT1 (by norm_num)
      calc 1 ≤ T*lam^4 := hTlam
        _ ≤ T^3*lam^4 := by gcongr
        _ = _ := by ring
    calc (n:ℝ)^3 = 1*n^3 := (one_mul _).symm
      _ ≤ (lam^4*n)*n^3 := by gcongr
      _ = _ := by ring
  have hGle : G ≤ n := by
    have : (G:ℝ) ≤ n := hGlam.trans (mul_le_of_le_one_left hn0.le hlam1)
    exact_mod_cast this
  obtain ⟨E, -, hEp, hE⟩ := hstr G (hDG (by linarith))
  obtain ⟨Q, w⟩ := scale_exists hT1 hn hTG hG4 hΛ1 hM hα hαM hqL
  have hQ : 0 < Q := by have := w.two; omega
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  let N (u v : ℕ) : Prop := ∃ e, p G e ∧ u+Q ≤ e ∧ e+Q ≤ v
  let d : Walker := ⟨gridTime f G, n, G, Q, √((n:ℝ)/G)*√(Q:ℝ), α*((n:ℝ)/G^2*(Q:ℝ)^2),
    if 0 < a then 1 else -1, ENNReal.ofReal cr⟩
  have hd : d.Good lam hi := by
    refine hgood d (gridClock hf sp.upper hn1 hG0) hQ ?_ w.low ?_ w.long ?_ le_rfl rfl
    · change (if 0 < a then (1:ℝ) else -1) = 1 ∨ (if 0 < a then (1:ℝ) else -1) = -1
      split <;> simp
    · refine w.high.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
      exact mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    · exact hΛS.trans w.height
  obtain ⟨Kc, hKi, hK0, hKm, hKa⟩ := hcell hf sp n G hn1 hG0 (hThi.trans hTG) hGlam
  obtain ⟨D₀, -, hD0, hDi, hDm, hDa⟩ := grid_cheap_all (n := n) (G := G) hf.toDens hT1 hn hTG
  obtain ⟨Z, hZi, hZ0, hZm, hZa⟩ := hcharged hf d hd rfl hGle rfl N
  obtain ⟨K, V, hKL, hVi, hV0, hVm, hVa⟩ := htail G hTG hGn hlq
  set R := √(T*G/Q)
  have hR : 0 < R := by positivity
  set μ := iidLaw (densLaw f) n
  let F₁ (X : Fin n → ℝ) := 64*hi*(∑ e ∈ Finset.range G, Kc e X)/(Q:ℝ)^2
  let F₂ (X : Fin n → ℝ) := 64*D₀ X/(Q:ℝ)^2
  let F₃ (X : Fin n → ℝ) := 2*Z X/(Q:ℝ)
  let F₄ (X : Fin n → ℝ) := 2*D₀ X
  let F₅ (X : Fin n → ℝ) := 4*A₂*∑ k ∈ Finset.Ico k₀ K, V k X
  let Φ (X : Fin n → ℝ) := F₁ X + F₂ X + F₃ X + F₄ X + F₅ X + 2*A₂*K
  have i1 : Integrable F₁ μ := ((integrable_finsetSum _ fun e _ => hKi e).const_mul _).div_const _
  have i2 : Integrable F₂ μ := (hDi.const_mul 64).div_const _
  have i3 : Integrable F₃ μ := (hZi.const_mul 2).div_const _
  have i4 : Integrable F₄ μ := hDi.const_mul 2
  have i5 : Integrable F₅ μ := (integrable_finsetSum _ fun k _ => hVi k).const_mul _
  have hΦi : Integrable Φ μ :=
    ((((i1.add i2).add i3).add i4).add i5).add (integrable_const _)
  have hΦ0 (X) : 0 ≤ Φ X := by
    have h1 := Finset.sum_nonneg fun e (_ : e ∈ Finset.range G) => hK0 e X
    have h2 := Finset.sum_nonneg fun k (_ : k ∈ Finset.Ico k₀ K) => hV0 k X
    have h3 := hD0 X
    have h4 := hZ0 X
    simp only [Φ, F₁, F₂, F₃, F₄, F₅]; positivity
  have hΦe : ∫ X, Φ X ∂μ = 64*(hi*(∑ e ∈ Finset.range G, ∫ X, Kc e X ∂μ)/(Q:ℝ)^2) +
      64*(∫ X, D₀ X ∂μ)/(Q:ℝ)^2 + 2*(∫ X, Z X ∂μ)/(Q:ℝ) + 2*(∫ X, D₀ X ∂μ) +
      4*A₂*(∑ k ∈ Finset.Ico k₀ K, ∫ X, V k X ∂μ) + 2*A₂*K := by
    have e1 := integral_add ((((i1.add i2).add i3).add i4).add i5)
      (integrable_const (μ := μ) (2*A₂*(K:ℝ)))
    have e2 := integral_add (((i1.add i2).add i3).add i4) i5
    have e3 := integral_add ((i1.add i2).add i3) i4
    have e4 := integral_add (i1.add i2) i3
    have e5 := integral_add i1 i2
    have j1 : ∫ X, F₁ X ∂μ = 64*(hi*(∑ e ∈ Finset.range G, ∫ X, Kc e X ∂μ)/(Q:ℝ)^2) := by
      simp only [F₁]
      rw [integral_div, integral_const_mul, integral_finsetSum _ fun e _ => hKi e]; ring
    have j2 : ∫ X, F₂ X ∂μ = 64*(∫ X, D₀ X ∂μ)/(Q:ℝ)^2 := by
      simp only [F₂]; rw [integral_div, integral_const_mul]
    have j3 : ∫ X, F₃ X ∂μ = 2*(∫ X, Z X ∂μ)/(Q:ℝ) := by
      simp only [F₃]; rw [integral_div, integral_const_mul]
    have j4 : ∫ X, F₄ X ∂μ = 2*(∫ X, D₀ X ∂μ) := by simp only [F₄]; rw [integral_const_mul]
    have j5 : ∫ X, F₅ X ∂μ = 4*A₂*(∑ k ∈ Finset.Ico k₀ K, ∫ X, V k X ∂μ) := by
      simp only [F₅]; rw [integral_const_mul, integral_finsetSum _ fun k _ => hVi k]
    have j6 : ∫ _, 2*A₂*(K:ℝ) ∂μ = 2*A₂*K := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← j1, ← j2, ← j3, ← j4, ← j5, ← j6]
    refine e1.trans (congrArg (· + _) (e2.trans (congrArg (· + _) (e3.trans
      (congrArg (· + _) (e4.trans (congrArg (· + _) e5)))))))
  have hsT := mul_self_sqrt hT'.le
  have hs1 : 1 ≤ √T := one_le_sqrt.mpr hT1
  have hΦm : ∫ X, Φ X ∂μ ≤ δ/2*(κ*R/2) := by
    rw [hΦe]
    refine (error_mean (R := R) (T := T) (Λ := Λ) (GQ := (G:ℝ)/(Q:ℝ)^2) (M₀ := M₀) (C₁ := C₁)
      (A₃ := A₃) (L := L₃) (ρ := 8*M/lam*(3/4:ℝ)^k₀) (η := η) hQ' (by linarith) hM₀ hC₁.le hA₂.le
      hT'.le (by linarith) ?_ hDm (integral_nonneg hD0) ?_ ?_ ?_ w.cells w.time hA₃ hL₃ hk₀ hΛC
      hR.le).trans (le_of_eq (by unfold η; ring))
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
      change A₂*Q*(1+log (n:ℝ)) ≤ _
      calc _ ≤ A₂*Q*(3*T) := by gcongr
        _ = _ := by ring
    · calc _ ≤ ∑ k ∈ Finset.Ico k₀ K, A₃*(gridOrder n G/lam*(1/√((2:ℝ)^k)) + √T) :=
            Finset.sum_le_sum fun k _ => hVm k
        _ = A₃*(gridOrder n G/lam*∑ k ∈ Finset.Ico k₀ K, 1/√((2:ℝ)^k) + (K-k₀:ℕ)*√T) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
        _ ≤ A₃*(2*M*R/lam*(4*(3/4:ℝ)^k₀) + L₃*√T*√T) := by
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
  refine dens_markov hf.toDens hEp hΦi hΦ0 (by positivity : 0 < κ*R/2) hΦm ?_
  filter_upwards [hKa, hZa, hVa, hf.reg n] with X hK hZX hVX hX hXE hΦX
  obtain ⟨B, hB, hcount, hstrict⟩ := min_no_empty hf.cont X hG0
  obtain ⟨m, t, s⟩ := hB.1.gridSeq hG0
  have hm := seq_le_twice s hG0 X hstrict
  have hm' : (m:ℝ) ≤ 2*gridMinOf f G X + 1 := by rw [hcount]; exact_mod_cast hm
  obtain ⟨C, hC, hCl⟩ := hDa X
  have hloss : (n:ℝ)*lossOf f X B ≤ D₀ X :=
    (mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont hB hC) hn0.le).trans hCl
  obtain ⟨hslope, hcnt⟩ := hE X hXE B hB
  have hst := hcnt (√((n:ℝ)/G)*√(Q:ℝ)/4) (by linarith [w.height]) (by linarith [w.height'])
  have hsafe (i : ℕ) (hi' : i < m) (hNi : N (t i) (t (i+1))) : SafeBin d X (t i) (t (i+1)) := by
    obtain ⟨e, he, h1, h2⟩ := hNi
    exact safe_of_slope hf.toDens (d := d) hB hn1 hG0 hQ ha rfl le_rfl (s.mem i hi')
      (hslope _ _ e Q (s.mem i hi') he w.two h1 h2)
  have hp := lower_path (d := d) (k₀ := k₀) (K := K) (V := fun k => V k X)
    (Kc := fun e => Kc e X) (p := p G) (N := N) hf sp hi1 hMhi w hd rfl rfl hA₂ hX.mem hB s hst
    (fun i _ e he h1 h2 => ⟨e, he, h1, h2⟩) hK (fun e => hK0 e X) hloss
    (fun dir => hZX B hB m t s hsafe dir) (hVX B hB m t s k₀)
  have hp' : κ*R ≤ Φ X + b₀*(m+1) := hp
  have h1 : κ*R/2 ≤ b₀*(2*gridMinOf f G X + 2) := by
    have : b₀*((m:ℝ)+1) ≤ b₀*(2*gridMinOf f G X + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hb₀.le
    linarith
  have h2 := w.order
  have hTJ := le_gridOrder hn1 hG0 hT' hn hTG
  have h3 : 16*M*b₀ ≤ κ*gridOrder n G := by
    rw [div_le_iff₀ hκ] at hTb
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h4 : κ*gridOrder n G ≤ κ*(2*M*R) := by gcongr
  have h5 : M*(κ*R/2) ≤ M*(b₀*(2*gridMinOf f G X + 2)) := by gcongr
  linarith

end OracleCount.GridH1
