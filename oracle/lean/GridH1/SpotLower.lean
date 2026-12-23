module

public import GridH1.LowerCoarse
public import GridH1.SpotClock
public import GridH1.SpotPath

/-! # The lower bound in probability, for a density with zeros

All steps are taken in one interval [A,B] where f is bounded below and f' is close to a constant
other than 0. From outside the interval only the total loss is used. -/

open MeasureTheory Set Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ}

theorem Clock.widen {τ : ℕ → ℝ} {n G : ℕ} {c₁ c₂ c₂' : ℝ} (h : Clock τ n G c₁ c₂) (hc : c₂ ≤ c₂') :
    Clock τ n G c₁ c₂' :=
  { h with high := fun a b hab hb => (h.high a b hab hb).trans (by
      have : (0:ℝ) ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
      gcongr) }

/-- The marked cells lie in [A,B]. -/
theorem SpotAt.inSpot {A B : ℝ} {O : Set ℝ} {G e : ℕ} (h : SpotAt A B O G e)
    (hG : 8/(B-A) ≤ G) (hAB : A < B) : InSpot A B G e := by
  obtain ⟨x, hx, -, -, -, h1, -⟩ := h
  have hd : 0 < B-A := by linarith
  have hG' : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hG
  rw [div_le_iff₀ hd] at hG
  have h2 : 2/(G:ℝ) ≤ (B-A)/4 := by rw [div_le_iff₀ hG']; linarith
  have h3 := abs_le.mp h1
  have e1 : ((e+1:ℕ):ℝ)/G = (e:ℝ)/G + 1/G := by push_cast; ring
  have e2 : 2/(G:ℝ) = 1/G + 1/G := by ring
  exact ⟨by linarith [hx.1, h3.2], by rw [e1]; linarith [hx.2, h3.1]⟩

/-- The mean of the error terms is a small part of the final order. -/
theorem spot_error {R T Λ GQ E₁ E₂ E₃ V hi M₀ C₁ A₂ η Q J M ε : ℝ} (hQ : 1 ≤ Q)
    (hhi : 0 ≤ hi) (hM₀ : 0 ≤ M₀) (hC₁ : 0 ≤ C₁) (hA₂ : 0 ≤ A₂) (hT : 0 ≤ T) (hΛ : 0 < Λ)
    (h1 : E₁ ≤ hi*M₀*GQ) (h2 : E₂ ≤ C₁*T) (h20 : 0 ≤ E₂) (h3 : E₃ ≤ 3*A₂*Q*T)
    (h4 : V ≤ 2*ε*J) (hJ : J ≤ 2*M*R) (hε : 0 ≤ ε) (hεη : 8*A₂*M*ε ≤ η)
    (hGQ : Λ*GQ ≤ R) (hTR : Λ*T ≤ R) (hη : 64*hi*M₀ + (66*C₁ + 6*A₂) ≤ η*Λ) (hR : 0 ≤ R) :
    64*E₁ + 64*E₂/Q^2 + 2*E₃/Q + 2*E₂ + 2*A₂*V ≤ 2*η*R := by
  have h := error_mean (Vs := V/2) (K := 0) (A₃ := 1) (L := 0) (ρ := 2*ε*M) (η := η) hQ hhi hM₀ hC₁
    hA₂ hT hΛ h1 h2 h20 h3 (by nlinarith [mul_le_mul_of_nonneg_left hJ hε]) (by simp) hGQ hTR
    zero_le_one le_rfl (by linarith) (by linarith) hR
  linarith

set_option maxHeartbeats 2000000 in
/-- **The lower bound for G at least a large multiple of n^{1/3}**, without a condition on the
zeros of f. -/
theorem spot_coarse (hf : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*gridOrder n G} ≤ δ := by
  have hprob := hf.prob
  obtain ⟨a, lo, hi₀, A, B, O, c₁, D₁, ha, hA, hB, -, sp₀, hc₁, hD₁, hstrip⟩ := strip_spot hf hne
  have hAB := sp₀.lt
  have hlo := sp₀.pos
  obtain ⟨lam, hi₁, hlam, hlam_lo, hhi₁, hclock⟩ := spotClock_good hf sp₀ hA hB
  have ha' := abs_pos.mpr ha
  let α := |a|/4
  have hα : 0 < α := by positivity
  let M := 1+8/|a|
  have hM : 1 ≤ M := by have : 0 < 8/|a| := by positivity
                        unfold M; linarith
  have hαM : 2 ≤ α*M := by
    have : α*M = |a|/4+2 := by unfold α M; field_simp; ring
    rw [this]; linarith
  let hi := max hi₁ (2*M)
  have hMhi : 2*M ≤ hi := le_max_right _ _
  have hi1 : 1 ≤ hi := by linarith
  have sp : Spot f lo hi A B := sp₀.widen (hhi₁.trans (le_max_left _ _))
  have hlamhi : lam ≤ hi := hlam_lo.trans ((sp.lower A ⟨le_rfl, hAB.le⟩).trans
    (sp.upper A ⟨le_rfl, hAB.le⟩))
  obtain ⟨cr, S₀, hcr, hS₀, hgood⟩ := reward_mean lam hi (max 1 (4*α*M^2)) hlam hlamhi
    (le_max_left _ _)
  obtain ⟨A₂, hA₂, hcharged⟩ := spot_rewarded cr lam hi hcr hlam hlamhi
  obtain ⟨M₀, hM₀, hcell⟩ := cell_sup_spot
  let C₁ := 4*(∫ x in (0:ℝ)..1, g x ^ 2) + 4
  have hC₁ : 0 < C₁ := by
    have := intervalIntegral.integral_nonneg_of_forall (μ := volume) (zero_le_one' ℝ)
      fun x => sq_nonneg (g x)
    unfold C₁; positivity
  let κ := c₁/(8*hi)
  have hκ : 0 < κ := by positivity
  let η := δ*κ/8
  have hη : 0 < η := by positivity
  let ε := η/(8*A₂*M)
  have hε : 0 < ε := by positivity
  obtain ⟨k₁, C₂, b, hC₂, hb, hcov⟩ := spot_levels hf sp hε
  let C₄ := 64*hi*M₀ + (66*C₁ + 6*A₂)
  have hC₄ : 0 < C₄ := by unfold C₄; positivity
  let Λ := max 1 (max (4*D₁) (max S₀ (C₄/η)))
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hΛD : 4*D₁ ≤ Λ := (le_max_left _ _).trans (le_max_right _ _)
  have hΛS : S₀ ≤ Λ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hΛC : C₄ ≤ η*Λ := by
    have : C₄/η ≤ Λ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [div_le_iff₀ hη] at this; linarith
  let L := 2*M*Λ^2
  have hΛ2 : Λ ≤ Λ^2 := by nlinarith
  have hLΛ : Λ ≤ L := by unfold L; nlinarith
  have hL1 : 1 ≤ L := by linarith
  let b₁ := 2*A₂*(1+k₁)+6
  have hb₁ : 0 < b₁ := by positivity
  let l := min (min lo 1) (b/2)
  have hl : 0 < l := lt_min (lt_min hlo one_pos) (half_pos hb)
  have hl1 : l ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hllo : l ≤ lo := (min_le_left _ _).trans (min_le_left _ _)
  have hlb : l ≤ b/2 := min_le_right _ _
  refine ⟨κ/(16*M*b₁), L^4, by positivity, one_le_pow₀ hL1, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hstrip (δ/4) (by positivity), log_small (C := 10*C₂) (by positivity) hε,
    ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (2*hi), ht.eventually_ge_atTop (1/l^4),
    ht.eventually_ge_atTop (16*M*b₁/κ), ht.eventually_ge_atTop (8/(B-A)),
    ht.eventually_ge_atTop (4/δ)] with n hstr hlog hT1 hThi hTlam hTb hTAB hTδ G hG hGn
  obtain ⟨-, hn, -⟩ := cube_scale n
  have hG4 : (G:ℝ)^4 ≤ (n:ℝ)^3 := by
    calc _ ≤ ((n:ℝ)^(3/4:ℝ))^4 := by gcongr
      _ = _ := by rw [← rpow_mul_natCast (by positivity), ← rpow_natCast]; norm_num
  set T := (n:ℝ)^(1/3:ℝ)
  have hT' : 0 < T := by linarith
  have hTn : T ≤ n := by rw [hn]; exact le_self_pow₀ hT1 (by norm_num)
  have hLL : L ≤ L^4 := le_self_pow₀ hL1 (by norm_num)
  have hDG {x : ℝ} (hx : x ≤ L) : x*T ≤ G :=
    (mul_le_mul_of_nonneg_right (hx.trans hLL) hT'.le).trans hG
  have hTG : T ≤ G := by have := hDG hL1; linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hqL : L^2 ≤ criticalSize n G := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (criticalSize_pos hn1 hG0).le ?_
    rw [criticalSize_pow, le_div_iff₀ hn0, hn]
    calc (L^2)^5*T^3 = L^10*T^3 := by ring
      _ ≤ L^12*T^3 := by gcongr; linarith
      _ = (L^4*T)^3 := by ring
      _ ≤ _ := by gcongr
  have hGl : (G:ℝ) ≤ l*n := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (hG4.trans ?_)
    rw [div_le_iff₀ (by positivity)] at hTlam
    have h1 : 1 ≤ l^4*n := by
      calc 1 ≤ T*l^4 := hTlam
        _ ≤ n*l^4 := by gcongr
        _ = _ := by ring
    calc (n:ℝ)^3 = 1*n^3 := (one_mul _).symm
      _ ≤ (l^4*n)*n^3 := by gcongr
      _ = _ := by ring
  have hGlo : (G:ℝ) ≤ lo*n := hGl.trans (by gcongr)
  have hGb : (G:ℝ) < n*b := by
    have : l*n ≤ b/2*n := by gcongr
    have : 0 < b*n := by positivity
    linarith
  have hGle : G ≤ n := by
    have : (G:ℝ) ≤ n := hGl.trans (mul_le_of_le_one_left hn0.le hl1)
    exact_mod_cast this
  obtain ⟨E, -, hEp, hE⟩ := hstr G (hDG (by linarith))
  obtain ⟨E', -, hEp', hE'⟩ := calm_event hf hG0 hGle
  obtain ⟨Q, w⟩ := scale_exists hT1 hn hTG hG4 hΛ1 hM hα hαM hqL
  have hQ : 0 < Q := by have := w.two; omega
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  let a₀ := ⌈A*G⌉₊
  let b₀ := ⌊B*G⌋₊
  have ha₀ : 0 < a₀ := Nat.ceil_pos.mpr (by positivity)
  have hB0 : 0 ≤ B*G := mul_nonneg (by linarith) hG'.le
  have hb₀ : b₀ < G := (Nat.floor_lt hB0).mpr (by nlinarith)
  have hA' : A ≤ (a₀:ℝ)/G := (le_div_iff₀ hG').mpr (Nat.le_ceil _)
  have hB' : (b₀:ℝ)/G ≤ B := (div_le_iff₀ hG').mpr (Nat.floor_le hB0)
  have hlow {u : ℕ} (h : A ≤ (u:ℝ)/G) : a₀ ≤ u := Nat.ceil_le.mpr ((le_div_iff₀ hG').mp h)
  have hupp {v : ℕ} (h : (v:ℝ)/G ≤ B) : v ≤ b₀ := Nat.le_floor ((div_le_iff₀ hG').mp h)
  let N (u v : ℕ) : Prop := (∃ e, SpotAt A B O G e ∧ u+Q ≤ e ∧ e+Q ≤ v) ∧ a₀ ≤ u ∧ v ≤ b₀
  let d : Walker := ⟨spotClock f A B G, n, G, Q, √((n:ℝ)/G)*√(Q:ℝ), α*((n:ℝ)/G^2*(Q:ℝ)^2),
    if 0 < a then 1 else -1, ENNReal.ofReal cr⟩
  have hd : d.Good lam hi := by
    refine hgood d ((hclock n G hn1 hG0).widen (le_max_left _ _)) hQ ?_ w.low ?_ w.long ?_ le_rfl
      rfl
    · change (if 0 < a then (1:ℝ) else -1) = 1 ∨ (if 0 < a then (1:ℝ) else -1) = -1
      split <;> simp
    · refine w.high.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
      exact mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    · exact hΛS.trans w.height
  have hτ : Agrees f d.G d.τ a₀ b₀ := fun u h1 h2 =>
    spotClock_eq hA ⟨hA'.trans (grid_le G h1), (grid_le G h2).trans hB'⟩
  obtain ⟨K, hK16, hK10⟩ := scales_exist hn1 hG0 hGle
  obtain ⟨Kc, hKi, hK0, hKm, hKa⟩ := hcell hf sp n G hn1 hG0 (hThi.trans hTG) hGlo
  obtain ⟨D₀, -, hD0, hDi, hDm, hDa⟩ := grid_cheap_all (n := n) (G := G) hf hT1 hn hTG
  obtain ⟨Z, hZi, hZ0, hZm, hZa⟩ := hcharged hf d hd a₀ b₀ hb₀ ha₀ hτ hGle K hK16 rfl N
  obtain ⟨V, hVi, hV0, hVm, hVa⟩ := hcov n G K hG0 hn1 hGn hGb
  set R := √(T*G/Q)
  have hR : 0 < R := by positivity
  have hlog0 := log_natCast_nonneg n
  have hVm' : ∫ X, V X ∂iidLaw (densLaw f) n ≤ 2*ε*gridOrder n G := by
    refine hVm.trans ?_
    have h1 : (1+log n)^3*K ≤ 10*(1+log n)^5 := by
      calc _ ≤ (1+log n)^3*(10*(1+log n)) := by gcongr
        _ = 10*(1+log n)^4 := by ring
        _ ≤ _ := by gcongr <;> linarith
    have h2 := hlog G hG0 hTG
    have h3 : C₂*((1+log n)^3*K) ≤ C₂*(10*(1+log n)^5) := by gcongr
    linarith
  set μ := iidLaw (densLaw f) n
  let F₁ (X : Fin n → ℝ) := 64*hi*(∑ e ∈ Finset.range G, Kc e X)/(Q:ℝ)^2
  let F₂ (X : Fin n → ℝ) := 64*D₀ X/(Q:ℝ)^2
  let F₃ (X : Fin n → ℝ) := 2*Z X/(Q:ℝ)
  let F₄ (X : Fin n → ℝ) := 2*D₀ X
  let F₅ (X : Fin n → ℝ) := 2*A₂*V X
  let Φ (X : Fin n → ℝ) := F₁ X + F₂ X + F₃ X + F₄ X + F₅ X
  have i1 : Integrable F₁ μ := ((integrable_finsetSum _ fun e _ => hKi e).const_mul _).div_const _
  have i2 : Integrable F₂ μ := (hDi.const_mul 64).div_const _
  have i3 : Integrable F₃ μ := (hZi.const_mul 2).div_const _
  have i4 : Integrable F₄ μ := hDi.const_mul 2
  have i5 : Integrable F₅ μ := hVi.const_mul _
  have hΦi : Integrable Φ μ := (((i1.add i2).add i3).add i4).add i5
  have hΦ0 (X) : 0 ≤ Φ X := by
    have h1 := Finset.sum_nonneg fun e (_ : e ∈ Finset.range G) => hK0 e X
    have h2 := hV0 X
    have h3 := hD0 X
    have h4 := hZ0 X
    simp only [Φ, F₁, F₂, F₃, F₄, F₅]; positivity
  have hΦe : ∫ X, Φ X ∂μ = 64*(hi*(∑ e ∈ Finset.range G, ∫ X, Kc e X ∂μ)/(Q:ℝ)^2) +
      64*(∫ X, D₀ X ∂μ)/(Q:ℝ)^2 + 2*(∫ X, Z X ∂μ)/(Q:ℝ) + 2*(∫ X, D₀ X ∂μ) +
      2*A₂*(∫ X, V X ∂μ) := by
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
    have j5 : ∫ X, F₅ X ∂μ = 2*A₂*(∫ X, V X ∂μ) := by simp only [F₅]; rw [integral_const_mul]
    rw [← j1, ← j2, ← j3, ← j4, ← j5]
    refine e2.trans (congrArg (· + _) (e3.trans
      (congrArg (· + _) (e4.trans (congrArg (· + _) e5)))))
  have hΦm : ∫ X, Φ X ∂μ ≤ δ/2*(κ*R/2) := by
    rw [hΦe]
    refine (spot_error (R := R) (T := T) (Λ := Λ) (GQ := (G:ℝ)/(Q:ℝ)^2) (M₀ := M₀) (C₁ := C₁)
      (J := gridOrder n G) (M := M) (ε := ε) (η := η) hQ' (by linarith) hM₀ hC₁.le hA₂.le
      hT'.le (by linarith) ?_ hDm (integral_nonneg hD0) ?_ hVm' w.order hε.le ?_ w.cells w.time hΛC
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
    · unfold ε; exact le_of_eq (by field_simp)
  have hEE : μ.real (E ∩ E'ᶜ)ᶜ ≤ δ/2 := by
    rw [compl_inter, compl_compl]
    have h1 : 1/(n:ℝ) ≤ δ/4 := by
      rw [div_le_iff₀ hδ] at hTδ
      rw [div_le_iff₀ hn0]; nlinarith
    linarith [measureReal_union_le (μ := μ) Eᶜ E']
  refine dens_markov hf hEE hΦi hΦ0 (by positivity : 0 < κ*R/2) hΦm ?_
  filter_upwards [hKa, hZa, hVa, hf.reg n, offTimes_ae hf n G] with X hK hZX hVX hX hoff hXE hΦX
  obtain ⟨P, hP, hcount, hstrict⟩ := min_no_empty hf.cont X hG0
  obtain ⟨m, t, s⟩ := hP.1.gridSeq hG0
  have hm := seq_le_twice s hG0 X hstrict
  have hm' : (m:ℝ) ≤ 2*gridMinOf f G X + 1 := by rw [hcount]; exact_mod_cast hm
  obtain ⟨C, hC, hCl⟩ := hDa X
  have hloss : (n:ℝ)*lossOf f X P ≤ D₀ X :=
    (mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont hP hC) hn0.le).trans hCl
  obtain ⟨hslope, hcnt⟩ := hE X hXE.1 P hP
  have hst := hcnt (√((n:ℝ)/G)*√(Q:ℝ)/4) (by linarith [w.height]) (by linarith [w.height'])
  have hsafe (i : ℕ) (hi' : i < m) (hNi : N (t i) (t (i+1))) : SafeBin d X (t i) (t (i+1)) := by
    obtain ⟨⟨e, he, h1, h2⟩, -⟩ := hNi
    exact safe_of_slope hf (d := d) hP hn1 hG0 hQ ha rfl le_rfl (s.mem i hi')
      (hslope _ _ e Q (s.mem i hi') he w.two h1 h2).2
  have hpaid := spot_paid (d := d) (K := K) (k₁ := k₁) (N := N) hf.cont hn1 hG0 hA₂.le (hZ0 X)
    (hV0 X) hP s ha₀ hA' hB' (fun u v h => h.2) hsafe
    (hVX (hE' X hXE.2) P hP m t s (full_of_mass s hstrict)) hZX
  have hp := spot_path (d := d) (Kc := fun e => Kc e X) (p := SpotAt A B O G) (N := N)
    hf sp hi1 hMhi w hd hτ rfl hX.mem (hoff.counted hf) hP s hst
    (fun e he => he.inSpot (hTAB.trans hTG) hAB)
    (fun i hi' e he h1 h2 => by
      have h3 := (hslope _ _ e Q (s.mem i hi') he w.two h1 h2).1
      exact ⟨⟨⟨e, he, h1, h2⟩, hlow h3.1, hupp h3.2⟩, hlow h3.1, hupp h3.2⟩)
    hK (fun e => hK0 e X) hloss hpaid
  have hp' : κ*R ≤ Φ X + b₁*m := by
    refine hp.trans (le_of_eq ?_)
    simp only [Φ, F₁, F₂, F₃, F₄, F₅, b₁, d]; ring
  have h1 : κ*R/2 ≤ b₁*(2*gridMinOf f G X + 2) := by
    have : b₁*(m:ℝ) ≤ b₁*(2*gridMinOf f G X + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hb₁.le
    linarith
  have h2 := w.order
  have hTJ := le_gridOrder hn1 hG0 hT' hn hTG
  have h3 : 16*M*b₁ ≤ κ*gridOrder n G := by
    rw [div_le_iff₀ hκ] at hTb
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h4 : κ*gridOrder n G ≤ κ*(2*M*R) := by gcongr
  have h5 : M*(κ*R/2) ≤ M*(b₁*(2*gridMinOf f G X + 2)) := by gcongr
  linarith

end OracleCount.GridH1
