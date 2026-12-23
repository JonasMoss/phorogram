module

public import PhiFinite.SumsAboveMean
public import PhiFinite.BadRound
public import PhiFinite.RoundSet
import Mathlib.Tactic

/-! # Claim (2) of `window_sums`: from above, coarsening one more window

9.11 of `oracle/notes/phi-law-finite.md`, (9.6). `above_mean` bounds the mean of the sum. Here the
constants are chosen. The claim (1) is used once: the sum of all `levelKink` is at most 2ℓ, so a
relative error of the main term is allowed. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (fourth fourth_nonneg)

/-- The sum of all errors. G is the sum of `levelKink` over the windows that are not coarse, and l
is the length. -/
theorem above_num {x γ G l r a b k K Kₑ K' d t : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hl : 0 ≤ l)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1) (hG0 : 0 ≤ G) (hG : G ≤ 2*l) (hr : 0 ≤ r)
    (ha : a ≤ x/16) (hb : b ≤ x/32) (hK : K * k ≤ x/16) (hd : Kₑ * K' * d ≤ x/80)
    (hrd : r * d = t) (hK2 : K * (x/(16*(K+1))) ≤ x/16) :
    r * (2/(1-2*(x/128))) * (2 * (γ*G + x/64*l)) +
      (r * ((a + b) * (2*l)) + (K * (k * r * l) + Kₑ * (K' * t * (l + 4*l))) +
        K * (r * (x/(16*(K+1)) * l))) ≤ r * (4 * γ * G + x*l) := by
  have h1 : 0 < 1 - 2*(x/128) := by linarith
  have h2 : 2/(1-2*(x/128)) ≤ 2 + x/16 := by
    rw [div_le_iff₀ h1]; nlinarith
  have hγG : γ*G ≤ 2*l := by nlinarith
  have hγG0 : 0 ≤ γ*G := mul_nonneg hγ0 hG0
  have h3 : 2/(1-2*(x/128)) * (2 * (γ*G + x/64*l)) ≤ 4*γ*G + 3/8*x*l := by
    calc _ ≤ (2 + x/16) * (2 * (γ*G + x/64*l)) := by gcongr
      _ = 4*γ*G + x/8*(γ*G) + (x/16 + x*x/512)*l := by ring
      _ ≤ 4*γ*G + x/8*(2*l) + (x/16 + x*1/512)*l := by gcongr
      _ ≤ _ := by have := mul_nonneg hx.le hl; linarith
  have h4 : (a+b)*(2*l) ≤ 3/16*x*l := by
    calc _ ≤ (x/16 + x/32)*(2*l) := by gcongr
      _ = _ := by ring
  have h5 : K*k*l ≤ x/16*l := by gcongr
  have h6 : Kₑ*K'*d*(5*l) ≤ x/80*(5*l) := by gcongr
  have h7 : K*(x/(16*(K+1)))*l ≤ x/16*l := by gcongr
  have h8 := mul_nonneg hx.le hl
  rw [← hrd]
  calc _ = r * (2/(1-2*(x/128)) * (2 * (γ*G + x/64*l)) + (a+b)*(2*l) + K*k*l +
        Kₑ*K'*d*(5*l) + K*(x/(16*(K+1)))*l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hr

/-- The claim, if the sum of all `levelKink` is bounded. -/
theorem sum_above_core (hm : LevelMeans) : InOrder fun x e U ρ s Y N δ m T =>
    KinkUpper x e U ρ s Y N δ m T → SumAbove x e U ρ s Y N δ m T := by
  classical
  have hf := fourth_nonneg
  obtain ⟨K, hK, hround⟩ := round_set
  obtain ⟨K', hK', hrest⟩ := rest_sum
  obtain ⟨T₀, -, hm⟩ := hm 1 one_pos
  refine ⟨1/256, by norm_num, fun x e hx hx1 he hec he1 => ?_⟩
  obtain ⟨Kₑ, hKₑ, hround⟩ := hround e he he1
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = x/(16*(K+1)) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζ]; positivity
  have hKζ : K*ζ ≤ x/16 := by
    calc K*ζ ≤ (K+1)*ζ := by gcongr; linarith
      _ = x/16 := by rw [hζ]; field_simp
  have hse : √e ≤ x/16 := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith
  obtain ⟨ρb, σ, Ub, Yb, δb, Lb, r1, r2, r3, r4, r5, r6, hbad⟩ := bad_round e ζ he he1 hζ0
  have hx0 : 0 < x/128 := by positivity
  refine ⟨max 1 Ub, by positivity, fun U hU => ⟨min 1 ρb, by positivity, fun ρ hρ hρ' => ?_⟩⟩
  have hU1 := (le_max_left _ _).trans hU
  have hUb := (le_max_right _ _).trans hU
  have hρ1 := hρ'.trans (min_le_left _ _)
  have hρb := hρ'.trans (min_le_right _ _)
  refine ⟨min (1/2) (x/128*σ), by positivity, fun s hs hs' => ⟨max 1 Yb, le_max_left _ _,
    fun Y hY => ?_⟩⟩
  have hs1 := hs'.trans (min_le_left _ _)
  have hsσ := hs'.trans (min_le_right _ _)
  have hY1 := (le_max_left _ _).trans hY
  have hYb := (le_max_right _ _).trans hY
  have hsU : s < U := by linarith
  obtain ⟨h, hh, hW⟩ := window_shape e ρ s U Y (x/128) he he1 hρ hρ1 hs hsU hY1 hx0 (by linarith)
  obtain ⟨Kw, w, w1, w2, -, hW⟩ := hW h le_rfl
  obtain ⟨N₀, hm⟩ := hm e ρ s U Y h Kw w he he1 hs hsU hY1 hh w1 w2 (x/64) (by positivity)
  refine ⟨N₀, fun N hN₀ hN hN2 => ?_⟩
  obtain ⟨δ₁, d1, hm⟩ := hm N hN₀ hN hN2
  obtain ⟨δ₂, d2, hW⟩ := hW 1 1 N one_pos one_pos hN hN2
  obtain ⟨ε, hε⟩ : ∃ ε, ε = x/32*ρ := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hερ : ε/ρ ≤ x/32 := by rw [hε, mul_div_cancel_right₀ _ hρ.ne']
  obtain ⟨δ₃, d3, hE⟩ := move_even e ρ Y ε N he he1 hρ (by linarith) hε0 hN hN2
  obtain ⟨δ₄, d4, hq⟩ := quiet_prob Y (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = 2*U + 2/ρ * (1 + fourth) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨δ₀, hδ₀, hl⟩ := small_all [1/8, δb, δ₁, δ₂, δ₃, δ₄, ζ/B, (x/(80*(Kₑ*K')))^2]
    (by simp; refine ⟨r5, d1, d2, d3, d4, ?_, ?_⟩ <;> positivity)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩ := hl
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ⟨max 1 Lb, fun m hL T hT hkink => ?_⟩⟩
  have hδ1 := hδ'.trans l0
  have hδs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hM : Even (N*m) := hN2.mul_right m
  have hS : ∀ k ∈ odds N T, Odd k := fun k hk => hk.1
  have hc (c : ℕ) (h : c ∈ Finset.range m \ T) : (c+1)*N ≤ N*m := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left N (Finset.mem_range.1 (Finset.mem_sdiff.1 h).1)
  have hl1 := (le_max_left _ _).trans hL
  have hlb := (le_max_right _ _).trans hL
  have hW' (c : ℕ) (h : c ∈ Finset.range m \ T) (g : ℕ → ℝ) (hg : Quiet δ Y (c*N) g) :=
    hW δ (N*m) c (odds N T) g hδ (hδ'.trans l3) hM (hc c h) hS hg
  have J0 (c : ℕ) : 0 ≤ levelKink δ e ρ Y s U N m c T :=
    intervalIntegral.integral_nonneg hsU.le fun _ _ => measureReal_nonneg
  have hNδ : 0 < N*δ := by positivity
  have hbad' : ∫⁻ g, ENNReal.ofReal (knotSum (chain δ e (odds N T) (N*m) g)
      (badAt δ ρ σ U Y g)) ∂gaussLaw ≤ ENNReal.ofReal (ζ * √δ * (δ*(N*m : ℕ))) := by
    refine (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (knotSum_le fun i p j a b => ?_)).trans
      (hbad δ (N*m) (odds N T) hδ (hδ'.trans l1) hM hlb hS)
    have h1 := moveMain_nonneg hδ g a.2.2.1 b.2.2.1
    unfold badAt
    split_ifs with h2 h3 h3
    exacts [le_rfl, h1, absurd (good_mono hρb le_rfl hUb hYb h3) h2, le_rfl]
  have main := above_mean (J := fun c => gammaTwo * levelKink δ e ρ Y s U N m c T + x/64*(N*δ))
    (y := ζ) hδ hδ1 he he1 hρ r2 (by linarith : (0:ℝ) ≤ U) hε0.le hK.le hKₑ.le hK'.le hζ0.le
    hs hx0 (by linarith) hsσ hN hN2 hS hM hl1 (Finset.range m \ T)
    (fun c hcT g hg => (hW' c hcT g hg).2.1)
    (fun c hcT g hg i p j hp => hE δ (N*m) c (odds N T) g i p j hδ (hδ'.trans l4) hM (hc c hcT)
      hS hg hp)
    (fun c _ g => hround δ (N*m) (odds N T) (win N c) g hδ (by linarith) hM hS fun k hk => hk.1)
    hbad' (fun g => hrest δ e (N*m) _ g hδ he he1 (wall_site hδ he hS _ g))
    (by rw [← hB, ← le_div_iff₀ hB0]; exact hδ'.trans l6)
    (fun a => hq δ a hδ (hδ'.trans l5))
    (fun c => add_nonneg (mul_nonneg gammaTwo_pos.le (J0 c)) (by positivity))
    fun c hcT => (hm δ (N*m) c (odds N T) hδ (hδ'.trans l2) hM (hc c hcT) hS
      fun g hg => (hW' c hcT g hg).1).2.1
  -- the sum of the levels
  set l : ℝ := δ*(N*m : ℕ) with hldef
  set A := Finset.range m \ T with hA
  set G := ∑ c ∈ A, levelKink δ e ρ Y s U N m c T with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun c _ => J0 c
  have hl0 : 0 ≤ l := by linarith
  have hG2 : G ≤ 2*l := by
    have h1 : G ≤ ∑ c ∈ Finset.range m, levelKink δ e ρ Y s U N m c T :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun c _ _ => J0 c
    have h2 := (beta_bound hδ he he1 hS (N*m)).2
    unfold KinkUpper at hkink
    rw [← hldef] at hkink
    have h3 := mul_le_mul_of_nonneg_right h2 hl0
    have h4 := mul_le_mul_of_nonneg_right hx1 hl0
    linarith
  have hcard : ∑ _c ∈ A, (N*δ : ℝ) ≤ l := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : (A.card : ℝ) ≤ m := by
      have := Finset.card_le_card (Finset.sdiff_subset (s := Finset.range m) (t := T))
      rw [Finset.card_range] at this
      exact_mod_cast this
    calc (A.card : ℝ) * (N*δ) ≤ m * (N*δ) := by gcongr
      _ = l := by rw [hldef]; push_cast; ring
  have e1 : ∑ c ∈ A, 2 * (gammaTwo * levelKink δ e ρ Y s U N m c T + x/64*(N*δ)) ≤
      2 * (gammaTwo * G + x/64*l) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    gcongr
  have e2 : ∑ _c ∈ A, √δ * (ζ * (N*δ)) ≤ √δ * (ζ * l) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    gcongr
  have h1 : 0 < 1 - 2*(x/128) := by linarith
  have num := above_num (γ := gammaTwo) (G := G) (l := l) (r := √δ) (a := √e) (b := ε/ρ) (k := ζ)
    (K := K) (Kₑ := Kₑ) (K' := K') (d := √δ) (t := δ) hx hx1 hl0 gammaTwo_pos.le gammaTwo_le hG0
    hG2 hδs.le hse hερ hKζ (by
      have h2 := Real.sqrt_le_sqrt (hδ'.trans l7)
      rw [Real.sqrt_sq (by positivity), le_div_iff₀ (by positivity)] at h2
      linarith) (Real.mul_self_sqrt hδ.le) (by rw [← hζ]; exact hKζ)
  rw [← hζ] at num
  unfold SumAbove
  rw [← hldef, ← hA, ← hG]
  simp only [odds_insert]
  refine main.trans (le_trans ?_ num)
  gcongr

/-- **Claim (2) of `window_sums`.** -/
theorem sum_above_of (hk : InOrder KinkUpper) (hm : LevelMeans) : InOrder SumAbove :=
  (hk.and (sum_above_core hm)).mono fun _ _ _ _ _ _ _ _ _ _ h => h.2 h.1

end OracleCount.PhiFinite
