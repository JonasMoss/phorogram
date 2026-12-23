module

public import PhiFinite.SumsLowerPath
public import PhiFinite.SumsKinks
public import PhiFinite.WedgeShape
public import PhiFinite.EndsMean
import Mathlib.Tactic

/-! # The lower half of claim (1) of `window_sums`

9.10 of `oracle/notes/phi-law-finite.md`: the kinks counted by the level are at least half of all
kinks, up to a small error. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ s σ U Y h x : ℝ} {N m M : ℕ} {S : Set ℕ}

theorem quiet_rare {Y δ : ℝ} {a : ℕ} (h : gaussLaw.real {g | ¬ Quiet δ Y a g} ≤ δ^4) :
    ∫⁻ g, {g | ¬ Quiet δ Y a g}.indicator 1 g ∂gaussLaw ≤ ENNReal.ofReal (δ^4) := by
  rw [lintegral_indicator_one (quiet_measurable δ Y a), ← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h

/-- The mean of `winCount`. -/
theorem winCount_mean (hδ : 0 < δ) (he : 0 < e) (hU : 0 ≤ U) (hx1 : 2*x < 1) {c : ℕ} {J y : ℝ}
    (hJ : 0 ≤ J) (hy : 0 ≤ y)
    (h1 : ∫⁻ g, passVol δ e ρ s U Y S N M c g ∂gaussLaw ≤ ENNReal.ofReal J)
    (h2 : ∫⁻ g, nearVol δ e ρ s U Y h S N M c g ∂gaussLaw ≤ ENNReal.ofReal y)
    (h3 : gaussLaw.real {g | ¬ Quiet δ Y (c*N) g} ≤ δ^4) :
    ∫⁻ g, winCount δ e ρ s U Y h x S N M c g ∂gaussLaw ≤
      ENNReal.ofReal (1/(1-2*x) * (J + y) + U * δ^4) := by
  have h0 : 0 < 1 - 2*x := by linarith
  have m1 := passVol_measurable hδ he ρ s U Y S N M c
  have m2 := nearVol_measurable hδ he ρ s U Y h S N M c
  have m3 : Measurable ({g | ¬ Quiet δ Y (c*N) g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator (quiet_measurable δ Y (c*N))
  unfold winCount
  rw [lintegral_add_right _ (m3.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ m2,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hU, ENNReal.ofReal_add hJ hy]
  gcongr
  exact quiet_rare h3

theorem winCount_measurable (hδ : 0 < δ) (he : 0 < e) (ρ s U Y h x : ℝ) (S : Set ℕ) (N M c : ℕ) :
    Measurable (winCount δ e ρ s U Y h x S N M c) :=
  (((passVol_measurable hδ he ρ s U Y S N M c).add
    (nearVol_measurable hδ he ρ s U Y h S N M c)).const_mul _).add
      ((measurable_one.indicator (quiet_measurable δ Y (c*N))).const_mul _)

open scoped Classical in
theorem badKink_measurable (hδ : 0 < δ) (e ρ σ U Y : ℝ) (S : Set ℕ) (M : ℕ) :
    Measurable fun g => ENNReal.ofReal (kinkSum δ g (chain δ e S M g)
      fun i p j => ¬ GoodKnot δ ρ σ U Y g i p j) := by
  simp only [kinkSum_ifs hδ]
  refine (knotSum_chain_measurable δ e S M (f := fun g i p j =>
    if ¬ GoodKnot δ ρ σ U Y g i p j then |kink δ g i p j| else 0) fun i p j => ?_).ennreal_ofReal
  exact Measurable.ite (goodKnot_measurable δ ρ σ U Y i p j).compl (kink_measurable δ i p j).norm
    measurable_const

/-- The positive kinks are at least half of all kinks in the mean. -/
theorem kinks_pos_lint (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hS : ∀ k ∈ S, Odd k)
    (hM : 0 < M) : ENNReal.ofReal (beta δ e S M * (δ*M) / 2) ≤ ∫⁻ g, ENNReal.ofReal
      (kinkSum δ g (chain δ e S M g) fun i p j => 0 < kink δ g i p j) ∂gaussLaw := by
  have hl : 0 < δ * (M:ℝ) := by positivity
  let F (g : ℕ → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (kinkSum δ g (chain δ e S M g) fun i p j => 0 < kink δ g i p j)
  have hF : Measurable F := (kinkPos_measurable δ e S M).ennreal_ofReal
  have h1 : ENNReal.ofReal (beta δ e S M * (δ*M)) ≤ 2 * ∫⁻ g, F g ∂gaussLaw := by
    rw [beta, div_mul_cancel₀ _ hl.ne', ofReal_integral_eq_lintegral_ofReal
      (chain_kink_integrable hδ he he1 hS M) (ae_of_all _ fun g => kinks_nonneg _ _ _ _), two_mul]
    calc _ ≤ ∫⁻ g, (F g + F (-g)) ∂gaussLaw := lintegral_mono fun g => by
          rw [kinks_split]
          refine ENNReal.ofReal_add_le.trans (le_of_eq ?_)
          simp only [F, chain_neg]
      _ = _ := by rw [lintegral_add_left hF, lintegral_neg F]
  have h2 : (2:ℝ≥0∞) * ENNReal.ofReal (beta δ e S M * (δ*M) / 2) =
      ENNReal.ofReal (beta δ e S M * (δ*M)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  rw [← h2] at h1
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h1

theorem levelKink_nonneg {s U : ℝ} (hsU : s ≤ U) (δ e ρ Y : ℝ) (N m c : ℕ) (T : Finset ℕ) :
    0 ≤ levelKink δ e ρ Y s U N m c T :=
  intervalIntegral.integral_nonneg hsU fun _ _ => measureReal_nonneg

/-- The numbers at the end. l is the length, b the density of the kinks and J the sum of the
levels. -/
theorem lower_num {x l b J U K δ m N : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hl : 0 < l) (hb : b ≤ 3)
    (hU : 0 < U) (hK : 0 < K) (hlm : l = δ*(N*m)) (hm : 1 ≤ m) (hδ : 0 < δ)
    (hN1 : 32*U*K ≤ x*N) (hδU : 16*U*δ^3 ≤ x) (hN2 : 1 ≤ N)
    (h : b*l/2 ≤ x/16*l + (U*(K*δ*(m+1)) +
      (1/(1-2*(x/24)) * (J + m*(x/16*(N*δ))) + m*(U*δ^4)))) :
    b*l - x*l ≤ 2*J := by
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - 2*(x/24) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r ≤ 1 := by rw [hr]; linarith
  rw [← hr] at h
  have e1 : m*(x/16*(N*δ)) = x/16*l := by rw [hlm]; ring
  have e2 : U*(K*δ*(m+1)) ≤ x/16*l := by
    calc U*(K*δ*(m+1)) ≤ U*(K*δ*(m+m)) := by gcongr
      _ = 32*U*K*(δ*m)/16 := by ring
      _ ≤ x*N*(δ*m)/16 := by gcongr
      _ = _ := by rw [hlm]; ring
  have e3 : m*(U*δ^4) ≤ x/16*l := by
    calc m*(U*δ^4) = 16*U*δ^3*(δ*m)/16 := by ring
      _ ≤ x*(δ*m)/16 := by gcongr
      _ = x*(δ*(1*m))/16 := by ring
      _ ≤ x*(δ*(N*m))/16 := by gcongr
      _ = _ := by rw [hlm]; ring
  rw [e1] at h
  have h1 : b*l/2 ≤ 3*(x/16*l) + 1/r*(J + x/16*l) := by linarith
  have h2 : r*(b*l/2) ≤ r*(3*(x/16*l)) + (J + x/16*l) := by
    have := mul_le_mul_of_nonneg_left h1 hr0.le
    have h3 : r*(1/r*(J + x/16*l)) = J + x/16*l := by field_simp
    linarith
  have h3 : r*(3*(x/16*l)) ≤ 1*(3*(x/16*l)) := by gcongr
  have h4 : r*(b*l/2) = b*l/2 - x/24*(b*l) := by rw [hr]; ring
  have h5 : x/24*(b*l) ≤ x/24*(3*l) := by gcongr
  have h6 : 0 < x*l := mul_pos hx hl
  linarith

/-- **Claim (1) of `window_sums`, from below.** -/
theorem kink_lower_of (hm : LevelMeans) : InOrder KinkLower := by
  classical
  refine ⟨1, one_pos, fun x e hx hx1 he _ he1 => ?_⟩
  obtain ⟨U₀, ρ₀, hU₀, hρ₀, H1⟩ := bad_kinks e (x/16) he he1 (by positivity)
  refine ⟨U₀, hU₀, fun U hU => ⟨min ρ₀ 1, by positivity, fun ρ hρ hρ' => ?_⟩⟩
  have hU0 : 0 < U := hU₀.trans_le hU
  obtain ⟨σ, Y₀, δ₁, hσ, hY₀, hδ₁, H1⟩ := H1 U ρ hU hρ (hρ'.trans (min_le_left _ _))
  refine ⟨min (x/24*σ) (U/2), by positivity, fun s hs hs' => ⟨max Y₀ 1, le_max_right _ _,
    fun Y hY => ?_⟩⟩
  have hsU : s < U := (hs'.trans (min_le_right _ _)).trans_lt (by linarith)
  have hY1 : 1 ≤ Y := (le_max_right _ _).trans hY
  obtain ⟨h, hh, H2⟩ := window_shape e ρ s U Y (x/24) he he1 hρ (hρ'.trans (min_le_right _ _)) hs
    hsU hY1 (by positivity) (by linarith)
  obtain ⟨K', w, hK', hw, -, H2⟩ := H2 h le_rfl
  obtain ⟨K, δ₂, hK, hδ₂, H3⟩ := good_count e ρ σ Y he he1 hρ hσ (by linarith)
  obtain ⟨t, -, H4⟩ := hm 1 one_pos
  obtain ⟨N₁, H4⟩ := H4 e ρ s U Y h K' w he he1 hs hsU hY1 hh hK' hw (x/16) (by positivity)
  obtain ⟨δ₃, hδ₃, H5⟩ := quiet_prob Y (by linarith)
  refine ⟨max N₁ ⌈32*U*K/x⌉₊, fun N hN hN0 hN2 => ?_⟩
  obtain ⟨δ₄, hδ₄, H2⟩ := H2 1 1 N one_pos one_pos hN0 hN2
  obtain ⟨δ₅, hδ₅, H4⟩ := H4 N ((le_max_left _ _).trans hN) hN0 hN2
  have hNr : (0:ℝ) < N := by exact_mod_cast hN0
  have hN1 : 32*U*K ≤ x*N := by
    have h1 : 32*U*K/x ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
    rw [div_le_iff₀ hx] at h1; linarith
  obtain ⟨δ₀, hδ₀, hδl⟩ := small_all [δ₁, δ₂, δ₃, δ₄, δ₅, 1, ρ/(2*N), x/(16*U)]
    (by simp [hδ₁, hδ₂, hδ₃, hδ₄, hδ₅]; constructor <;> positivity)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hδl
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hδl
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ⟨1, fun m hl T _ => ?_⟩⟩
  have hSo : ∀ k ∈ odds N T, Odd k := fun k hk => hk.1
  have hMe : Even (N*m) := hN2.mul_right m
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero, Nat.cast_zero, mul_zero] at hl; linarith
    · exact h0
  have hNδ : N * δ < ρ := by
    have h1 := hδ'.trans m7
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hδU : 16*U*δ^3 ≤ x := by
    have h1 := hδ'.trans m8
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : δ^3 ≤ δ := pow_le_of_le_one hδ.le (hδ'.trans m6) (by norm_num)
    calc 16*U*δ^3 ≤ 16*U*δ := by gcongr
      _ ≤ x := by linarith
  have hshape (c : ℕ) (hc : c < m) (g : ℕ → ℝ) (hQ : Quiet δ Y (c*N) g) :=
    H2 δ (N*m) c (odds N T) g hδ (hδ'.trans m4) hMe
      (by rw [mul_comm N m]; exact Nat.mul_le_mul_right N hc) hSo hQ
  have hJ0 (c : ℕ) := levelKink_nonneg hsU.le δ e ρ Y N m c T
  -- the means
  have k1 := H1 σ Y hσ le_rfl ((le_max_left _ _).trans hY) δ (N*m) (odds N T) hδ (hδ'.trans m1)
    hMe hl hSo
  have k2 := H3 δ (N*m) (odds N T) ((Finset.range (m+1)).image (· * N)) U hδ (hδ'.trans m2) hMe hSo
  have k3 (c : ℕ) (hc : c ∈ Finset.range m) :
      ∫⁻ g, winCount δ e ρ s U Y h (x/24) (odds N T) N (N*m) c g ∂gaussLaw ≤
        ENNReal.ofReal (1/(1-2*(x/24)) * (levelKink δ e ρ Y s U N m c T + x/16*(N*δ)) +
          U*δ^4) := by
    have hc := Finset.mem_range.1 hc
    refine winCount_mean hδ he hU0.le (by linarith) (hJ0 c) (by positivity)
      (levelKink_lintegral hδ he ρ Y hsU.le N m c T).ge ?_
      (H5 δ _ hδ (hδ'.trans m3))
    exact (H4 δ (N*m) c (odds N T) hδ (hδ'.trans m5) hMe
      (by rw [mul_comm N m]; exact Nat.mul_le_mul_right N hc) hSo
      fun g hQ => (hshape c hc g hQ).1).1
  have hr0 : 0 < 1 - 2*(x/24) := by linarith
  -- one path, and the mean
  have key : ENNReal.ofReal (beta δ e (odds N T) (N*m) * (δ*(N*m : ℕ)) / 2) ≤
      ENNReal.ofReal (x/16*(δ*(N*m : ℕ))) + (ENNReal.ofReal U * ENNReal.ofReal (K*δ*(m+1)) +
        ∑ c ∈ Finset.range m, ENNReal.ofReal
          (1/(1-2*(x/24)) * (levelKink δ e ρ Y s U N m c T + x/16*(N*δ)) + U*δ^4)) := by
    refine (kinks_pos_lint hδ he he1 hSo (Nat.mul_pos hN0 hm0)).trans ?_
    have n1 : Measurable fun g => ∑ c ∈ Finset.range m,
        winCount δ e ρ s U Y h (x/24) (odds N T) N (N*m) c g :=
      Finset.measurable_fun_sum _ fun c _ => winCount_measurable hδ he ρ s U Y h (x/24) _ N _ c
    have n2 : Measurable fun g => ENNReal.ofReal (kinkSum δ g (chain δ e (odds N T) (N*m) g)
        fun i p j => ¬ GoodKnot δ ρ σ U Y g i p j) := badKink_measurable hδ e ρ σ U Y _ _
    refine (lintegral_mono fun g => kinks_by_level hδ hN0 hNδ (by positivity) (by linarith) hσ
      (hs'.trans (min_le_left _ _)) (by linarith) rfl
        fun c hc hQ => (hshape c hc g hQ).2.1).trans ?_
    rw [lintegral_add_left n2, lintegral_add_right _ n1,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun c _ =>
        winCount_measurable hδ he ρ s U Y h (x/24) _ N _ c]
    refine add_le_add k1 (add_le_add (mul_le_mul_right (k2.trans ?_) _) (Finset.sum_le_sum k3))
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : ((Finset.range (m+1)).image (· * N)).card ≤ m+1 :=
      Finset.card_image_le.trans_eq (Finset.card_range _)
    exact_mod_cast this
  have hpos (c : ℕ) : 0 ≤ 1/(1-2*(x/24)) * (levelKink δ e ρ Y s U N m c T + x/16*(N*δ)) +
      U*δ^4 := by
    have := hJ0 c
    positivity
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => hpos c, ← ENNReal.ofReal_mul hU0.le,
    ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun c _ => hpos c),
    ← ENNReal.ofReal_add (by positivity) (add_nonneg (by positivity)
      (Finset.sum_nonneg fun c _ => hpos c)), ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (by positivity) (add_nonneg (by positivity)
      (Finset.sum_nonneg fun c _ => hpos c))), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    nsmul_eq_mul] at key
  unfold KinkLower
  exact lower_num hx hx1 (by linarith) (beta_bound hδ he he1 hSo _).2 hU0 hK
    (by push_cast; ring) (by exact_mod_cast hm0) hδ hN1 hδU (by exact_mod_cast hN0) key

end OracleCount.PhiFinite
