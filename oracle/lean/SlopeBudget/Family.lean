module

public import SlopeBudget.Access
public import SlopeRule.InProb
import Mathlib.Tactic

/-! # The partitions of the rule

`capped`: knots on the grid {0, 1/G, …, 1} and at most l n^{1/3} bins. `capped_rich`: they reach
G(l) with bins of length O(n^{-1/3}). `budgetWidth`: the bound on the length of the bins, computed
from the sample. It is at least 2/K for K bins, so there is always an allowed partition. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeBudget
open GeneralPilot SharpRisk OracleCount.Budget FrequencyRule SlopeRule
variable {f : ℝ → ℝ} {l : ℝ} {b : ℕ → ℕ}

/-- The largest number of bins. -/
def cap (l : ℝ) (n : ℕ) : ℕ := ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊

/-- Knots in {0, 1/G, …, 1} and at most l n^{1/3} bins. Empty bins count. -/
def capped (l : ℝ) (G : ℕ → ℕ) (n : ℕ) (B : Bins) : Prop :=
  PartitionOn (OnGrid (G n)) B ∧ B.card ≤ cap l n

/-- The bins of the regular partition: the largest power of two that is at most the cap. -/
def regular (l : ℝ) (n : ℕ) : ℕ := 2 ^ Nat.log 2 (cap l n)

theorem regular_pos (l : ℝ) (n : ℕ) : 0 < regular l n := by unfold regular; positivity

theorem cap_facts (hl : 0 < l) : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 0 < cap l n ∧ regular l n ≤ cap l n ∧
    cap l n < 2 * regular l n ∧ (cap l n:ℝ) ≤ l * cbrt n ∧ l * cbrt n ≤ 2 * cap l n ∧
    l * cbrt n ≤ 2 * regular l n := by
  filter_upwards [eventually_ge_atTop 1, FrequencyRule.cbrt_tendsto.eventually_ge_atTop (1/l)]
    with n hn hT
  have h0 : 0 < cbrt n := zero_lt_one.trans_le (cbrt_ge_one hn)
  rw [div_le_iff₀ hl, mul_comm] at hT
  have hK : 0 < cap l n := Nat.floor_pos.mpr hT
  have h1 : (cap l n:ℝ) ≤ l * cbrt n := Nat.floor_le (by positivity)
  have h2 : l * cbrt n < cap l n + 1 := Nat.lt_floor_add_one _
  have h3 : cap l n < 2 * regular l n := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (cap l n)
    rwa [pow_succ, mul_comm] at this
  have h4 : (cap l n:ℝ) + 1 ≤ 2 * regular l n := by exact_mod_cast h3
  have h5 : (1:ℝ) ≤ cap l n := by exact_mod_cast hK
  exact ⟨hn, hK, Nat.pow_log_le_self 2 hK.ne', h3, h1, by linarith, by linarith⟩

/-- The second moment of the loss of the regular partition. -/
theorem regular_loss (h : H1Density f) (hl : 0 < l) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    Integrable (fun X => histLoss f X (evenBins (regular l n)) ^ 2) (sampleLaw f n) ∧
    ∫ X, histLoss f X (evenBins (regular l n)) ^ 2 ∂sampleLaw f n ≤ C / cbrt n ^ 4 := by
  have hD := h.dens
  obtain ⟨F₀, hF₀⟩ :=
    (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hD.cont.continuousOn
  let F := max F₀ 0
  have hF0 : 0 ≤ F := le_max_right _ _
  have hF : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ F := fun x hx =>
    (hF₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  set I := ∫ x in (0:ℝ)..1, (Ioc (0:ℝ) 1).indicator (deriv f) x ^ 2 with hI
  refine ⟨2*I^2*(2/l)^4 + 288*l^2*(l+F)^2, by positivity, ?_⟩
  filter_upwards [cap_facts hl] with n ⟨hn, hK, k1, _, k2, _, k3⟩
  have hN := regular_pos l n
  have hT := cbrt_ge_one hn
  have hT0 : 0 < cbrt n := by linarith
  have hS := evenBins_short hN
  have e (X : Fin n → ℝ) : histLoss f X (evenBins (regular l n)) =
      lossOf (ext f) X (evenBins (regular l n)) := by
    rw [← histLoss_ext, hS.1.histLoss_cont X hD.cont]
  obtain ⟨-, h2, h3⟩ := evenBins_second hD hF hN hn
  rw [h.law_ext] at h2 h3
  simp only [e]
  refine ⟨h2, h3.trans ?_⟩
  rw [← hI]
  have n1 : (regular l n:ℝ) ≤ l * cbrt n := (show (regular l n:ℝ) ≤ cap l n by
    exact_mod_cast k1).trans k2
  have n2 : l / 2 * cbrt n ≤ regular l n := by linarith
  set N : ℝ := (regular l n:ℝ)
  have hN0 : 0 < N := by positivity
  have hTT : cbrt n ≤ cbrt n ^ 3 := le_self_pow₀ hT (by norm_num)
  rw [cbrt_cube n]
  set T := cbrt n
  have hc : 0 < l / 2 * T := by positivity
  calc 2*(I/N^2)^2 + 288*(N^2*(N+T^3*F)^2)/(T^3)^4
      ≤ 2*(I^2/(l/2*T)^4) + 288*((l*T)^2*(l*T^3+T^3*F)^2)/(T^3)^4 := by
        rw [div_pow, ← pow_mul]
        gcongr
        exact n1.trans (by gcongr)
    _ = _ := by field_simp

theorem regular_capped {n : ℕ} (hr : regular l n ≤ cap l n) (hG : cap l n ≤ 2 ^ b n) :
    capped l (fun n => 2 ^ b n) n (evenBins (regular l n)) := by
  have hS := evenBins_short (regular_pos l n)
  have hab : Nat.log 2 (cap l n) ≤ b n :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hr.trans hG)
  refine ⟨⟨hS.1.proper, ?_, hS.1.sep, hS.1.covers⟩, ?_⟩
  · simp only [evenBins, Finset.forall_mem_image, Finset.mem_range]
    intro i hi
    refine ⟨two_pow_grid hab hi.le, ?_⟩
    have := two_pow_grid hab (Nat.succ_le_of_lt hi)
    rwa [Nat.cast_succ] at this
  · exact Finset.card_image_le.trans ((Finset.card_range _).le.trans hr)

/-- The grid has more cells than the cap. -/
theorem grid_large (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, cap l n ≤ 2 ^ b n := by
  filter_upwards [cap_facts hl, hG.eventually_ge_atTop l] with n ⟨hn, _, _, _, h1, _⟩ h2
  have hT : 0 < cbrt n := zero_lt_one.trans_le (cbrt_ge_one hn)
  change l ≤ _ / cbrt n at h2
  rw [le_div_iff₀ hT] at h2
  exact_mod_cast h1.trans h2

/-- **The capped family reaches the budget curve with short bins.** -/
theorem capped_rich (h : H1Density f) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) :
    RichTo f (budgetG f l) (fun n => 1 / (regular l n:ℝ)) (capped l fun n => 2 ^ b n) := by
  classical
  have hprob := sampleLaw_prob h
  obtain ⟨C, hC, hQ⟩ := regular_loss h hl
  have hg : 0 ≤ budgetG f l := ge_of_tendsto (budget_tendsto h hl).1 (Eventually.of_forall
    fun n => mul_nonneg (by positivity) (integral_nonneg fun X => budgetLoss_nonneg _ _ _))
  refine ⟨fun η hη => ?_, C, hC, fun n => evenBins (regular l n), ?_⟩
  swap
  · filter_upwards [hQ, cap_facts hl, grid_large hl hG] with n h1 h2 h3
    exact ⟨regular_capped h2.2.2.1 h3, evenBins_short (regular_pos l n), h1⟩
  -- θ bounds the loss of the regular partition where the good one is missing
  set θ := η / (4*C) with hθd
  have hθ : 0 < θ := by positivity
  have hθC : θ * C = η / 4 := by rw [hθd]; field_simp
  obtain ⟨L, hL⟩ := reach h hl (half_pos hη) (show 0 < θ * (η/4) by positivity)
    (G := fun n => 2 ^ b n) (fun n => by positivity) hG
  have hex (n : ℕ) : ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      ((∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (sampleLaw f n).real Eᶜ ≤ θ * (η/4) ∧
        ∀ X ∈ E, Good f l (η/2) (fun n => 2 ^ b n) L n X) →
      (sampleLaw f n).real Eᶜ ≤ θ * (η/4) ∧ ∀ X ∈ E, Good f l (η/2) (fun n => 2 ^ b n) L n X) := by
    by_cases hn : ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (sampleLaw f n).real Eᶜ ≤ θ * (η/4) ∧
        ∀ X ∈ E, Good f l (η/2) (fun n => 2 ^ b n) L n X
    · obtain ⟨E, h1, h2⟩ := hn
      exact ⟨E, h1, fun _ => h2⟩
    · exact ⟨∅, .empty, fun h => (hn h).elim⟩
  choose E hE hE' using hex
  obtain ⟨L', hL'⟩ := pow_unbounded_of_one_lt (2/l) (by norm_num : (1:ℝ) < 2)
  let Q (n : ℕ) := evenBins (regular l n)
  let U (n : ℕ) (X : Fin n → ℝ) : ℝ := (budgetG f l + η/2) / cbrt n ^ 2 +
    θ * cbrt n ^ 2 * histLoss f X (Q n) ^ 2 + (E n)ᶜ.indicator (fun _ => 1 / (θ * cbrt n ^ 2)) X
  have i3 (n : ℕ) : Integrable ((E n)ᶜ.indicator fun _ : Fin n → ℝ => 1 / (θ * cbrt n ^ 2))
      (sampleLaw f n) := (integrable_const _).indicator (hE n).compl
  refine ⟨max L L' + 1, Nat.succ_pos _, U, fun n X => ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ (E n)ᶜ.indicator (fun _ => 1 / (θ * cbrt n ^ 2)) X :=
      indicator_nonneg (fun _ _ => by positivity) X
    simp only [U]; positivity
  · filter_upwards [hQ] with n hn
    exact ((integrable_const _).add (hn.1.const_mul _)).add (i3 n)
  · filter_upwards [hQ, hL, eventually_ge_atTop 1] with n h1 h2 hn
    have hT := cbrt_ge_one hn
    have j2 : Integrable (fun X : Fin n → ℝ => θ * cbrt n ^ 2 * histLoss f X (Q n) ^ 2)
      (sampleLaw f n) := h1.1.const_mul _
    have j1 : Integrable (fun X : Fin n → ℝ => (budgetG f l + η/2) / cbrt n ^ 2 +
      θ * cbrt n ^ 2 * histLoss f X (Q n) ^ 2) (sampleLaw f n) := (integrable_const _).add j2
    simp only [U]
    rw [cbrt_sq, integral_add j1 (i3 n), integral_add (integrable_const _) j2, integral_const_mul,
      integral_indicator (hE n).compl]
    simp only [integral_const, probReal_univ, measureReal_restrict_apply_univ, smul_eq_mul, one_mul]
    have h3 := (hE' n h2).1
    have k1 : cbrt n ^ 2 * (θ * cbrt n ^ 2 * ∫ X, histLoss f X (Q n) ^ 2 ∂sampleLaw f n) ≤ η/4 := by
      calc _ ≤ cbrt n ^ 2 * (θ * cbrt n ^ 2 * (C / cbrt n ^ 4)) := by gcongr; exact h1.2
        _ = θ * C := by field_simp
        _ = _ := hθC
    have k2 : cbrt n ^ 2 * ((sampleLaw f n).real (E n)ᶜ * (1 / (θ * cbrt n ^ 2))) ≤ η/4 := by
      calc _ ≤ cbrt n ^ 2 * (θ * (η/4) * (1 / (θ * cbrt n ^ 2))) := by gcongr
        _ = _ := by field_simp
    have k3 : cbrt n ^ 2 * ((budgetG f l + η/2) / cbrt n ^ 2) = budgetG f l + η/2 := by field_simp
    rw [mul_add, mul_add, k3]
    linarith
  · filter_upwards [hL, cap_facts hl, grid_large hl hG] with n h2 ⟨hn, _, h3, _, _, _, h4⟩ h5 X
    have hT : 0 < cbrt n := zero_lt_one.trans_le (cbrt_ge_one hn)
    have u1 : 0 ≤ (budgetG f l + η/2) / cbrt n ^ 2 := by positivity
    have u2 : 0 ≤ θ * cbrt n ^ 2 * histLoss f X (Q n) ^ 2 := by positivity
    by_cases hX : X ∈ E n
    · obtain ⟨B, b1, b2, b3, b4⟩ := ((hE' n h2).2 X hX).mono (show L ≤ max L L' + 1 by omega)
      refine ⟨B, ⟨b1, b2⟩, b3, ?_⟩
      simp only [U]
      rw [indicator_of_notMem (notMem_compl_iff.mpr hX)]
      rw [cbrt_sq, ← le_div_iff₀' (by positivity)] at b4
      linarith
    · refine ⟨Q n, regular_capped h3 h5, (evenBins_short (regular_pos l n)).mono ?_, ?_⟩
      · have hN : (0:ℝ) < regular l n := by exact_mod_cast regular_pos l n
        have h6 : (2:ℝ)/l ≤ 2 ^ (max L L' + 1) :=
          hL'.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
        rw [div_le_div_iff₀ hN hT, one_mul]
        rw [div_le_iff₀ hl] at h6
        refine le_of_mul_le_mul_left (h4.trans ?_) hl
        calc _ ≤ 2 ^ (max L L' + 1) * l * (regular l n:ℝ) := by gcongr
          _ = _ := by ring
      · simp only [U]
        rw [indicator_of_mem (mem_compl hX)]
        set y := histLoss f X (Q n)
        have hp : 0 < θ * cbrt n ^ 2 := by positivity
        have : y ≤ θ * cbrt n ^ 2 * y ^ 2 + 1 / (θ * cbrt n ^ 2) := by
          set p := θ * cbrt n ^ 2
          rw [← sub_nonneg]
          have e : p * y ^ 2 + 1 / p - y = ((p*y - 1/2)^2 + 3/4) / p := by field_simp; ring
          rw [e]; positivity
        linarith

/-- The bound on the bins: `dataWidth`, but at least 2/K. -/
def budgetWidth (a l : ℝ) (n : ℕ) (X : Fin n → ℝ) (s : ℝ → ℝ) : ℝ :=
  max (dataWidth a X s) (2 / (cap l n:ℝ))

theorem budgetWidth_ok {a : ℝ} (ha : 1 ≤ a) (hl : 0 < l) :
    WidthOk (max a (4/l)) (fun n => 1 / (regular l n:ℝ)) (budgetWidth a l) := by
  filter_upwards [cap_facts hl, dataWidth_ok ha] with n ⟨hn, hK, _, h1, _, h2, _⟩ h3 X s
  have hT : 0 < cbrt n := zero_lt_one.trans_le (cbrt_ge_one hn)
  have hK' : (0:ℝ) < cap l n := by exact_mod_cast hK
  have hN : (0:ℝ) < regular l n := by exact_mod_cast regular_pos l n
  have hb : (1:ℝ) ≤ 2 ^ capLevel X s := one_le_pow₀ (by norm_num)
  refine ⟨(h3 X s).1.trans (le_max_left _ _), le_trans ?_ (le_max_right _ _), max_le ?_ ?_⟩
  · rw [div_le_div_iff₀ hN hK', one_mul]
    exact_mod_cast h1.le
  · unfold dataWidth
    gcongr
    exact le_max_left _ _
  · rw [dataWidth, mul_one_div]
    calc 2 / (cap l n:ℝ) ≤ 4/l * 1 / cbrt n := by
          rw [mul_one, div_div, div_le_div_iff₀ hK' (by positivity)]
          linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **There is always an allowed partition**, for every sample and slope. -/
theorem capped_nonempty {a : ℝ} (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (s : ℝ → ℝ),
      ∃ B, capped l (fun n => 2 ^ b n) n B ∧ Short (budgetWidth a l n X s) B := by
  filter_upwards [cap_facts hl, grid_large hl hG] with n ⟨_, hK, h1, h2, _⟩ h3 X s
  refine ⟨_, regular_capped h1 h3, (evenBins_short (regular_pos l n)).mono
    (le_trans ?_ (le_max_right _ _))⟩
  have hK' : (0:ℝ) < cap l n := by exact_mod_cast hK
  have hN : (0:ℝ) < regular l n := by exact_mod_cast regular_pos l n
  rw [div_le_div_iff₀ hN hK', one_mul]
  exact_mod_cast h2.le

end OracleCount.SlopeBudget
