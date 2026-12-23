module

public import PhiFinite.SumsUpperPath
import Mathlib.Tactic

/-! # The upper half of claim (1) of `window_sums`

9.10 of `oracle/notes/phi-law-finite.md`: the kinks counted by the level are at most half of all
kinks, up to a small error. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- The numbers at the end. l is the length, b the density of the kinks, I the mean of the
positive kinks and J the sum of the levels. -/
theorem upper_num {x l b J U δ m N I : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hl : 0 ≤ l) (hb0 : 0 ≤ b)
    (hb : b ≤ 3) (hlm : l = δ*(N*m)) (hm : 0 ≤ m) (hδ : 0 < δ) (hN : 1 ≤ N)
    (hδU : 12*U*δ^3 ≤ x) (hI : b*l = 2*I)
    (h : J ≤ U*(m*δ^4) + m*(x/24*(N*δ)) + I/(1-x/12) + x/24*l) :
    2*J ≤ b*l + x*l := by
  have hr : 11/12 ≤ 1 - x/12 := by linarith
  have hr0 : 0 < 1 - x/12 := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = I/(1-x/12) := ⟨_, rfl⟩
  have hqr : q*(1-x/12) = I := by rw [hq, div_mul_cancel₀ _ hr0.ne']
  have hI3 : I ≤ 3*l/2 := by nlinarith
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg (by nlinarith) hr0.le
  have hq1 : q*(11/12) ≤ 3*l/2 := by nlinarith
  have hq2 : q*x ≤ 18*l/11*x := by
    have : q ≤ 18*l/11 := by linarith
    exact mul_le_mul_of_nonneg_right this hx.le
  have hml : m*δ ≤ l := by rw [hlm]; nlinarith
  have h1 : U*(m*δ^4) ≤ x/12*l := by
    have : U*(m*δ^4) = (U*δ^3)*(m*δ) := by ring
    rw [this]
    have h2 : U*δ^3 ≤ x/12 := by linarith
    have h3 : 0 ≤ m*δ := by positivity
    calc (U*δ^3)*(m*δ) ≤ x/12*(m*δ) := mul_le_mul_of_nonneg_right h2 h3
      _ ≤ x/12*l := by gcongr
  have h2 : m*(x/24*(N*δ)) = x/24*l := by rw [hlm]; ring
  rw [← hq] at h
  nlinarith

/-- **Claim (1) of `window_sums`, from above.** -/
theorem kink_upper_of : InOrder KinkUpper := by
  classical
  refine ⟨1, one_pos, fun x e hx hx1 he _ he1 => ⟨1, one_pos, fun U hU => ?_⟩⟩
  have hU0 : 0 < U := by linarith
  have hy : 0 < x/24 := by positivity
  obtain ⟨ρ₁, hρ₁, F⟩ := firm_missing e U (x/24) he he1 hU0 hy
  refine ⟨min ρ₁ 1, by positivity, fun ρ hρ hρ' => ⟨U/2, by positivity, fun s hs hs' => ?_⟩⟩
  have hsU : s < U := by linarith
  obtain ⟨Y₀, hY₀, F⟩ := F ρ hρ (hρ'.trans (min_le_left _ _))
  refine ⟨Y₀, hY₀, fun Y hY => ?_⟩
  have hY1 : 1 ≤ Y := hY₀.trans hY
  obtain ⟨h₁, hh₁, H2⟩ := window_shape e ρ s U Y (x/12) he he1 hρ (hρ'.trans (min_le_right _ _))
    hs hsU hY1 (by positivity) (by linarith)
  obtain ⟨h₂, -, F⟩ := F Y s hY hs hsU
  obtain ⟨h, hh⟩ : ∃ h, h = max h₁ h₂ := ⟨_, rfl⟩
  have hh1 : 1 ≤ h := hh₁.trans (hh ▸ le_max_left _ _)
  obtain ⟨K', w, hK', hw, -, H2⟩ := H2 h (hh ▸ le_max_left _ _)
  obtain ⟨t, -, H4⟩ := level_means 1 one_pos
  obtain ⟨N₁, H4⟩ := H4 e ρ s U Y h K' w he he1 hs hsU hY1 hh1 hK' hw (x/24) hy
  obtain ⟨δ₃, hδ₃, H5⟩ := quiet_prob Y (by linarith)
  refine ⟨N₁, fun N hN hN0 hN2 => ?_⟩
  obtain ⟨δ₄, hδ₄, H2⟩ := H2 1 1 N one_pos one_pos hN0 hN2
  obtain ⟨δ₅, hδ₅, H4⟩ := H4 N hN hN0 hN2
  obtain ⟨δ₆, hδ₆, F⟩ := F h N (hh ▸ le_max_right _ _) hN0 hN2
  obtain ⟨δ₀, hδ₀, hδl⟩ := small_all [δ₃, δ₄, δ₅, δ₆, 1, x/(12*U)]
    (by simp [hδ₃, hδ₄, hδ₅, hδ₆]; positivity)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hδl
  obtain ⟨m3, m4, m5, m6, m7, m8⟩ := hδl
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ?_⟩
  obtain ⟨L, F⟩ := F δ hδ (hδ'.trans m6)
  refine ⟨max L 1, fun m hl T _ => ?_⟩
  set S := odds N T
  have hSo : ∀ k ∈ S, Odd k := fun k hk => hk.1
  have hMe : Even (N*m) := hN2.mul_right m
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero, Nat.cast_zero, mul_zero] at hl
      linarith [le_max_right L 1]
    · exact h0
  have hM0 : 0 < N*m := Nat.mul_pos hN0 hm0
  have hδU : 12*U*δ^3 ≤ x := by
    have h1 := hδ'.trans m8
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : δ^3 ≤ δ := pow_le_of_le_one hδ.le (hδ'.trans m7) (by norm_num)
    calc 12*U*δ^3 ≤ 12*U*δ := by gcongr
      _ ≤ x := by linarith
  have hshape (c : ℕ) (hc : c < m) (g : ℕ → ℝ) (hQ : Quiet δ Y (c*N) g) :=
    H2 δ (N*m) c S g hδ (hδ'.trans m4) hMe
      (by rw [mul_comm N m]; exact Nat.mul_le_mul_right N hc) hSo hQ
  obtain ⟨kb, ki, kb0, kb3⟩ := kinks_pos_half hδ he he1 hSo hM0
  set Kp := fun g => kinkSum δ g (chain δ e S (N*m) g) fun i p j => 0 < kink δ g i p j
  have hr0 : 0 < 1 - x/12 := by linarith
  -- the four means
  have mA : Measurable fun g => ENNReal.ofReal U *
      ∑ c ∈ Finset.range m, {g | ¬ Quiet δ Y (c*N) g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) g :=
    (Finset.measurable_fun_sum _ fun c _ =>
      measurable_one.indicator (quiet_measurable δ Y (c*N))).const_mul _
  have mB : Measurable fun g => ∑ c ∈ Finset.range m, nearVol δ e ρ s U Y h S N (N*m) c g :=
    Finset.measurable_fun_sum _ fun c _ => nearVol_measurable hδ he ρ s U Y h S N _ c
  have mC : Measurable fun g => ENNReal.ofReal (Kp g / (1 - x/12)) :=
    ((kinkPos_measurable δ e S (N*m)).div_const _).ennreal_ofReal
  have rA : ∫⁻ g, ENNReal.ofReal U * ∑ c ∈ Finset.range m,
      {g | ¬ Quiet δ Y (c*N) g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) g ∂gaussLaw ≤
      ENNReal.ofReal (U * ∑ c ∈ Finset.range m, δ^4) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun c _ =>
      measurable_one.indicator (quiet_measurable δ Y (c*N)), ENNReal.ofReal_mul hU0.le,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    gcongr with c hc
    exact quiet_rare (H5 δ _ hδ (hδ'.trans m3))
  have rB : ∫⁻ g, ∑ c ∈ Finset.range m, nearVol δ e ρ s U Y h S N (N*m) c g ∂gaussLaw ≤
      ENNReal.ofReal (∑ c ∈ Finset.range m, x/24*(N*δ)) := by
    rw [lintegral_finsetSum _ fun c _ => nearVol_measurable hδ he ρ s U Y h S N _ c,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    gcongr with c hc
    have hc := Finset.mem_range.1 hc
    exact (H4 δ (N*m) c S hδ (hδ'.trans m5) hMe
      (by rw [mul_comm N m]; exact Nat.mul_le_mul_right N hc) hSo
      fun g hQ => (hshape c hc g hQ).1).1
  have rC : ∫⁻ g, ENNReal.ofReal (Kp g / (1 - x/12)) ∂gaussLaw =
      ENNReal.ofReal ((∫ g, Kp g ∂gaussLaw) / (1 - x/12)) := by
    rw [← integral_div, ofReal_integral_eq_lintegral_ofReal (ki.div_const _)
      (ae_of_all _ fun g => div_nonneg (kinks_nonneg _ _ _ _ : 0 ≤ Kp g) hr0.le)]
  have rD := F m S (hl.trans' (le_max_left _ _)) hSo
  -- the levels
  have rJ : ENNReal.ofReal (∑ c ∈ Finset.range m, levelKink δ e ρ Y s U N m c T) =
      ∫⁻ g, ∑ c ∈ Finset.range m, passVol δ e ρ s U Y S N (N*m) c g ∂gaussLaw := by
    rw [ENNReal.ofReal_sum_of_nonneg fun c _ => levelKink_nonneg hsU.le δ e ρ Y N m c T,
      lintegral_finsetSum _ fun c _ => passVol_measurable hδ he ρ s U Y S N _ c]
    exact Finset.sum_congr rfl fun c _ => levelKink_lintegral hδ he ρ Y hsU.le N m c T
  have key : ENNReal.ofReal (∑ c ∈ Finset.range m, levelKink δ e ρ Y s U N m c T) ≤
      ENNReal.ofReal (U * ∑ c ∈ Finset.range m, δ^4 + ∑ c ∈ Finset.range m, x/24*(N*δ) +
        (∫ g, Kp g ∂gaussLaw) / (1 - x/12) + x/24*(δ*(N*m : ℕ))) := by
    have P (g : ℕ → ℝ) : ∑ c ∈ Finset.range m, passVol δ e ρ s U Y S N (N*m) c g ≤
        ENNReal.ofReal U * ∑ c ∈ Finset.range m,
          {g | ¬ Quiet δ Y (c*N) g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) g +
        ∑ c ∈ Finset.range m, nearVol δ e ρ s U Y h S N (N*m) c g +
        ENNReal.ofReal (Kp g / (1 - x/12)) +
        ∑ c ∈ Finset.range m, missVol δ e ρ s U Y h S N (N*m) c g :=
      upper_path hs (by linarith) (by linarith)
        fun c hc hQ i p j hm u hu hf => ((hshape c hc g hQ).2.1 i p j hm u hu).2 hf
    rw [rJ]
    refine (lintegral_mono P).trans ?_
    have mAB : Measurable fun g => ENNReal.ofReal U * ∑ c ∈ Finset.range m,
        {g | ¬ Quiet δ Y (c*N) g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) g +
        ∑ c ∈ Finset.range m, nearVol δ e ρ s U Y h S N (N*m) c g := mA.add mB
    have mABC : Measurable fun g => ENNReal.ofReal U * ∑ c ∈ Finset.range m,
        {g | ¬ Quiet δ Y (c*N) g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) g +
        ∑ c ∈ Finset.range m, nearVol δ e ρ s U Y h S N (N*m) c g +
        ENNReal.ofReal (Kp g / (1 - x/12)) := mAB.add mC
    rw [lintegral_add_left mABC, lintegral_add_left mAB, lintegral_add_left mA, rC]
    have p1 : 0 ≤ U * ∑ c ∈ Finset.range m, δ^4 := by positivity
    have p2 : 0 ≤ ∑ c ∈ Finset.range m, x/24*(N*δ) := by positivity
    have p3 : 0 ≤ (∫ g, Kp g ∂gaussLaw) / (1 - x/12) :=
      div_nonneg (integral_nonneg fun g => (kinks_nonneg _ _ _ _ : 0 ≤ Kp g)) hr0.le
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) p3,
      ENNReal.ofReal_add p1 p2]
    exact add_le_add (add_le_add (add_le_add rA rB) le_rfl) rD
  rw [ENNReal.ofReal_le_ofReal_iff (by
    have := integral_nonneg (μ := gaussLaw) (f := Kp) fun g => kinks_nonneg _ _ _ _
    have : 0 ≤ (∫ g, Kp g ∂gaussLaw) / (1 - x/12) := div_nonneg this hr0.le
    positivity)] at key
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at key
  unfold KinkUpper
  exact upper_num hx hx1 (by positivity) kb0 kb3 (by push_cast; ring) (by positivity) hδ
    (by exact_mod_cast hN0) hδU kb key

end OracleCount.PhiFinite
