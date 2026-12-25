module

public import TameBins.NearLaw
import Mathlib.Tactic

/-!
# The observations in a window, for every density

The lemmas on windows of `LineCount.Events` without the condition that the density is square
integrable. `win_transfer`: what is mostly true for samples of the conditional density is mostly true
for the observations in the window. `win_sup`: all count errors in a window at once.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins
open OracleCount OracleCount.LineCount GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {u w q : ℝ} {n : ℕ}

/-- No observation in a set whose expected number of observations is at most δ/2. -/
theorem mostly_empty (hf : Density f) {S : ℕ → Set ℝ} {δ : ℝ}
    (hS : ∀ᶠ n : ℕ in atTop, MeasurableSet (S n) ∧ n*(tailLaw f).real (S n) ≤ δ/2) :
    LMostly f δ fun n X => ∀ i, X i ∉ S n := by
  have := hf.tail
  refine LMostly.of_mean (c := fun _ => 1/2) ?_
  filter_upwards [hS] with n ⟨h1, h2⟩
  obtain ⟨m1, m2, -, -⟩ := tally_moments (n := n) (ν := tailLaw f) h1
  refine ⟨by norm_num, fun X => tally X (S n), ae_of_all _ fun X => Nat.cast_nonneg _, m1,
    by rw [m2]; linarith, ae_of_all _ fun X hX i hi => ?_⟩
  have h3 : 0 < tally X (S n) := Finset.card_pos.mpr ⟨i, mem_inside.mpr hi⟩
  have h4 : (1:ℝ) ≤ tally X (S n) := by exact_mod_cast h3
  linarith

/-- The number of observations in a window. -/
theorem win_count (h : Win f u w q) (hf : Density f) {δ : ℝ} (hδ : 0 < δ) :
    LMostly f δ fun n X => ((tally X (Ico u (u+w)) : ℝ) - n*q)^2 ≤ 2*(n*q)/δ := by
  have := hf.tail
  have hq := h.hq
  refine LMostly.of_mean (c := fun n => 2*(n*q)/δ) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, -, m3, m4⟩ := tally_moments (n := n) (ν := tailLaw f)
    (measurableSet_Ico (a := u) (b := u+w))
  rw [h.real] at m3 m4
  exact ⟨by positivity, _, ae_of_all _ fun X => sq_nonneg _, m3,
    m4.trans_eq (by field_simp), ae_of_all _ fun X hX => hX⟩

/-- The window has many observations. -/
theorem win_count_large (h : Win f u w q) (hf : Density f) {δ : ℝ} (hδ : 0 < δ) (N₀ : ℕ) :
    LMostly f δ fun _ X => N₀ ≤ tally X (Ico u (u+w)) := by
  have hq := h.hq
  refine (win_count h hf hδ).transfer le_rfl ?_
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)*q) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hq
  filter_upwards [h1.eventually_ge_atTop (2*N₀+8/δ+1)] with n hn X hX
  have h8 : 0 < 8/δ := by positivity
  by_contra! hlt
  have h2 : (tally X (Ico u (u+w)) : ℝ) < N₀ := by exact_mod_cast hlt
  have h3 : (0:ℝ) ≤ tally X (Ico u (u+w)) := Nat.cast_nonneg _
  have h4 : n*q/2 < n*q - tally X (Ico u (u+w)) := by linarith
  have h5 : (n*q/2)^2 < ((tally X (Ico u (u+w)) : ℝ) - n*q)^2 := by nlinarith
  have h6 : 2*(n*q)/δ = 8/δ*(n*q)/4 := by ring
  rw [h6] at hX
  nlinarith

/-- **Transfer to a window.** -/
theorem win_transfer (h : Win f u w q) (hf : Density f) {δ δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : SharpCount.Mostly (unitFun f u w q) δ P) (hδ : 0 ≤ δ) :
    LMostly f (2*δ+δ₁) fun _ X => P _ (sub u w (inside X (Ico u (u+w))) X) := by
  classical
  have := hf.tail
  have hφ := h.h1.law_ext
  obtain ⟨N₀, hN⟩ := eventually_atTop.mp hP
  choose! E hE hE1 hE2 using hN
  have h1 : LMostly f (2*δ) fun _ X => N₀ ≤ tally X (Ico u (u+w)) →
      P _ (sub u w (inside X (Ico u (u+w))) X) := by
    refine LMostly.of_mean (c := fun _ => 1/2) (Eventually.of_forall fun n => ?_)
    let V (k : ℕ) (Y : Fin k → ℝ) : ℝ := if N₀ ≤ k then (E k)ᶜ.indicator (fun _ => 1) Y else 0
    have hpr := h.h1.dens.prob
    obtain ⟨i1, i2⟩ := sub_integral h.piece (n := n) hf (V := V) (b := fun _ => δ)
      (fun k => by
        by_cases hk : N₀ ≤ k
        · simp only [V, hk, ite_true]
          exact (integrable_const _).indicator (hE k hk).compl
        · simp only [V, hk, ite_false]; exact integrable_zero _ _ _)
      (fun k => by
        by_cases hk : N₀ ≤ k
        · simp only [V, hk, ite_true]
          rw [integral_indicator_const _ (hE k hk).compl, smul_eq_mul, mul_one, hφ]
          exact hE1 k hk
        · simp only [V, hk, ite_false, integral_zero]; exact hδ)
    rw [integral_const, probReal_univ, one_smul] at i2
    refine ⟨by norm_num, _, ae_of_all _ fun X => ?_, i1, i2.trans (by linarith),
      ae_of_all _ fun X hX hk => ?_⟩
    · simp only [V]; split_ifs
      · exact indicator_nonneg (fun _ _ => zero_le_one) _
      · exact le_rfl
    · by_contra hbad
      have h3 : N₀ ≤ (inside X (Ico u (u+w))).card := hk
      simp only [V, h3, ite_true] at hX
      rw [indicator_of_mem (fun h4 => hbad (hE2 _ h3 _ h4))] at hX
      norm_num at hX
  exact (h1.and (win_count_large h hf hδ₁ N₀) (by positivity) hδ₁.le).transfer le_rfl
    (Eventually.of_forall fun n X hX => hX.1 hX.2)

/-- **All count errors in a window.** -/
theorem win_sup : ∃ A : ℝ, 0 < A ∧ ∀ (f : ℝ → ℝ) (u w q : ℝ), Density f → Win f u w q →
    ∀ n : ℕ, 0 < n → ∃ Z : (Fin n → ℝ) → ℝ, (∀ᵐ X ∂OracleCount.sampleLaw n (tailLaw f), 0 ≤ Z X) ∧
      Integrable Z (OracleCount.sampleLaw n (tailLaw f)) ∧
      (∫ X, Z X ∂OracleCount.sampleLaw n (tailLaw f)) ≤ A*q/n ∧
      ∀ᵐ X ∂OracleCount.sampleLaw n (tailLaw f), ∀ l r, u ≤ l → l ≤ r → r ≤ u+w →
        massErr f X l r ^ 2 ≤ Z X := by
  obtain ⟨M, hM, hsup⟩ := sup_stat
  refine ⟨2*M+4, by positivity, fun f u w q hf h n hn => ?_⟩
  have := hf.tail
  have hw := h.hw
  have hq := h.hq
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  choose K hKi hKe hK using hsup _ _ h.h1.dens
  obtain ⟨i1, i2⟩ := sub_integral h.piece (n := n) hf (V := K) (b := fun k => M*k) hKi hKe
  obtain ⟨m1, m2, m3, m4⟩ := tally_moments (n := n) (ν := tailLaw f)
    (measurableSet_Ico (a := u) (b := u+w))
  rw [h.real] at m2 m3 m4
  rw [integral_const_mul, m2] at i2
  have key : ∀ᵐ X ∂OracleCount.sampleLaw n (tailLaw f), ∀ l r, u ≤ l → l ≤ r → r ≤ u+w →
      massErr f X l r ^ 2 ≤ (2*K _ (sub u w (inside X (Ico u (u+w))) X) +
        2*((tally X (Ico u (u+w)):ℝ) - n*q)^2)/n^2 := by
    filter_upwards [sub_ae h.piece hf hK] with X hX l r hl hlr hr
    have hS := sub_subSample X u hw
    obtain ⟨a, rfl⟩ : ∃ a, l = u+w*a := ⟨(l-u)/w, by field_simp; ring⟩
    obtain ⟨b, rfl⟩ : ∃ b, r = u+w*b := ⟨(r-u)/w, by field_simp; ring⟩
    have ha : 0 ≤ a := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ w*a) hw
    have hab : a ≤ b := le_of_mul_le_mul_left (by linarith : w*a ≤ w*b) hw
    have hb : b ≤ 1 := le_of_mul_le_mul_left (by linarith : w*b ≤ w*1) hw
    have h1 := hX a b ha hab hb
    have h2 := hS a b ha hb
    have hm0 := h.h1.dens.mono hab
    have hm1 : OracleCount.prim (ext (unitFun f u w q)) b -
        OracleCount.prim (ext (unitFun f u w q)) a ≤ 1 := by
      have e1 := h.h1.dens.mono ha
      have e2 := h.h1.dens.mono hb
      have e3 := h.h1.dens.prim_one
      have e4 : OracleCount.prim (ext (unitFun f u w q)) 0 = 0 := prim_zero
      linarith
    set k := (inside X (Ico u (u+w))).card
    have hk : (tally X (Ico u (u+w)):ℝ) = k := rfl
    set Y := sub u w (inside X (Ico u (u+w))) X
    set d := OracleCount.prim (ext (unitFun f u w q)) b -
      OracleCount.prim (ext (unitFun f u w q)) a with hd
    have h3 : n*massErr f X (u+w*a) (u+w*b) = k*massErr (ext (unitFun f u w q)) Y a b +
        (k - n*q)*d := by
      have h4 : OracleCount.prim f (u+w*b) - OracleCount.prim f (u+w*a) = q*d := by
        rw [OracleCount.prim, OracleCount.prim, intervalIntegral.integral_interval_sub_left
          hf.integrable.intervalIntegrable hf.integrable.intervalIntegrable, h.prim ha hab hb]
      rw [massErr, massErr, h4, ← hd]
      linarith
    rw [le_div_iff₀ (by positivity), hk]
    have h5 : massErr f X (u+w*a) (u+w*b)^2*(n:ℝ)^2 = (k*massErr (ext (unitFun f u w q)) Y a b +
        (k - n*q)*d)^2 := by rw [← h3]; ring
    rw [h5]
    have h6 : ((k - n*q)*d)^2 ≤ (k - n*q)^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (sub_nonneg.mpr hm0) hm1)
    nlinarith [sq_nonneg (k*massErr (ext (unitFun f u w q)) Y a b - (k - n*q)*d)]
  refine ⟨_, ?_, ((i1.const_mul 2).add (m3.const_mul 2)).div_const _, ?_, key⟩
  · filter_upwards [key] with X hX
    exact (sq_nonneg _).trans (hX u u le_rfl le_rfl (by linarith))
  · rw [integral_div, integral_add' (i1.const_mul 2) (m3.const_mul 2), integral_const_mul,
      integral_const_mul, div_le_div_iff₀ (by positivity) hn']
    have : (2*(∫ X : Fin n → ℝ, K _ (sub u w (inside X (Ico u (u+w))) X)
        ∂OracleCount.sampleLaw n (tailLaw f)) + 2*(∫ X, ((tally X (Ico u (u+w)):ℝ) - n*q)^2
        ∂OracleCount.sampleLaw n (tailLaw f))) ≤ (2*M+4)*(n*q) := by linarith
    calc _ ≤ (2*M+4)*(n*q)*n := mul_le_mul_of_nonneg_right this hn'.le
      _ = _ := by ring

end TameBins
