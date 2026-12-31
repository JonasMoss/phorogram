module
public import GridCounts.StableSlideRiseScale
public import GridCounts.StableSlideRiseTiny
import Mathlib.Tactic

/-! # A group of tiny bins fits in the test interval

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The long bin is found at depth 17d. Use the pair estimate at depth 8d, with enough room to keep every intervening tiny bin inside a quarter-cell.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem fine_length :
    ∀ᶠ d : ℕ in atTop, 4*(slideSpan (17*d):ℝ) ≤ 2^(69*d) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num : (1:ℝ) < 2)).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/(4*69^5)))] with d hd h
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h₁ : (d:ℝ)^5 ≤ 1/(4*69^5)*2^d := (div_le_iff₀ (by positivity)).mp h
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 4*(17*(d:ℝ))+1)
    (show 4*(17*(d:ℝ))+1 ≤ 69*d by linarith only [hd']) 5
  have h₃ : 4*(4*(17*(d:ℝ))+1)^5 ≤ 2^d := by
    linarith only [h₁,h₂]
  unfold slideSpan longSpan
  push_cast
  rw [show 69*d = d+4*(17*d) by omega,pow_add]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₃ (by positivity))

private theorem pairRoom_span :
    ∀ᶠ d : ℕ in atTop, 4*(slideSpan (17*d):ℝ) ≤ 2^(72*d) := by
  filter_upwards [fine_length] with d hd
  exact hd.trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem pairRoom {G : ℝ} :
    ∀ᶠ d : ℕ in atTop, ∀ {t h : ℝ}, 0 < t →
      let L := (2:ℝ)^(80*d)*h
      let b := 1/((2:ℝ)^(80*d)*t^2)
      1/((2:ℝ)^(8*d)*t^2) ≤ L → L ≤ (64*G+2)/((2:ℝ)^(8*d)*t^2) →
        3*h ≤ b ∧ slideSpan (17*d)*b ≤ L/4 ∧ L ≤ 1/t^2 ∧
        4*((2:ℝ)^(8*(16*d))/t^2)*slideTime (17*d) t ≤ ((2:ℝ)^(8*(17*d))/t^2)^2 := by
  filter_upwards [pairRoom_span,riseLength_gap,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
      (max (3*(64*G+2)) (64*G+2))] with d hspan hgap hG t h ht L b hl hr
  have hG' := hG.trans (pow_le_pow_right₀ (by norm_num) (show d ≤ 8*d by omega))
  have h₁ : 3*L ≤ 1/t^2 := calc
    _ ≤ 3*((64*G+2)/(2^(8*d)*t^2)) := by gcongr
    _ = (3*(64*G+2)/2^(8*d))/t^2 := by rw [div_div,mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr
      ((le_max_left _ _).trans hG')) (sq_nonneg _)
  refine ⟨?_,?_,by linarith only [h₁,show 0 < 1/t^2 by positivity],?_⟩
  · unfold b
    rw [mul_comm (2^(80*d):ℝ),← div_div,le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by unfold L; ring)) h₁
  · refine le_trans ?_ (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 4))
    unfold b
    rw [show 80*d = 72*d+8*d by omega,pow_add]
    field_simp
    linarith only [hspan]
  have h₂ : (2:ℝ)^(8*(16*d))*riseLength d ≤ (2:ℝ)^(8*(17*d))/2 := by
    linarith only [hgap,show 0 < (2:ℝ)^(8*(16*d)) by positivity]
  unfold slideTime
  rw [div_pow,mul_pow,← pow_mul,← pow_mul,show 4*(17*d)*2 = 8*(17*d) by omega]
  unfold riseLength at h₂
  push_cast at h₂ ⊢
  field_simp
  linarith only [h₂]

theorem Route.pair_rise {S : Set ℝ} {r D F b Z L : ℝ} {y : ℕ → ℝ} {m i k Q : ℕ}
    (hy : Route S 0 r y m) (hD : 0 < D) (hF : 0 < F) (hb : 0 < b)
    (hQ : Q*b ≤ L/4) (hZ : 4*F*Z ≤ D^2) (hik : i < k) (hk : k < m)
    (hi : b ≤ y (i+1)-y i) (hsmall : y (i+1)-y i ≤ D/2) (hw : D < y (k+1)-y k)
    (hcount : k-i ≤ Q) (hspan : y (k+1)-y i ≤ Z) :
    ∃ a c : ℕ, i ≤ a ∧ a < c ∧ c ≤ k ∧ b ≤ y (a+1)-y a ∧ y c-y (a+1) ≤ L/4 ∧
      F ≤ y (c+1)-y c ∧ y (a+1)-y a + 3*F/4 ≤ y (c+1)-y c := by
  obtain ⟨a,c,ha,hac,hc,hb',ht,hf,hgap⟩ := hy.width_rise_over_tiny hD hF hb hik hk hi
    hsmall hw ((mul_le_mul_of_nonneg_left hspan (by positivity)).trans hZ)
  refine ⟨a,c,ha,hac,hc,hb',?_,hf,hgap⟩
  have hs := sum_le_sum (s := Ico (a+1) c) (fun u hu =>
    (ht u (mem_Ico.mp hu).1 (mem_Ico.mp hu).2).le)
  rw [sum_Ico_sub y hac,sum_const,nsmul_eq_mul,Nat.card_Ico] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show c-(a+1) ≤ Q by omega))
    hb.le).trans hQ)

end OracleCount.GridCone
