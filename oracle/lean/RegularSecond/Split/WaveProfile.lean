module
public import RegularSecond.Split.WavePhase

/-! # Comparing the sum of both projections with the target profile -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split.Wave
open LineValues
variable {ψ ψ' : ℝ → ℝ} {N : ℕ} {R h a ω b β I V W D ε κ T : ℝ}

variable {rev : Bool} {P : Curve}

set_option maxHeartbeats 600000 in
theorem profile (H : Bdd ψ ψ' R) (hR : R ≤ 1/32) (hI : ∫ x, ψ x ^ 2 = I)
    (hI0 : 0 < I) (hκ : 0 < κ) (hκ1 : κ ≤ 1/1000) (hκ2 : 304*κ*D ≤ ε)
    (hN : 0 < N) (hNκ : 1 ≤ κ*N) (hNT : T ≤ κ*N)
    (hb : β^2*N^2*I = D * LineValues.scale N)
    (hp : ∀ h a, 0 < h → P h a = S β ψ N h (a-2) + S β ψ N h (a-center rev N))
    (hnear : ∀ h a, Win N h → band N κ h →
      |S β ψ N h a - 4 * β^2 * N^2 * J ψ (freq N h) (arg h a)| ≤ 120 * κ * (β^2*N^2*I))
    (hfar : ∀ h a, Win N h → T ≤ |1/h - N| → S β ψ N h a ≤ 3 * (β^2*N^2*I)) :
    Waves rev N D ε κ T P := by
  let X := β^2*N^2*I
  let A := 4 * β^2*N^2
  have hX : 0 ≤ X := by unfold X; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hAX : A*I = 4*X := by unfold X A; ring
  have hsmall : 120 * κ * X ≤ X/8 := by
    have hh := mul_le_mul_of_nonneg_right hκ1 hX
    linarith
  have up (h a : ℝ) (hw : Win N h) : S β ψ N h a ≤ 6*X := by
    by_cases ht : T ≤ |1/h-N|
    · exact (hfar h a hw ht).trans (by linarith)
    have hband : band N κ h := (not_le.mp ht).le.trans hNT
    have hj := mul_le_mul_of_nonneg_left ((J_le H (freq N h) (arg h a)).trans_eq hI) hA
    have he : S β ψ N h a - A * J ψ (freq N h) (arg h a) ≤ X/8 :=
      (abs_le.mp (hnear h a hw hband)).2.trans hsmall
    linarith
  constructor
  · intro h a hw
    rw [hp h a hw.1,mul_assoc (12:ℝ),← hb]
    change _ ≤ 12*X
    linarith only [up h (a-2) hw,up h (a-center rev N) hw]
  · let u := 1/((N:ℝ)+offset rev)
    have hz := z_mem rev
    have hu : 0 < u := by have := hz.1; unfold u; positivity
    have hμ : 1/u = (N:ℝ)+offset rev := by unfold u; rw [one_div_one_div]
    have hu' : |1/u - N| ≤ 1/2 := by rw [hμ,add_sub_cancel_left,abs_of_nonneg hz.1]; exact hz.2
    have hN0 : (0:ℝ) ≤ N := by positivity
    have hw : Win N u := ⟨hu,by linarith [mul_le_mul_of_nonneg_right hκ1 hN0]⟩
    have hband : band N κ u := by unfold band; linarith
    obtain ⟨h1,h2⟩ := pair_peak H hR hN (by linarith) hband hμ
    rw [hI] at h1 h2
    have high (a : ℝ) (hj : 15/16 * I ≤ J ψ (freq N u) (arg u a)) :
        7/2 * X ≤ S β ψ N u a := by
      have hk : -(X/8) ≤ S β ψ N u a - A * J ψ (freq N u) (arg u a) :=
        (neg_le_neg hsmall).trans (abs_le.mp (hnear u a hw hband)).1
      linarith only [hk,hAX,hX,mul_le_mul_of_nonneg_left hj hA]
    rw [hp u 0 hu,mul_assoc (7:ℝ),← hb]
    change 7*X ≤ _
    exact le_trans (le_of_eq (by ring)) (add_le_add (high (0-2) h1) (high (0-center rev N) h2))
  · intro h a hw ht
    rw [hp h a hw.1,mul_assoc (6:ℝ),← hb]
    linarith only [hfar h (a-2) hw ht,hfar h (a-center rev N) hw ht]
  · intro h hw hband hphase
    have hh := pair_cancel H hN hband hphase
    rw [hI] at hh
    have h1 := abs_le.mp (hnear h (0-2) hw hband)
    have h2 := abs_le.mp (hnear h (0-center rev N) hw hband)
    have h3 := mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hA
    have h4 := mul_le_mul_of_nonneg_left (abs_le.mp hh).2 hA
    have h5 : 304*κ*X ≤ ε * LineValues.scale N := by
      unfold X; rw [hb,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hκ2 (LineValues.scale_nonneg _)
    rw [hp h 0 hw.1,mul_assoc (4:ℝ),← hb,abs_le]
    unfold A at h3 h4; unfold X at h5
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3,h4,h5]

end OracleCount.RegularSecond.Split.Wave
