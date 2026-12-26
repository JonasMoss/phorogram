module

public import PseudoRegular.ChainChild
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open Real

def shiftNet (k M : ℕ) (b : ℝ) : Finset (ChainRow k → ℝ) := by
  classical
  exact Finset.univ.image (fun x : ChainRow k → Fin (128*M+1) =>
    fun i => (x i).val * (2*b/(128*M)) - b)

theorem shiftNet_card (k M : ℕ) (b : ℝ) :
    (shiftNet k M b).card ≤ (128*M+1)^(Fintype.card (ChainRow k)) := by
  unfold shiftNet
  refine Finset.card_image_le.trans ?_
  simp

variable {k M : ℕ} {b r : ℝ}

theorem shiftNet_bound (hm : 0 < M) (hb : 0 < b) {a : ChainRow k → ℝ}
    (ha : a ∈ shiftNet k M b) (i : ChainRow k) : |a i| ≤ b := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
  have hi : ((x i).val:ℝ) ≤ 128*M := by
    exact_mod_cast (show (x i).val ≤ 128*M by omega)
  rw [abs_le]
  dsimp
  have he := mul_le_mul_of_nonneg_right hi (show 0 ≤ 2*b/(128*M) by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at he
  exact ⟨by linarith [show 0 ≤ ((x i).val:ℝ) * (2*b/(128*M)) by positivity],by linarith⟩

theorem shiftNet_cover (hm : 0 < M) (hb : 0 < b) (hr : 4/(128*M) ≤ r)
    (w : ChainRow k → ℝ) (hw : ∀ i, |w i| ≤ b) :
    ∃ a ∈ shiftNet k M b, ∀ i, |w i - a i| ≤ b*r/2 := by
  let d := 2*b/(128*M)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ b*r/2 := by
    have hh := mul_le_mul_of_nonneg_left hr hb.le
    unfold d
    calc
      _ = b * (4/(128*M))/2 := by ring
      _ ≤ _ := by linarith
  have hx (i) : ∃ j : Fin (128*M+1), |w i - (j.val * d - b)| ≤ b*r/2 := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hw i)
    have hp : 0 ≤ (w i+b)/d := div_nonneg (by linarith) hd.le
    have hP : (w i+b)/d ≤ 128*M := by
      rw [div_le_iff₀ hd]
      unfold d
      rw [mul_div_cancel₀ _ (by positivity)]
      linarith
    have hh : ⌊(w i+b)/d⌋₊ ≤ 128*M := by exact_mod_cast ((Nat.floor_le hp).trans hP)
    refine ⟨⟨_,Nat.lt_succ_of_le hh⟩,?_⟩
    dsimp
    have h3 := (le_div_iff₀ hd).mp (Nat.floor_le hp)
    have h4 := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((w i+b)/d))
    rw [abs_le]
    constructor <;> linarith
  choose x hx using hx
  exact ⟨_, Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩, hx⟩


/-- The polynomial grid size is absorbed by independent trials.
Cubic lattice sizes remove rounding in the number of trials. -/
theorem shiftNet_scale (k : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    {Q : ℕ → Prop} (hq : ∀ᶠ M in atTop, Q M) :
    ∃ M : ℕ, 1 ≤ M ∧ Q M ∧ ∀ b : ℝ, ∀ N : ℕ, (M:ℝ)^(1/3:ℝ) ≤ N →
      ((shiftNet k M b).card : ℝ) * (1-p)^N ≤ 1/2 := by
  let m := Fintype.card (ChainRow k)
  have hg : 0 ≤ 1-p := by linarith
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one (3*m) hg (by linarith)).const_mul
    ((129:ℝ)^m)
  rw [mul_zero] at ht
  obtain ⟨n,⟨hn,h1⟩,hq'⟩ := (((eventually_ge_atTop (1:ℕ)).and
    (ht.eventually_le_const (by norm_num : (0:ℝ)<1/2))).and
      ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).eventually hq)).exists
  refine ⟨n^3,one_le_pow₀ hn,hq',fun b N hN => ?_⟩
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)] at hN
  norm_num at hN
  have hn' : n ≤ N := by exact_mod_cast hN
  have hb : ((shiftNet k (n^3) b).card:ℝ) ≤ (129:ℝ)^m * n^(3*m) := by
    apply le_trans (Nat.cast_le (α := ℝ) |>.mpr (shiftNet_card k _ b))
    push_cast
    rw [pow_mul,← mul_pow]
    have h3 : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hn)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [← mul_assoc] at h1
  exact le_trans (mul_le_mul hb (pow_le_pow_of_le_one hg (by linarith) hn')
    (by positivity) (by positivity)) h1

end OracleCount.PseudoRegular
