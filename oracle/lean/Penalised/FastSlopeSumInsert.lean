module
public import Penalised.FastSlopeSumMarked
import Mathlib.Tactic

/-! Pathwise insertion on the logarithmic width scale. The perturbation may be any bounded additive mark. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumInsert
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce SlopeSumMany ShapeResidual ShapeSplit SlopeSumMarked SlopeSumBounds SlopeSumEnvelope
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
variable {Q : Measure ℝ}
variable {k : ℕ} {ε : ℝ}

def factor (α l U M : ℝ) :=
  2*(2*SlopeSumMarked.unitCost α U+1) + SlopeSumMarked.cost α l U M + 12*SlopeSumMarked.multiplier α U

def Allows (n : ℕ) (Y : Fin n → ℝ) (α w h L ε : ℝ) :=
  ∀ p ∈ Icc (L/2) (2*L), ∀ G, Spaced w G → G.card*tileWidth h L ≤ 2 →
    ∀ H : ℝ × ℝ → ℝ, (∀ e, |H e| ≤ L) →
    ∀ B, Valid w B → ∃ C, Valid w C ∧ (∀ x ∈ G, IsKnot C x) ∧
      h*(∑ e ∈ B, marked α p Y H e) ≤ h*(∑ e ∈ C, marked α p Y H e) + ε

theorem positive (hl : 0 < l) (hU : 0 < U) (α M : ℝ) :
    0 ≤ factor α l U M := by
  have := drift_nonneg hl M
  unfold factor SlopeSumMarked.cost SlopeSumMarked.unitCost SlopeSumMarked.multiplier
  positivity

theorem good (hmod : MarkedCell.Model f g l U M)
    (hr : ShapeResidual.Ready n w K α l M h L) (ha : 0 ≤ α) (hw : 0 < w)
    (hn : 6*w ≤ h) (hh : ShapeHeight.Heights f Y w l U K)
    (ht : T ∈ Icc 0 (2*L)) (hp : ShapePairRate.Packing (densLaw f) w (h*L^3) T Y R) :
    Allows n Y α w h L (2*factor α l U M/L^3 + h * SlopeSumMarked.multiplier α U * R) := by
  intro p hprice G hG hg H hH B hb
  have hL := hr.level
  have hl : 0 < L := by linarith
  have hU := hmod.pos.trans_le hmod.ordered
  have hA : Good f g Y α p w h L l U M K :=
    ⟨hmod,hr,ha,⟨by linarith [hprice.1],hprice.2⟩,hw,hn,hh⟩
  have hm : 0 ≤ SlopeSumMarked.multiplier α U := by unfold SlopeSumMarked.multiplier; positivity
  have hk : 0 ≤ (2*SlopeSumMarked.unitCost α U+1)*L := by
    unfold SlopeSumMarked.unitCost;positivity
  have hhh := hr.pos
  have hu := hn.trans (le_mul_of_one_le_right hhh.le (one_le_pow₀
    (by linarith : 1 ≤ L) (n := 3)))
  obtain ⟨C,hC,hcut,hb⟩ := prescribe hb hw hk (hA.split hH) hm (hA.local_cost hH)
    hG hu ht.1 hp
  have hT := mul_le_mul_of_nonneg_left ht.2
    (show 0 ≤ h * SlopeSumMarked.multiplier α U * G.card by positivity)
  have hc : h * G.card * L * factor α l U M ≤ 2 * factor α l U M / L^3 := by
    rw [le_div_iff₀ (by positivity)]
    unfold tileWidth at hg
    linarith only [mul_le_mul_of_nonneg_right hg (positive hmod.pos hU α M)]
  unfold factor at hc ⊢
  exact ⟨C,hC,hcut,by linarith only [hc,hT,mul_le_mul_of_nonneg_left hb hhh.le]⟩

theorem arbitrary (hB : Valid w B) (hw : 0 < w) (hG : Spaced w G) :
    ∃ C, Valid w C ∧ ∀ x ∈ G, IsKnot C x := by
  obtain ⟨C,_,hc,_,hk,_⟩ := many (F := fun _ => 0) (H := fun _ => 0) (M := 0)
    hB hw (le_refl 0) (by simp [Splits]) (by simp [LocalCost]) hG
  exact ⟨C,hc,hk⟩


theorem absolute (hs : Safe n k f α 0 w h L)
    (hp : p ∈ Icc (L/2) (2*L)) (hH : ∀ e, |H e| ≤ L) (hb : Valid w B) (Y : Fin n → ℝ) :
    |h*(∑ e ∈ B, marked α p Y H e)| ≤ 2*SlopeSumEnvelope.ceiling n k := by
  have hd : Piece 0 1 B := ⟨hb.1.proper,hb.1.knots,hb.1.sep,hb.1.covers⟩
  have hv := SlopeSumEnvelope.patch hs hp (v := 0) (by norm_num)
    le_rfl le_rfl zero_lt_one ⟨hd,hb.2⟩ Y
  simp only [PressureValue.scoreAt,zero_mul,sub_zero,one_mul] at hv
  have hc : (B.card:ℝ) ≤ n := by
    have h₁ := Finset.sum_le_sum hb.2
    rw [Finset.sum_const,nsmul_eq_mul,ShapePatch.sum_length hd zero_lt_one,sub_zero] at h₁
    exact le_of_mul_le_mul_right (h₁.trans hs.dense) hs.width
  have hm := (Finset.abs_sum_le_sum_abs H B).trans (Finset.sum_le_sum
    (fun e (_ : e ∈ B) => hH e))
  rw [Finset.sum_const,nsmul_eq_mul] at hm
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hs.sample
  have hh : |h*(∑ e ∈ B, H e)| ≤ SlopeSumEnvelope.ceiling n k := by
    rw [abs_mul,abs_of_pos hs.small.1]
    refine ((mul_le_of_le_one_left (abs_nonneg _) hs.small.2).trans hm).trans ?_
    refine (mul_le_mul hc hs.cap (by linarith [hs.level]) (Nat.cast_nonneg _)).trans ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hn (by omega : 2+1 ≤ k+4)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  rw [show (∑ e ∈ B, marked α p Y H e) =
      criterion α p Y B + ∑ e ∈ B, H e by simp only [marked,Finset.sum_add_distrib,← criterion_sum],
    mul_add,two_mul]
  exact (abs_add_le ..).trans (add_le_add hv hh)

theorem crude (hs : Safe n k f α 0 w h L) (Y : Fin n → ℝ) :
    Allows n Y α w h L (4*SlopeSumEnvelope.ceiling n k) := by
  intro p hp G hG _ H hH B hb
  obtain ⟨C,hC,hk⟩ := arbitrary hb hs.width hG
  exact ⟨C,hC,hk,by linarith only [(abs_le.mp (absolute hs hp hH hb Y)).2,
    (abs_le.mp (absolute hs hp hH hC Y)).1]⟩

theorem Allows.mono (h₁ : Allows n Y α w h L x) (hle : x ≤ y) :
    Allows n Y α w h L y := by
  intro p hp G hG hg H hH B hb
  obtain ⟨C,hC,hk,hc⟩ := h₁ _ hp _ hG hg _ hH _ hb
  exact ⟨C,hC,hk,hc.trans (add_le_add le_rfl hle)⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumInsert
