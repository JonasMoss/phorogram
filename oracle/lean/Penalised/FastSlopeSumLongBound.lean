module
public import Penalised.FastSlopeSumAffine
public import Penalised.FastSlopeSumLongGap
import Mathlib.Tactic

/-! Upper bounds for the change in the clean versus regular gap, first
on all samples and then on the compact height event. See
oracle/notes/response-profile.md, From regular tiles to the proposed price. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumLongBound
open Set MarkedPieces PressureValue SlopeSumBounds SlopeSumFit SlopeSumPatch
  SlopeSumTerminalValue SlopeSumValue

variable {n k : ℕ} {f : ℝ → ℝ} {Y : Fin n → ℝ} {D S : Bins}
  {α γ w h L p v x K l U : ℝ}

/-- On arbitrary samples we pay for at most n capped perturbations.
The zero-tilt gap is nonnegative even on exceptional samples. -/
theorem crude (J : Site n k f α γ w h L p v x) (J₀ : Site n k f α γ w h L p 0 x)
    (hk : K ∈ Icc (0:ℝ) L) (Y : Fin n → ℝ) :
    clean f α γ w h L K p v x Y - optimum f α γ h L p v x Y -
      (clean f α γ w h L K p 0 x Y - optimum f α γ h L p 0 x Y) ≤
      tileWidth h L * 20 * (n:ℝ)^(k+4) := by
  have hh := J.safe.small.1
  have hL : 1 ≤ L := by linarith only [J.safe.level]
  have hl := zero_lt_one.trans_le hL
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by linarith [J.safe.sample])
  have hw : 0 < tileWidth h L := by unfold tileWidth; positivity
  have ht : clean f α γ w h L K p v x Y ≤
      tileWidth h L * SlopeSumEnvelope.ceiling n k + h*(n*K) := by
    refine SlopeSumTerminalValue.below J Y fun B hB => ?_
    simpa only [abs_zero,add_zero] using
      (le_abs_self _).trans (SlopeSumOffer.crude J hk.1 Y 0 hB.1)
  have hc : h*(n*K) ≤ tileWidth h L*(n:ℝ)^(k+4) := by
    rw [mul_comm (n:ℝ),← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (hk.2.trans (le_self_pow₀ hL (by decide : 4 ≠ 0))) hh.le)
      (le_self_pow₀ hn (by omega : k+4 ≠ 0)) (Nat.cast_nonneg _) hw.le
  have hu := (abs_le.mp (SlopeSumValue.bound J Y)).1
  unfold SlopeSumEnvelope.ceiling at ht hu
  linarith only [ht,hu,hc,SlopeSumLongGap.zero J₀ hk.1 Y,
    show 0 ≤ tileWidth h L*(n:ℝ)^(k+4) by positivity]

/-- Both regular optima are compared with the same empirical tangent,
so its potentially large contribution cancels. -/
theorem uniform (hf : H1Density f) (P : Conditions f D S l U) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (j : ℕ) :
    ∃ C > (0:ℝ), ∀ {n k : ℕ} {Y : Fin n → ℝ} {w h L K p v x M : ℝ},
      Site n k f α γ w h L p v x → Site n k f α γ w h L p 0 x → K ∈ Icc (0:ℝ) L →
      (n:ℝ)*h^3 = L → ShapeHeight.Heights (ext f) Y w l U (ShapeHeight.coeff l U j) →
      (∀ e : ℝ × ℝ, x ≤ e.1 → e.2 ≤ x+tileWidth h L → h/L^6 ≤ e.2-e.1 →
        ShapePacking.square (densLaw (ext f)) Y e ≤ M) → 0 ≤ M →
      clean f α γ w h L K p v x Y - optimum f α γ h L p v x Y -
        (clean f α γ w h L K p 0 x Y - optimum f α γ h L p 0 x Y) ≤
        tileWidth h L * C * L^20 * (1+M) := by
  obtain ⟨A,hA,hu⟩ := SlopeSumAffine.uniform hf P ha hg
  refine ⟨1+2*A,by positivity,?_⟩
  intro n k Y w h L K p v x M J J₀ hk hc hY hs hM
  let t := h*ShapeSplit.tangent α (ext f x) Y x (x+tileWidth h L)
  let r := tileWidth h L*A*L^20*(1+M)
  have hb (z : ℝ) (H : Site n k f α γ w h L p z x) (B) (hB : Regular f α γ h L p z x B) :
      |scoreAt α γ f h L p z Y B - t| ≤ r := by
    have hl := legal H hB
    refine hu H.safe hY hc hM H.price H.tilt H.left H.right hl.1
      (fun e he => (hl.2 e he).le) ?_
    intro e he
    obtain ⟨hx,_,hy⟩ := hl.1.1.proper _ he
    exact hs e hx hy (hl.2 e he).le
  have h₀ : optimum f α γ h L p 0 x Y ≤ t+r := by
    refine SlopeSumValue.below J₀ Y fun B hB => ?_
    linarith only [(abs_le.mp (hb 0 J₀ B hB)).2]
  obtain ⟨B,hB⟩ := J.exists_patch
  have h₁ : t-r ≤ optimum f α γ h L p v x Y := by
    linarith only [(abs_le.mp (hb v J B hB)).1,SlopeSumValue.above J Y hB]
  have hL : 1 ≤ L := by linarith only [J.safe.level]
  have ht : 0 ≤ tileWidth h L := mul_nonneg J.safe.small.1.le (pow_nonneg (zero_le_one.trans hL) _)
  have h₂ : tileWidth h L * L^7 ≤ tileWidth h L * L^20 * (1+M) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 7 ≤ 20)) ht).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hM))
  unfold r at h₀ h₁
  linarith only [h₀,h₁,h₂,(abs_le.mp (SlopeSumSelectorTilt.clean_gap J J₀ hk Y)).2]

end OracleCount.Penalised.Extreme.Fast.SlopeSumLongBound
