module

public import SharpCount.LowerReplace
public import SharpCount.Completion
import Mathlib.Tactic

/-! # Splits at the levels b and -b

A bin on which f' is close to a slope a, and in which the gap takes the value -sign(a) b T away from
the ends of the bin, has a profitable split. The gain is proportional to the length of the bin. So
the bins with this property have a small total length if the excess is small. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T b c ρ : ℝ} {e : ℝ × ℝ}

/-- The gap at x is just below the level -b T for a positive slope and b T for a negative slope. -/
def AtLevel (X : Fin n → ℝ) (B : Bins) (b T a x : ℝ) : Prop :=
  (0 < a ∧ gap X B x ∈ Ioc (-b*T-1) (-b*T)) ∨ (a < 0 ∧ gap X B x ∈ Ioc (b*T-1) (b*T))

/-- The bin e has a point as in Lemma 5 of the note, at distance ρ from both ends. -/
def Gains (g : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (T b c ρ : ℝ) (e : ℝ × ℝ) : Prop :=
  ∃ a x : ℝ, c ≤ |a| ∧ NearSlope g a e.1 e.2 ∧ ρ ≤ x - e.1 ∧ ρ ≤ e.2 - x ∧ AtLevel X B b T a x

/-- Lemma 5 of the note. -/
theorem gain_level (hD : Dens f g) (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) (he : e ∈ B)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (hc : 0 < c) (hρ : 0 < ρ) (hbT : 2 ≤ b*T)
    (hb : b + 1/T ≤ c*(T*ρ)^2/4) (hG : Gains g X B T b c ρ e) :
    ∃ x, e.1 < x ∧ x < e.2 ∧ (e.2-e.1)*(b*c/(8*T^2)) ≤
      binLossOf f X e.1 e.2 - binLossOf f X e.1 x - binLossOf f X x e.2 := by
  obtain ⟨a, x, ha, hs, h1, h2, hl⟩ := hG
  have hlx : e.1 < x := by linarith
  have hxr : x < e.2 := by linarith
  have hw : 0 < e.2 - e.1 := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hb0 : 0 < b := pos_of_mul_pos_left (by linarith) hT.le
  have hgap : gap X B x = -(n*(fittedCDF X e.1 e.2 x - leftCDF X x)) := by
    rw [gap, hB.integral_eq_fittedCDF hX he ⟨hlx.le, hxr.le⟩]; ring
  -- the size of the discrepancy
  have key (v : ℝ) (h3 : b*T-1 ≤ n*v) (h4 : n*v ≤ b*T+1)
      (h5 : fittedCDF X e.1 e.2 x - leftCDF X x = SignType.sign a * v) :
      (e.2-e.1)*(b*c/(8*T^2)) ≤
        binLossOf f X e.1 e.2 - binLossOf f X e.1 x - binLossOf f X x e.2 := by
    have h6 : b/(2*T^2) ≤ v := by
      rw [div_le_iff₀ (by positivity)]
      have h7 : b*T/2 ≤ T^3*v := by rw [← hn]; linarith
      refine le_of_mul_le_mul_right ?_ (half_pos hT)
      calc b*(T/2) = b*T/2 := by ring
        _ ≤ T^3*v := h7
        _ = _ := by ring
    have hv : 0 ≤ v := le_trans (by positivity) h6
    have h7 : v ≤ |a| * ((x-e.1)*(e.2-x))/4 := by
      have h8 : T^2*v ≤ b+1/T := by
        refine le_of_mul_le_mul_right ?_ hT
        have : (b+1/T)*T = b*T+1 := by field_simp
        rw [this]
        calc T^2*v*T = T^3*v := by ring
          _ ≤ _ := by rw [← hn]; exact h4
      have h9 : ρ^2 ≤ (x-e.1)*(e.2-x) := by
        rw [sq]; exact mul_le_mul h1 h2 hρ.le (by linarith)
      have h10 : v ≤ c*ρ^2/4 := by
        refine le_of_mul_le_mul_left (h8.trans (hb.trans_eq ?_)) (by positivity : 0 < T^2)
        ring
      refine h10.trans ?_
      have : c*ρ^2 ≤ |a| * ((x-e.1)*(e.2-x)) := mul_le_mul ha h9 (sq_nonneg _) (abs_nonneg a)
      linarith
    refine le_trans ?_ (hD.gain_small hs hlx hxr hv h7 h5)
    have h8 : b/(2*T^2)*c ≤ v*|a| := mul_le_mul h6 ha hc.le hv
    calc (e.2-e.1)*(b*c/(8*T^2)) = (e.2-e.1)*(b/(2*T^2)*c)/4 := by field_simp; ring
      _ ≤ (e.2-e.1)*(v*|a|)/4 := by gcongr
      _ = _ := by ring
  refine ⟨x, hlx, hxr, ?_⟩
  rcases hl with ⟨h0, h3, h4⟩ | ⟨h0, h3, h4⟩
  · refine key (fittedCDF X e.1 e.2 x - leftCDF X x) (by linarith) (by linarith) ?_
    rw [sign_pos h0]; simp
  · refine key (-(fittedCDF X e.1 e.2 x - leftCDF X x)) (by linarith) (by linarith) ?_
    rw [sign_neg h0]; simp

/-- Statement (1) of the note: the gaining bins have a small total length. -/
theorem gaining_length (hD : Dens f g) (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (hc : 0 < c) (hρ : 0 < ρ) (hbT : 2 ≤ b*T)
    (hb : b + 1/T ≤ c*(T*ρ)^2/4) {K η : ℝ} (hK : ∀ Q, FreePartition Q → K ≤ lossOf f X Q)
    (hl : n*lossOf f X B ≤ n*K + η*T) {F : Finset (ℝ × ℝ)} (hF : F ⊆ B)
    (hG : ∀ e ∈ F, Gains g X B T b c ρ e) : ∑ e ∈ F, (e.2-e.1) ≤ 8*η/(b*c) := by
  classical
  have hb0 : 0 < b := pos_of_mul_pos_left (by linarith) hT.le
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hex (e) (he : e ∈ F) := gain_level hD hB hX (hF he) hT hn hc hρ hbT hb (hG e he)
  choose! x h1 h2 h3 using hex
  have h4 := gains_le (f := f) (X := X) hK (l := Prod.fst) (r := Prod.snd)
    (C := fun e => {(e.1, x e)} ∪ {(x e, e.2)}) F hB (fun e he => by
      obtain ⟨k1, k2, -⟩ := bin_knots hB (hF he)
      obtain ⟨p1, p2, p3⟩ := hB.proper e (hF he)
      exact ⟨p1, p2, p3, k1, k2, (split_patch (f := f) (X := X) (h1 e he) (h2 e he)).1⟩)
    fun e he d hd hne => by
      rcases hB.sep e (hF he) d (hF hd) with h | h | h
      · exact (hne h).elim
      · exact .inl h
      · exact .inr h
  have h5 : (∑ e ∈ F, (e.2-e.1))*(b*c/(8*T^2)) ≤ lossOf f X B - K := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun e he => ?_).trans h4
    rw [(bin_knots hB (hF he)).2.2, (split_patch (h1 e he) (h2 e he)).2, lossOf,
      Finset.sum_singleton]
    linarith [h3 e he]
  have h6 : T^3*(lossOf f X B - K) ≤ η*T := by rw [← hn]; linarith
  have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ T^3)
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < T/8)
  calc (∑ e ∈ F, (e.2-e.1))*(b*c)*(T/8) = T^3*((∑ e ∈ F, (e.2-e.1))*(b*c/(8*T^2))) := by
        field_simp
    _ ≤ η*T := h7.trans h6
    _ = _ := by ring

end OracleCount.Threshold
