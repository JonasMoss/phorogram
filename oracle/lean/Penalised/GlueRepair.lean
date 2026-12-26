module
public import Penalised.Glue
public import Penalised.GlueGrid
public import Penalised.GlueDistance
import Mathlib.Tactic

/-! A repaired fit inherits a joint block deficit and a global distance bound. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {n J : ℕ} {Z : Finset ℝ} {a b c w p δ d τ : ℝ} {X : Fin n → ℝ}

theorem grid_family (hab : a ≤ b) (hw : 0<w) (ha : w ≤ a) (hb : w ≤ 1-b)
    (hj : 0<J) : ∃ Z, BlockCuts w J Z ∧ CutFamily w J (patchGrid a b w J) Z := by
  obtain ⟨Z,hz,he⟩ := patchGrid_cuts hab hw ha hb hj
  refine ⟨Z,hz,fun i => hw.le.trans (hz.1 _ (he i).1).1,
    fun i => (hz.1 _ (he i).2).2.trans (by linarith),he,patchGrid_disjoint hw,?_⟩
  intro i z hz'
  rcases le_or_gt z (patchGrid a b w J i) with h|h
  · exact Or.inl h
  have H := hz.2 z hz' _ (he i).1 h.ne'
  rw [abs_of_pos (sub_pos.mpr h)] at H
  right
  linarith

theorem repair_restrict {k : ℕ} {x : Fin k → ℝ} {B : Bins} {ρ : ℝ}
    (h : CutFamily w J x Z) (hw : 0<w) (hc : 0<c)
    (hn : 1 ≤ n*w) (hr : (n:ℝ)^(2/3:ℝ)/(n*w) ≤ 2/c)
    (hd : ρ ≤ d) (ht : ρ ≤ τ*c/2)
    (hrep : RepairOK X w p δ Z ρ) (hB : NearMax w δ (lsScore X p) B) :
    ∃ D l, Valid w D ∧ HasCuts Z D ∧ Restricts D x w J l ∧
      BlockMax X x w p J (d/w) l ∧ (n:ℝ)^(2/3:ℝ)*fitDistSq X D B ≤ τ := by
  obtain ⟨D,hD,hz,hs⟩ := hrep B hB
  obtain ⟨l,hl⟩ := h.restrict hw hD hz
  have h0 : 0 ≤ fitDistSq X D B :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have hn' : 0 < (n:ℝ)*w := by linarith
  refine ⟨D,l,hD,hz,hl,restrict_nearMax h hw ⟨hD,?_⟩ hz hl,?_⟩
  · intro A hA
    rw [← sub_le_iff_le_add',le_div_iff₀ hw,mul_comm]
    linarith [hs A hA,mul_nonneg hn'.le h0]
  · have H := hs D hD
    rw [sub_self,mul_zero,zero_add] at H
    calc
      _ ≤ (2/c*(n*w))*fitDistSq X D B :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hn').mp hr) h0
      _ ≤ (2/c)*(τ*c/2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (H.trans ht) (by positivity)
      _ = τ := by field_simp

end OracleCount.Penalised.Local
