module
public import Penalised.Raise
import Mathlib.Tactic

/-! A strict comparison away from the grid hole becomes a cone after
adding a tent. No maximiser of the original path has to be selected. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def wins (δ t : ℝ) : Set Path :=
  {W | ∀ x : ℝ, δ ≤ |t-x| → |t-x| ≤ 1 → W x < W t}

theorem wins_disjoint {δ t s : ℝ} (h : δ ≤ |t-s|) (hu : |t-s| ≤ 1) :
    Disjoint (wins δ t) (wins δ s) := by
  apply disjoint_left.mpr
  intro W ht hs
  have he := ht s h hu
  rw [abs_sub_comm] at h hu
  exact he.not_ge (hs t h hu).le

theorem tent_move (a b x : ℝ) : |tent a x - tent b x| ≤ |a-b| := by
  unfold tent
  grind

theorem raised_peak {M ε r A δ : ℝ} {t : Clock} (ht : |(t:ℝ)-6| ≤ r)
    (ht' : |(t:ℝ)-6| ≤ ε/2) (hr : r ≤ 1/4) (hm : 0 < M)
    (ha : 2*A ≤ M*(ε/2)) :
    raiseTent t M '' (wins δ t ∩ band A) ⊆
      {W | Punctured M ε r δ (block 0 W) t} := by
  rintro _ ⟨W,⟨hw,hb⟩,rfl⟩
  have h₀ : tent t 0 = 0 := by
    unfold tent
    exact max_eq_right (by linarith [(abs_le.mp ht).1,neg_le_abs (0-(t:ℝ))])
  have he (x : Clock) : block 0 (raiseTent t M W) x / M =
      (W x-W 0)/M + tent t x := by
    simp only [block,shift,ContinuousMap.coe_mk,Nat.mul_zero,Nat.cast_zero,
      max_eq_left x.2.1,add_zero,raise_eq W t M x x.2.1,raise_eq W t M 0 le_rfl,h₀]
    field_simp
    ring
  refine ⟨ht,?_,?_⟩
  · intro x
    rw [he,add_sub_assoc]
    apply (abs_add_le _ _).trans
    have h₁ : |(W x-W 0)/M| ≤ ε/2 := by
      rw [abs_div,abs_of_pos hm,div_le_iff₀ hm]
      exact (abs_sub _ _).trans ((add_le_add (hb x x.2)
        (hb 0 ⟨le_rfl,by norm_num⟩)).trans (by linarith))
    linarith [(tent_move t 6 x).trans ht']
  · intro x hx
    by_cases h : |(t:ℝ)-x| ≤ δ
    · exact Or.inl h
    right
    have hd : |(t:ℝ)-x| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,
        (abs_le.mp hx).1,(abs_le.mp hx).2]
    have h₁ := div_lt_div_of_pos_right (sub_lt_sub_right (hw x (le_of_not_ge h) hd) (W 0)) hm
    have h₂ : tent t x = 3/2-|(t:ℝ)-x| := by
      unfold tent
      rw [abs_sub_comm,max_eq_left (by linarith)]
    have h₃ : tent t t = 3/2 := by norm_num [tent]
    rw [he,he,h₂,h₃]
    linarith [abs_nonneg ((t:ℝ)-x)]

end OracleCount.Penalised.Local
