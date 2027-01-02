module
public import GridCounts.StableReturnSplice
public import GridCounts.StableWideOutside
import Mathlib.Tactic

/-! # Shared turns between two returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Apply compulsory selection to the optimum and the spliced route.
The only excess charged to the rival is between the returns.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def wideAt (W : ℝ → ℝ) (T b : ℝ) (x : ℕ → ℝ) (i : ℕ) : Prop :=
  b ≤ x (i+1)-x i ∧ b ≤ x (i+2)-x (i+1) ∧ T ≤ |edgeTurn W (x i) (x (i+1)) (x (i+2))|

def returnControl (S : Set ℝ) (l r T b H s γ : ℝ) (W : ℝ → ℝ) (U : Finset ℝ) : Prop :=
  ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m a f c d : ℕ⦄, Route S l r x j →
    BestPath S (fee W id 0) x j → Route S l r y m → a ≤ f → f < j → c ≤ d → d ≤ m →
    closeReturn W H s (x a) (y c) (x (a+1)) → closeReturn W H s (x f) (y d) (x (f+1)) →
    (∑ i ∈ Finset.Ico c d, edgeExcess S l (fee W id 0) (y i) (y (i+1))) ≤ γ →
      (∀ i, a ≤ i → i < f → wideAt W T b x i → x (i+1) ∉ U → UsesSite y m (x (i+1))) ∧
      (∀ i, c ≤ i → i+2 ≤ d → wideAt W T b y i → y (i+1) ∉ U → UsesSite x j (y (i+1)))

theorem wideOutside.returns {S : Set ℝ} {l r T b H s γ η : ℝ}
    {W : ℝ → ℝ} {U : Finset ℝ} (h : wideOutside S l r T b η W U)
    (hf : (S ∩ Icc l r).Finite) (hs : 0 < s) (hη : 0 ≤ η)
    (he : γ+4*H^2/s ≤ η) : returnControl S l r T b H s γ W U := by
  intro x y j m a f c d hx ho hy ha hj hc hm hl hr hg
  obtain ⟨z,hz,hzy,hzl,hzr⟩ := splice_returns hf hx ho hy ha hj hc hm hs hl hr hg
  have hx' := hx.turnNear_of_best hf ho hη
  have hz' := hz.mono he
  constructor
  · intro i h₁ h₂ hw hu
    obtain ⟨v,hv,hve⟩ := h hx' hz' i (by omega) hw.1 hw.2.1 hw.2.2 hu
    have hleft : a < v := by
      by_contra! hle
      rw [hzl v hle] at hve
      exact (hx.mono (by omega : v ≤ j) (by omega : i+1 ≤ j) (by omega)).ne hve
    have hright : v < a+(d-c+2) := by
      by_contra! hge
      let w := v-(a+(d-c+2))
      have hw : w ≤ j-(f+1) := by unfold w; omega
      have hzv := hzr w hw
      rw [Nat.add_sub_of_le hge,hve] at hzv
      exact (hx.mono (by omega : i+1 ≤ j) (by omega : f+1+w ≤ j) (by omega)).ne hzv
    refine ⟨c+(v-(a+1)),by omega,?_⟩
    rw [← hzy _ (by omega),Nat.add_sub_of_le hleft,hve]
  intro i h₁ h₂ hw hu
  have h₀ := hzy (i-c) (by omega)
  have h₃ := hzy (i-c+1) (by omega)
  have h₄ := hzy (i-c+2) (by omega)
  rw [Nat.add_sub_of_le h₁] at h₀
  rw [← Nat.add_assoc,← Nat.add_assoc,Nat.add_sub_of_le h₁] at h₃ h₄
  rw [← h₃]
  exact h hz' hx' (a+1+(i-c)) (by omega) (by rw [h₀,h₃]; exact hw.1)
    (by rw [h₃,h₄]; exact hw.2.1) (by rw [h₀,h₃,h₄]; exact hw.2.2) (by rwa [h₃])

end OracleCount.GridCone
