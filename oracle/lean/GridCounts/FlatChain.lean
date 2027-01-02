module
public import GridCounts.WindowRun
import Mathlib.Tactic

/-! # Chains in the units of a flat interval

For oracle/notes/ratio-one-general.md, §3, Lemma 2(ii). Divide lengths
by R, and divide centred counts by an extra factor √R. The expected
counts are unchanged. At price zero this turns the slope constant
9δ into 9 when δ R √R = 1.
-/

open MeasureTheory Real Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
namespace ChainBins

variable {α : Type} {μ : Measure ℝ} {n : ℕ} {L T m S R δ c : ℝ}
  (g : ChainBins α μ n L T m S)

/-- Keep the original intervals and counts, changing only their units. -/
def flatScale (hR : 0 < R) : ChainBins α μ n (L*R) (T*√R) m (S/R) where
  left := g.left
  right := g.right
  cells := g.cells
  hits := g.hits
  ordered := g.ordered
  pos := g.pos
  bounded a := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (g.bounded a) hR.le
  mass a := by
    rw [mul_pow,sq_sqrt hR.le,← div_div,← mul_assoc,mul_assoc (m*T^2),mul_div_cancel₀ _ hR.ne']
    exact g.mass a
  same := g.same

private theorem flat_length (hL : 0 < L) (hR : 0 < R) {x : ℝ} {k : ℕ}
    (hx : x/L ≤ c*R^((3:ℝ)/5)*(2:ℝ)^k*L^(-(2:ℝ)/5)) :
    x/(L*R) ≤ c*(2:ℝ)^k*(L*R)^(-(2:ℝ)/5) := by
  rw [← div_div]
  refine (div_le_div_of_nonneg_right hx hR.le).trans_eq ?_
  rw [mul_rpow hL.le hR.le,show -(2:ℝ)/5 = 3/5-1 by norm_num,rpow_sub_one hR.ne']
  ring

private theorem flat_slope (hR : 0 < R) (a : α) :
    (g.flatScale hR).slope a = g.slope a * √R := by
  change (((g.hits a:ℝ)-g.rate a)/(T*√R))/((g.cells a:ℝ)/(L*R)) = _
  unfold slope
  rw [← div_div,← div_div (g.cells a:ℝ),div_div_div_comm,div_div_eq_mul_div,
    mul_div_assoc,div_sqrt]

private theorem flat_allowed (hL : 0 < L) (hR : 0 < R) (hδ : δ*R*√R = 1)
    {k : ℕ} {a b : α}
    (h : g.allowed (c*R^((3:ℝ)/5)) (9*δ) 0 k a b) :
    (g.flatScale hR).allowed c 9 0 k a b := by
  obtain ⟨he,ha,hb,hs⟩ := h
  refine ⟨he,flat_length hL hR ha,flat_length hL hR hb,?_⟩
  simp only [slopePass,neg_zero,max_self,zero_mul,zero_div,sqrt_zero,add_zero] at hs ⊢
  change |g.slope a - g.slope b| ≤ _ at hs
  change |(g.flatScale hR).slope a - (g.flatScale hR).slope b| ≤
    9*((g.cells a:ℝ)/(L*R)+(g.cells b:ℝ)/(L*R))
  rw [flat_slope,flat_slope,← sub_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_right hs (sqrt_nonneg _)).trans_eq ?_
  rw [← div_div,← div_div (g.cells b:ℝ),← add_div _ _ R,← mul_div_assoc 9]
  apply (eq_div_iff hR.ne').mpr
  linear_combination 9*((g.cells a:ℝ)/L+(g.cells b:ℝ)/L)*hδ

theorem runEvent_flat [Fintype α] {s d : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hδ : δ*R*√R = 1) :
    g.runEvent (c*R^((3:ℝ)/5)) (9*δ) 0 s d ⊆ (g.flatScale hR).runEvent c 9 0 s d := by
  intro w hw
  obtain ⟨a,ha⟩ := mem_iUnion.mp hw
  obtain ⟨v,hv,hstart,hchain⟩ := mem_iUnion₂.mp ha
  refine mem_iUnion.mpr ⟨a,mem_iUnion₂.mpr ⟨v,hv,hstart,?_⟩⟩
  intro i
  exact ⟨g.flat_allowed hL hR hδ (hchain i).1,(hchain i).2⟩

end ChainBins
end OracleCount.GridCone
