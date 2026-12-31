import DeepCut.Local
import Mathlib.Tactic

/-! # CART cuts exist, and an example

Every path has the cuts that `any_depth` asks for. So with L the cube root of 48 the theorem holds with no
hypothesis but `Charges`. -/
open MeasureTheory Set
noncomputable section
namespace DeepCut
open OracleCount
open OracleCount.Penalised.Local (Path wiener)
open OracleCount.RandomCuts (bump seen cost)

/-- Every bin has a CART cut in its middle half. -/
theorem cart_exists (W : Path) {l r : ℝ} (h : l < r) : ∃ x, Cart W l r x := by
  have w := sub_pos.2 h
  have key : ∀ g : ℝ → ℝ, Continuous g → ContinuousOn (bump g l r) (mid l r) := by
    intro g hg x hx
    obtain ⟨h1, h2⟩ := mid_in h hx
    have a1 := (sub_pos.2 h1).ne'
    have a2 := (sub_pos.2 h2).ne'
    have t1 : ContinuousAt (fun u => (g u - g l)^2/(u-l)) x :=
      ((hg.sub continuous_const).pow 2).continuousAt.div (continuous_id.sub continuous_const).continuousAt a1
    have t2 : ContinuousAt (fun u => (g r - g u)^2/(r-u)) x :=
      ((continuous_const.sub hg).pow 2).continuousAt.div (continuous_const.sub continuous_id).continuousAt a2
    exact ((t1.add t2).sub continuousAt_const).continuousWithinAt
  have c : ContinuousOn (seen W l r) (mid l r) :=
    key _ (((continuous_id.pow 2).div_const 2).add W.continuous)
  obtain ⟨x, hx, m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith)) c
  exact ⟨x, hx, fun y hy => m hy⟩

/-- The side of two best equal bins. -/
def side : ℝ := (48:ℝ)^((1:ℝ)/3)

theorem side_pos : 0 < side := Real.rpow_pos_of_pos (by norm_num) _

theorem side_cube : side^3 = 48 := by
  rw [side, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- **Example.** Blocks of this side, every path with CART cuts: they exist, and all prunings of all deeper trees
pay at least B, whose mean is at least 3.020 k. -/
theorem side_example (h : Charges) (k : ℕ) : ∃ B : Path → ℝ, Integrable B wiener ∧ 3.020*k ≤ ∫ W, B W ∂wiener ∧
    ∀ W : Path, ∃ c u v : ℕ → ℝ,
      (∀ i < k, Cart W (i*side) (i*side+side) (c i) ∧ Cart W (i*side) (c i) (u i) ∧ Cart W (c i) (i*side+side) (v i)) ∧
      ∀ P, Deep False (fun i => i*side) c u v 0 k P → B W ≤ ∑ e ∈ P, cost W e.1 e.2 := by
  obtain ⟨B, i, m, hB⟩ := any_depth h side_pos side_cube k
  refine ⟨B, i, m, fun W => ?_⟩
  have s := side_pos
  choose c hc using fun i : ℕ => cart_exists W (show (i:ℝ)*side < i*side+side by linarith)
  have hm (i : ℕ) := mid_in (show (i:ℝ)*side < i*side+side by linarith) (hc i).1
  choose u hu using fun i => cart_exists W (hm i).1
  choose v hv using fun i => cart_exists W (hm i).2
  have H : ∀ i < k, Cart W (i*side) (i*side+side) (c i) ∧ Cart W (i*side) (c i) (u i) ∧ Cart W (c i) (i*side+side) (v i) :=
    fun i _ => ⟨hc i, hu i, hv i⟩
  exact ⟨c, u, v, H, hB W c u v H⟩
end DeepCut
