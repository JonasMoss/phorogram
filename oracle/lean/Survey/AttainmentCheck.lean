import Survey.OneRule
import Survey.Edges

/-! The hypotheses of `Survey.Attainment` and `Survey.OneRule` hold for f = ½ + x, and the axioms. Run
with `lake env lean oracle/lean/Survey/AttainmentCheck.lean`. -/

open MeasureTheory Set Filter Survey
open scoped Topology

/-- With `every_class` for all partitions and `oracle_loss`: the risk of the free oracle. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∀ f, Density f →
    HasRisk f (fun n X => loss f (hist X (B n X))) (C * J f) ∧
    HasLoss f (fun n X => loss f (hist X (B n X))) (C * J f) := by
  obtain ⟨B, h1, -, h2⟩ := every_class fun _ => searchable_all
  exact ⟨B, h1, fun f hf => ⟨((h2 f hf).2 _).1 (oracle_loss hf).1, ((h2 f hf).2 _).2 (oracle_loss hf).2⟩⟩

/-- With `bins_rule` and `bins_limit`: at most n^(1/3) bins, from the sample alone. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧
    HasRisk line (fun n X => loss line (hist X (B n X))) (least line binCurve 1).toReal := by
  obtain ⟨B, h1, -, h2⟩ := bins_rule 1
  refine ⟨B, h1, (h2 line line_density).2 _ ?_⟩
  have h := (bins_limit line_density line_notUniform one_pos).1
  have he : ∀ n : ℕ, 0 < n → max 1 ⌊1 * (n:ℝ)^(1/3:ℝ)⌋₊ = ⌊1 * (n:ℝ)^(1/3:ℝ)⌋₊ := fun n hn => by
    refine max_eq_right (Nat.le_floor ?_)
    rw [one_mul, Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  refine ⟨?_, h.2.congr' ?_⟩
  · filter_upwards [h.1, eventually_gt_atTop 0] with n h1 hn
    rwa [he n hn]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [he n hn]

/-- `shares` of `Survey.Oracle` holds for the rule of `one_rule`: one third of its risk is bias. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∀ f, Density f →
    HasRisk f (fun n X => loss f (flat f (B n X))) (C * J f / 3) := by
  obtain ⟨B, h1, h2, -⟩ := one_rule
  exact ⟨B, h1, fun f hf => (shares hf h1 (h2 f hf).1).1⟩

/-- The one density ½ + x is a compact set. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N,
    ∫ X, loss line (hist X (B n X)) ∂samples line n ≤ (1 + ε) * ∫ X, oracle line X ∂samples line n := by
  obtain ⟨B, h1, -, h2⟩ := one_rule
  refine ⟨B, h1, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h2 {line} (by rintro f rfl; exact ⟨line_density, line_notUniform⟩)
    (fun u hu => ⟨line, rfl, id, strictMono_id, by
      obtain rfl : u = fun _ => line := funext hu
      simp [loss]⟩) ε hε
  exact ⟨N, fun n hn => (hN n hn line rfl).2.2⟩

#print axioms use_twice
#print axioms attain
#print axioms attain_ae
#print axioms spline_pilot
#print axioms searchable_all
#print axioms every_class
#print axioms linear_time
#print axioms one_rule
#print axioms no_uniform
#print axioms bins_rule
