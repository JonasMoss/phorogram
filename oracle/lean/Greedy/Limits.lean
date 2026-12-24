import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A diagonal comparison with fine grids

All risks here are already multiplied by n^(2/3). Only the fine grid
limit is needed. The estimates comparing knots to grid sites can have
unknown rates and apply only for each fixed grid density separately.
-/

open Filter
open scoped Topology
noncomputable section
namespace GreedyLimits

def scale (n : ℕ) : ℝ := (n:ℝ) ^ (1/3:ℝ)
def cells (n k : ℕ) := ⌈((k:ℝ)+1) * scale n⌉₊

theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem cells_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < cells n k := by
  have := scale_pos hn
  exact Nat.ceil_pos.mpr (by positivity)

/-- Pick a sufficiently slowly growing density. -/
theorem diagonal {P : ℕ → ℕ → Prop} (hP : ∀ k, ∀ᶠ n in atTop, P n k) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, P n (k n) := by
  classical
  refine ⟨fun n => Nat.findGreatest (P n) n, tendsto_atTop.mpr ?_, ?_⟩
  · intro k
    filter_upwards [eventually_ge_atTop k, hP k] with n hn hp
    exact Nat.le_findGreatest hn hp
  · filter_upwards [hP 0] with n hp
    exact Nat.findGreatest_spec n.zero_le hp

theorem diagonal_fine {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => (cells n (k n) : ℝ) / scale n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.comp hk)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := scale_pos hn
  apply (le_div_iff₀ h).mpr
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h.le).trans
    (Nat.le_ceil _)

/-- Compare to a fixed-density grid with arbitrarily small relative and
additive errors. The quantifiers are in the order used in the proof. -/
def Compares (risk : ℕ → ℝ) (grid : ℕ → ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
    risk n ≤ (1 + ε) * grid n (cells n k) + ε

theorem sharp {risk oracle : ℕ → ℝ} {grid : ℕ → ℕ → ℝ} {C : ℝ}
    (hfree : Tendsto oracle atTop (𝓝 C))
    (hfine : ∀ G : ℕ → ℕ, Tendsto (fun n => (G n : ℝ) / scale n) atTop atTop →
      Tendsto (fun n => grid n (G n)) atTop (𝓝 C))
    (hlower : ∀ᶠ n in atTop, oracle n ≤ risk n) (hcmp : Compares risk grid) :
    Tendsto risk atTop (𝓝 C) ∧
    Tendsto (fun n => risk n - oracle n) atTop (𝓝 0) := by
  have h : Tendsto risk atTop (𝓝 C) := by
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [hfree.eventually_const_lt ha, hlower] with n hn hl
      exact hn.trans_le hl
    · obtain ⟨ε,hε,he⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε)*C + ε < a := by
        have hv : Tendsto (fun t : ℝ => (1+t)*C + t) (𝓝[>] 0) (𝓝 C) := by
          have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
          simpa using (((hi.const_add 1).mul_const C).add hi)
        obtain ⟨t, ht, hpos⟩ := ((hv.eventually_lt_const ha).and self_mem_nhdsWithin).exists
        exact ⟨t,hpos,ht⟩
      obtain ⟨k,hk,hk'⟩ := diagonal
        (P := fun n k => risk n ≤ (1+ε) * grid n (cells n k) + ε)
        (fun k => hcmp k ε hε)
      have lim := ((hfine _ (diagonal_fine hk)).const_mul (1+ε)).add_const ε
      filter_upwards [hk', lim.eventually_lt_const he] with n hn ht
      exact hn.trans_lt ht
  exact ⟨h, by simpa using h.sub hfree⟩

end GreedyLimits
