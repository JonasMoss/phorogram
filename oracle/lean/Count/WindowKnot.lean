module

public import Count.Starts

/-! Transfer a knot equality to window coordinates. Observations at the
left endpoint of the window belong to the subtracted count. -/

open Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

theorem window_preState {w : Batch} {a b x : ℝ} (hw : Function.Injective w.2)
    (hb : 0 < b) (hn : 1 ≤ (w.1:ℝ)*b) (hx : x ∈ Ioc a (a+b)) :
    preState (1/√((w.1:ℝ)*b)) (windowJumps a b w) ((x-a)/b) =
      (before w x - (w.1:ℝ)*x - ((∑ i, if w.2 i ≤ a then (1:ℝ) else 0) - (w.1:ℝ)*a)) /
        √((w.1:ℝ)*b) := by
  let C := ∑ i, if w.2 i ≤ a then (1:ℝ) else 0
  have hinj : Function.Injective (fun i => (w.2 i - a) / b) := by
    intro i j hij
    exact hw (sub_left_injective ((div_left_inj₀ hb.ne').mp hij))
  have hcount : (∑ t ∈ windowJumps a b w, if t < (x-a)/b then (1:ℝ) else 0) =
      before w x - C := by
    rw [windowJumps, ite_eq_left hw, Finset.sum_image hinj.injOn, Finset.sum_filter,
      before, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [div_lt_div_iff_of_pos_right hb, sub_lt_sub_iff_right, mem_Ioc]
    obtain ⟨hl,hr⟩ := hx
    split_ifs <;> grind
  have hn' : 0 < (w.1:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hn) hb.le
  rw [preState, hcount]
  apply mul_left_cancel₀ (ne_of_gt (show 0 < √((w.1:ℝ)*b) by positivity))
  rw [mul_div_cancel₀ _ (by positivity), mul_sub, ← mul_assoc,
    mul_one_div_cancel (by positivity), one_mul, div_div_eq_mul_div, div_one, ← mul_assoc,
    mul_comm (√((w.1:ℝ)*b)), mul_assoc, mul_self_sqrt (by positivity)]
  unfold C
  field_simp
  ring

theorem window_knot {w : Batch} {a b : ℝ} {v : ℝ → ℝ} (hw : Function.Injective w.2)
    (hb : 0 < b) (hn : 1 ≤ (w.1:ℝ)*b) (hu : HasEnergyOn v a (a+b) 1) :
    ∃ u, HasEnergyOn u 0 1 1 ∧ ∀ x ∈ Ioc a (a+b),
      √(w.1:ℝ) * v x = before w x - (w.1:ℝ)*x →
      preState (1/√((w.1:ℝ)*b)) (windowJumps a b w) ((x-a)/b) = u ((x-a)/b) := by
  let C := ∑ i, if w.2 i ≤ a then (1:ℝ) else 0
  refine ⟨_, hu.rescale hb ((C - (w.1:ℝ)*a) / √(w.1:ℝ)), ?_⟩
  intro x hx hk
  have hn' : 0 < (w.1:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hn) hb.le
  rw [window_preState hw hb hn hx, show a + b * ((x-a)/b) = x by field_simp; ring,
    sqrt_mul hn'.le, ← hk]
  unfold C
  field_simp

end OracleCount
