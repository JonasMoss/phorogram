module

public import PseudoRegular.TileSums
import Mathlib.Tactic

/-! Uniform lower bound for arbitrary widths and matching fixed-region recovery. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {f : ℝ → ℝ} {T b : ℝ} {B : Bins} {k : ℕ}

theorem approx_surrogate (h : H1Density f) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ B, FreePartition B → (∀ e ∈ B, T * width e ≤ b) →
    |surrogate f T B - rateCost f (fun w => 1/(T*w)) B| < ε := by
  filter_upwards [bias_expansion h hb hε,eventually_gt_atTop 0] with T he ht B hB hw
  rw [surrogate,rateCost,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_eq_of_lt ?_ (he B hB hw))
  refine Finset.sum_congr rfl fun e hem => congrArg abs ?_
  have hp := width_pos hB hem
  unfold charge
  field_simp
  ring

theorem surrogate_refine (h : H1Density f) (hB : FreePartition B) (ht : 0 < T)
    (hb : 0 < b) {M : ℝ × ℝ → ℕ} (hm : ∀ e ∈ B, 0 < M e)
    (hc : ∀ e ∈ B, (M e:ℝ) ≤ T * width e / b + 1) :
    surrogate f T (subdivide B M) ≤ surrogate f T B + 1/b := by
  have hs : (∑ e ∈ B, cellInt f e / b) = 1/b := by
    rw [← Finset.sum_div,sum_cells (int_density h) hB,h.mass]
  unfold surrogate
  rw [subdivision_sum hB hm,← hs,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,piece_width,← Finset.sum_div,
    piece_integral hB hm he (int_cell (int_density h) hB he)]
  rw [add_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (bias_refine h hB hm he) (sq_nonneg _)) ?_
  have hw := width_pos hB he
  have hn : (0:ℝ) < M e := by exact_mod_cast hm e he
  change cellInt f e / (T * (width e / M e)) ≤ _
  calc
    _ = cellInt f e * M e / (T * width e) := by field_simp
    _ ≤ cellInt f e * (T*width e/b+1) / (T*width e) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hc _ he)
        (cell_nonneg h.nonneg hB he)) (by positivity)
    _ = _ := by field_simp; ring

/-- Refinement costs at most 1/b. Its new rate depends only on the old width,
so it can still be priced against the original run budget. -/
theorem surrogate_lower (h : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ B, FreePartition B → fixedC f (runs B) ≤ surrogate f T B + ε := by
  let b := 2/ε
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [approx_surrogate h hb (half_pos hε),eventually_gt_atTop 0] with T ha ht B hB
  let M := fun e => ⌈T * width e / b⌉₊
  have hm (e) (he : e ∈ B) : 0 < M e := Nat.ceil_pos.mpr
    (div_pos (mul_pos ht (width_pos hB he)) hb)
  have hf := subdivide_free hB hm
  have hw (e) (he : e ∈ subdivide B M) : T * width e ≤ b := by
    obtain ⟨r,hr,hz⟩ := Finset.mem_biUnion.mp he
    obtain ⟨i,_,rfl⟩ := mem_tiles.mp hz
    rw [show tile r.1 (rateWidth r (M r)) i = piece r (M r) i from rfl,piece_width]
    change T * (width r / (M r:ℝ)) ≤ b
    have hn : (0:ℝ) < M r := by exact_mod_cast hm r hr
    rw [← mul_div_assoc,div_le_iff₀ hn,mul_comm b]
    exact (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have h1 := (abs_lt.mp (ha _ hf hw)).1
  let v := fun w : ℝ => 1 / (T * (w / (⌈T*w/b⌉₊:ℝ)))
  have hv (w) (hw : 0 < w) : 0 < v w := by
    have hn : 0 < ⌈T*w/b⌉₊ := Nat.ceil_pos.mpr (by positivity)
    unfold v
    positivity
  have h2 : fixedC f (runs B) ≤ rateCost f (fun w => 1/(T*w)) (subdivide B M) := by
    rw [rateCost_eq h hB hm]
    have hh := fixedC_le_rateCost h hB (k := runs B) le_rfl (v := v) hv
    unfold rateCost v width at hh
    unfold totalCharge rateWidth M width
    exact hh
  have h3 := surrogate_refine h hB ht hb hm (fun e he =>
    (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg ht.le (width_pos hB he).le) hb.le)).le)
  have he : 1/b = ε/2 := by unfold b; field_simp
  linarith only [h1,h2,h3,he]

def roundedCount (u : ℝ × ℝ → ℝ) (T : ℝ) (e : ℝ × ℝ) : ℕ :=
  ⌈T * width e * u e⌉₊

theorem rounded_pos (hB : FreePartition B) {u : ℝ × ℝ → ℝ} (hu : ∀ e ∈ B, 0 < u e)
    (ht : 0 < T) (e) (he : e ∈ B) : 0 < roundedCount u T e :=
  Nat.ceil_pos.mpr (mul_pos (mul_pos ht (width_pos hB he)) (hu e he))

theorem rounded_limit {e : ℝ × ℝ} (hw : 0 < width e) {u : ℝ × ℝ → ℝ} (hu : 0 < u e) :
    Tendsto (fun T : ℝ => 1/(T * rateWidth e (roundedCount u T e))) atTop (𝓝 (u e)) := by
  have he : Tendsto (fun T : ℝ => 1/(T*width e)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hw)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun T : ℝ => u e + 1/(T*width e)) atTop (𝓝 (u e)) by
      simpa using he.const_add (u e)) ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    have ht' : 0 < T*width e := mul_pos ht hw
    have eq : 1/(T * rateWidth e (roundedCount u T e)) =
        (roundedCount u T e:ℝ)/(T*width e) := by
      change 1/(T * (width e / (roundedCount u T e:ℝ))) = _
      rw [← mul_div_assoc,one_div,inv_div]
    rw [eq]
  · rw [le_div_iff₀ ht',mul_comm]
    exact Nat.le_ceil _
  · rw [div_le_iff₀ ht',add_mul,div_mul_cancel₀ _ ht'.ne',mul_comm (u e)]
    exact (Nat.ceil_lt_add_one (mul_pos ht' hu).le).le

end OracleCount.PseudoRegular
