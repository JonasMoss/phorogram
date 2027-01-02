module

public import PseudoRegular.Pooling
public import PseudoRegular.TwoRegions
import Mathlib.Tactic

/-! A clipped population comparison for the lower bound. No minimum width is
required of the input partition. Only the sampling test will have such a cutoff. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {f : ℝ → ℝ} {a b T w : ℝ}

def batchSize (a T w : ℝ) := ⌈a/(T*w)⌉₊
def batchWidth (a T w : ℝ) := batchSize a T w * w

theorem batch_pos (ha : 0 < a) (ht : 0 < T) (hw : 0 < w) : 0 < batchSize a T w :=
  Nat.ceil_pos.mpr (by positivity)

theorem batch_min (ht : 0 < T) (hw : 0 < w) : a ≤ T * batchWidth a T w := by
  have he := (div_le_iff₀ (mul_pos ht hw)).mp (Nat.le_ceil (a/(T*w)))
  unfold batchWidth batchSize
  linarith

def clipped (f : ℝ → ℝ) (a T : ℝ) (B : Bins) :=
  ∑ e ∈ B, (T^2 * popBias f e + cellInt f e / (T * batchWidth a T (width e)))

def wideRate (b T w : ℝ) := 1 / (T * (w / (⌈T*w/b⌉₊:ℝ)))
def adjusted (a b T w : ℝ) := if a ≤ T*w then wideRate b T w else 1/(T * batchWidth a T w)

theorem adjusted_pos (ha : 0 < a) (hb : 0 < b) (ht : 0 < T) (hw : 0 < w) :
    0 < adjusted a b T w := by
  have hq := batch_pos ha ht hw
  have hm : 0 < ⌈T*w/b⌉₊ := Nat.ceil_pos.mpr (by positivity)
  unfold adjusted wideRate batchWidth
  split <;> positivity

theorem charge_clip {A p : ℝ} (hA : 0 ≤ A) (ht : 0 < T) (hw : 0 < w)
    (ha : 0 < a) (hab : a ≤ b) :
    charge A p (adjusted a b T w) + p/(T*w) ≤
      charge A p (wideRate b T w) + p/(T*batchWidth a T w) + a^2/3*A := by
  have ht' := mul_pos ht hw
  have hb := ha.trans_le hab
  unfold adjusted
  split
  next h =>
    have hq : batchSize a T w = 1 := le_antisymm (Nat.ceil_le.mpr (by
      simpa using (div_le_one ht').mpr h)) (batch_pos ha ht hw)
    rw [batchWidth,hq,Nat.cast_one,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  next h =>
    have hl := lt_of_not_ge h
    have hm : ⌈T*w/b⌉₊ = 1 := le_antisymm (Nat.ceil_le.mpr (by
      simpa using (div_le_one hb).mpr (hl.le.trans hab))) (Nat.ceil_pos.mpr (by positivity))
    have hq := (Nat.ceil_lt_add_one (div_pos ha ht').le)
    have he : T * batchWidth a T w ≤ 2*a := by
      unfold batchWidth batchSize
      have hh := mul_lt_mul_of_pos_right hq ht'
      rw [add_mul,div_mul_cancel₀ _ ht'.ne'] at hh
      linarith
    have hp := ha.trans_le (batch_min (a := a) ht hw)
    have hi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le he 2) hA
    rw [wideRate,hm,Nat.cast_one,div_one,charge,charge]
    simp only [div_pow,one_pow,← mul_div_assoc,mul_one,div_div_eq_mul_div]
    nlinarith only [hi,mul_nonneg (sq_nonneg (T*w)) hA]

theorem clipped_lower (h : H1Density f) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ B, FreePartition B →
      fixedC f (runs B) ≤ clipped f a T B + a^2/3*totalEnergy f + ε := by
  let b := max a (2/ε)
  have hb := ha.trans_le (le_max_left a (2/ε))
  filter_upwards [approx_surrogate h hb (half_pos hε),eventually_gt_atTop 0] with T ha' ht B hB
  let M := fun e => ⌈T * width e / b⌉₊
  have hm (e) (he : e ∈ B) : 0 < M e := Nat.ceil_pos.mpr
    (div_pos (mul_pos ht (width_pos hB he)) hb)
  have hw (e) (he : e ∈ subdivide B M) : T * width e ≤ b := by
    obtain ⟨r,hr,hz⟩ := Finset.mem_biUnion.mp he
    obtain ⟨i,_,rfl⟩ := mem_tiles.mp hz
    rw [tile_width]
    change T * (width r / (M r:ℝ)) ≤ b
    have hn : (0:ℝ) < M r := by exact_mod_cast hm r hr
    rw [← mul_div_assoc,div_le_iff₀ hn,mul_comm b]
    exact (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have h1 := (abs_lt.mp (ha' _ (subdivide_free hB hm) hw)).1
  rw [rateCost_eq h hB hm] at h1
  have h2 := fixedC_le_rateCost h hB (k := runs B) le_rfl (v := adjusted a b T)
    (fun _ hw => adjusted_pos ha hb ht hw)
  have h3 := surrogate_refine h hB ht hb hm (fun e he =>
    (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg ht.le (width_pos hB he).le) hb.le)).le)
  have he : 1/b ≤ ε/2 := by
    refine (one_div_le_one_div_of_le (by positivity) (le_max_right a (2/ε))).trans_eq ?_
    field_simp
  have hc : rateCost f (adjusted a b T) B + surrogate f T B ≤
      rateCost f (wideRate b T) B + clipped f a T B + a^2/3*totalEnergy f := by
    have hs : ∑ e ∈ B, cellInt (energy f) e = totalEnergy f := sum_cells h.sq hB
    rw [← hs,Finset.mul_sum,rateCost,rateCost,surrogate,clipped,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e hem => ?_
    linarith only [charge_clip (p := cellInt f e)
      (cell_nonneg (g := energy f) (fun _ _ => sq_nonneg _) hB hem)
      ht (width_pos hB hem) ha (le_max_left a (2/ε))]
  change - (ε/2) < surrogate f T (subdivide B M) - rateCost f (wideRate b T) B at h1
  linarith only [h1,h2,h3,he,hc]

end OracleCount.PseudoRegular
