module

public import PseudoRegular.Clipping
import Mathlib.Tactic

/-! The sampling estimate needed for selection is only tested on disjoint
regular prefixes of regions, with gaps and a positive scaled minimum width. -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {f : ℝ → ℝ} {n k : ℕ} {a ε C : ℝ} {X : Fin n → ℝ}

def sampleGap (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) :=
  scale n ^ 2 * noise f X e - cellInt f e / (scale n * width e)

def SamplingTest (f : ℝ → ℝ) (X : Fin n → ℝ) (k : ℕ) (a ε : ℝ) : Prop :=
  ∀ R, FreePartition R → R.card ≤ k → ∀ (d : ℝ × ℝ → ℝ) (m : ℝ × ℝ → ℕ),
    (∀ e ∈ R, a ≤ scale n * d e) → (∀ e ∈ R, m e * d e ≤ width e) →
    |∑ e ∈ R, ∑ j ∈ Finset.range (m e), sampleGap f X (tile e.1 (d e) j)| ≤ ε

theorem test_upper (h : H1Density f) (hg : SamplingTest f X k a ε)
    {B : Bins} (hb : FreePartition B) (hk : runs B ≤ k) (hw : ∀ e ∈ B, a ≤ scale n * width e) :
    scale n ^ 2 * histLoss f X B ≤ surrogate f (scale n) B + ε := by
  obtain ⟨R,hr,hcard,M,hm,rfl⟩ := (run_budget_iff hb k).mp hk
  have ha (e) (he : e ∈ R) : a ≤ scale n * rateWidth e (M e) := by
    have hh := hw (tile e.1 (rateWidth e (M e)) 0)
      (Finset.mem_biUnion.mpr ⟨e,he,mem_tiles.mpr ⟨0,hm e he,rfl⟩⟩)
    rwa [tile_width] at hh
  have hd (e) (he : e ∈ R) : M e * rateWidth e (M e) ≤ width e := by
    unfold width
    linarith [(width_spec hr hm he).2]
  have ht : |∑ z ∈ subdivide R M, sampleGap f X z| ≤ ε := by
    rw [subdivision_sum hr hm]
    exact hg R hr hcard _ M ha hd
  simp only [sampleGap,Finset.sum_sub_distrib,← Finset.mul_sum] at ht
  rw [loss_parts h hb,surrogate,Finset.sum_add_distrib,← Finset.mul_sum,mul_add]
  linarith only [(abs_le.mp ht).2]

theorem pool_gap (h : H1Density f) (hc : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ C)
    (hn : 0 < n) (X : Fin n → ℝ) {R : Bins} (hr : FreePartition R)
    {M : ℝ × ℝ → ℕ} (hm : ∀ e ∈ R, 0 < M e) {e} (he : e ∈ R) {q : ℕ} (hq : 0 < q) :
    let d := rateWidth e (M e)
    (∑ j ∈ Finset.range (M e/q), sampleGap f X (tile e.1 (q*d) j)) ≤
      scale n ^ 2 * (∑ i ∈ Finset.range (M e), noise f X (piece e (M e) i)) -
        cellInt f e / (scale n * (q*d)) + C/scale n := by
  obtain ⟨hd,heq⟩ := width_spec hr hm he
  have hend : M e * rateWidth e (M e) = width e := by unfold width; linarith
  have h1 := pooled_mass h hc hr he hd hend hq (scale_pos hn)
  have h2 := mul_le_mul_of_nonneg_left (noise_pool f X e.1 hd hq (M e)) (sq_nonneg (scale n))
  simp only [sampleGap,Finset.sum_sub_distrib,← Finset.mul_sum,tile_width,piece]
  linarith only [h1,h2]

theorem test_lower (h : H1Density f) (hc : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ C)
    (hn : 0 < n) (ha : 0 < a) (hg : SamplingTest f X k a ε)
    {B : Bins} (hb : FreePartition B) (hk : runs B ≤ k) :
    clipped f a (scale n) B ≤ scale n ^ 2 * histLoss f X B + ε + k * (C/scale n) := by
  have ht := scale_pos hn
  obtain ⟨R,hr,hcard,M,hm,rfl⟩ := (run_budget_iff hb k).mp hk
  let q := fun e => batchSize a (scale n) (rateWidth e (M e))
  let d := fun e => batchWidth a (scale n) (rateWidth e (M e))
  let m := fun e => M e / q e
  have hw (e) (he : e ∈ R) : a ≤ scale n * d e := batch_min ht (width_spec hr hm he).1
  have hl (e) (he : e ∈ R) : m e * d e ≤ width e := by
    have hh : (m e:ℝ) * q e ≤ M e := by exact_mod_cast Nat.div_mul_le_self (M e) (q e)
    obtain ⟨hd,heq⟩ := width_spec hr hm he
    change (m e:ℝ) * (q e * rateWidth e (M e)) ≤ e.2 - e.1
    rw [← mul_assoc]
    linarith [mul_le_mul_of_nonneg_right hh hd.le]
  have h1 := (abs_le.mp (hg R hr hcard d m hw hl)).1
  have h2 := Finset.sum_le_sum fun e he =>
    pool_gap h hc hn X hr hm he (q := q e) (batch_pos ha ht (width_spec hr hm he).1)
  have h3 := h1.trans h2
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at h3
  have heq : (∑ z ∈ subdivide R M, cellInt f z / (scale n * batchWidth a (scale n) (width z))) =
      ∑ e ∈ R, cellInt f e / (scale n * (q e * rateWidth e (M e))) := by
    rw [subdivision_sum hr hm]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [piece_width,← Finset.sum_div,piece_integral hr hm he (int_cell (int_density h) hr he)]
    rfl
  have hC := (h.nonneg 0 ⟨le_rfl,zero_le_one⟩).trans (hc _ ⟨le_rfl,zero_le_one⟩)
  have h4 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard : (R.card:ℝ) ≤ k) (div_nonneg hC ht.le)
  rw [clipped,Finset.sum_add_distrib,← Finset.mul_sum,heq,loss_parts h hb,mul_add,
    subdivision_sum hr hm (noise f X)]
  linarith only [h3,h4]

end OracleCount.PseudoRegular
