module

public import PseudoRegular.Pooling
public import PseudoRegular.FixedLimit
import Mathlib.Tactic

/-! # Sampling noise at mandatory region boundaries

The region partition is fixed before observing the sample. Each subdivision
count can depend on the entire sample. Pooling inside each region leaves a
mass error which even a sample-dependent choice of the counts must pay.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {B : Bins} {n : ℕ}

/-- Pathwise lower bound before the subdivision counts are chosen. -/
theorem fixed_region_noise (h : H1Density f) (hb : FreePartition B)
    (X : Fin n → ℝ) {m : ℝ × ℝ → ℕ} (hm : ∀ e ∈ B, 0 < m e) :
    ∑ e ∈ B, noise f X e ≤ histLoss f X (subdivide B m) := by
  have hp := subdivide_free hb hm
  rw [loss_parts h hp, subdivision_sum hb hm (noise f X)]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun e he =>
    bias_nonneg (hp.proper e he).2.1.le) (Finset.sum_le_sum fun e he => ?_)
  obtain ⟨hd,heq⟩ := width_spec hb hm he
  have ht : tile e.1 (m e * rateWidth e (m e)) 0 = e := by
    simp only [tile, Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul, heq, Prod.mk.eta]
  simpa only [ht,zero_mul,zero_add,piece] using noise_batch f X e.1 hd (hm e he) 0

/-- Expected loss includes the binomial mass variance on each fixed region,
even if the selected subdivisions are unbounded and sample dependent. -/
theorem fixed_region_risk (h : H1Density f) (hn : 0 < n) (hb : FreePartition B)
    {M : (Fin n → ℝ) → ℝ × ℝ → ℕ} (hm : ∀ X, ∀ e ∈ B, 0 < M X e)
    (hi : Integrable (fun X => histLoss f X (subdivide B (M X))) (sampleLaw f n)) :
    (∑ e ∈ B, cellInt f e * (1 - cellInt f e) / width e) / n ≤
      ∫ X, histLoss f X (subdivide B (M X)) ∂sampleLaw f n := by
  unfold sampleLaw at hi ⊢
  rw [← h.law_ext] at hi ⊢
  have hv (e) (he : e ∈ B) :
      Integrable (fun X : Fin n → ℝ => noise f X e) (iidLaw (densLaw (ext f)) n) := by
    obtain ⟨hl,hw,hr⟩ := hb.proper e he
    exact (h.dens.mass_var hn hl hw.le hr).1.div_const _
  refine le_trans ?_ (integral_mono (integrable_finsetSum _ hv) hi
    (fun X => fixed_region_noise h hb X (hm X)))
  rw [integral_finsetSum _ hv, Finset.sum_div]
  refine le_of_eq (Finset.sum_congr rfl fun e he => ?_)
  obtain ⟨hl,hw,hr⟩ := hb.proper e he
  unfold noise
  rw [integral_div, mass_var_eq h.dens hn hl hw.le hr, mass_eq h hb he, div_right_comm]

/-- For k+1 equally spaced regions, fixing the boundaries costs at least
(k+1-C)/n in expected loss. The constant depends only on the density. -/
theorem equal_region_risk (h : H1Density f) :
    ∃ C : ℝ, ∀ {n k : ℕ}, 0 < n → ∀ M : (Fin n → ℝ) → ℝ × ℝ → ℕ,
    (∀ X, ∀ e ∈ equalRegions k, 0 < M X e) →
    Integrable (fun X => histLoss f X (subdivide (equalRegions k) (M X))) (sampleLaw f n) →
    ((k:ℝ)+1-C) / n ≤
      ∫ X, histLoss f X (subdivide (equalRegions k) (M X)) ∂sampleLaw f n := by
  obtain ⟨C,hC⟩ := correction_bound h
  refine ⟨C, fun {n k} hn M hm hi => ?_⟩
  have hb := equalRegions_free k
  apply le_trans _ (fixed_region_risk h hn hb hm hi)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hs : ∑ e ∈ equalRegions k, cellInt f e / width e = (k:ℝ)+1 := by
    calc
      _ = ∑ e ∈ equalRegions k, cellInt f e * ((k:ℝ)+1) := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [equalRegions_eq] at he
        obtain ⟨i,_,rfl⟩ := mem_tiles.mp he
        simp only [tile_width, one_div, div_inv_eq_mul]
      _ = _ := by rw [← Finset.sum_mul,sum_cells (int_density h) hb,h.mass,one_mul]
  have hu := (hC _ hb).2
  rw [← hs]
  refine (sub_le_sub_left hu _).trans_eq ?_
  rw [correction, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- When the number of fixed equal regions divided by n^(1/3) tends to ρ,
any limiting scaled mean loss is at least ρ. -/
theorem equal_region_limit (h : H1Density f) {k : ℕ → ℕ} {ρ L : ℝ}
    {M : ∀ n, (Fin n → ℝ) → ℝ × ℝ → ℕ}
    (hk : Tendsto (fun n => ((k n : ℝ)+1) / scale n) atTop (𝓝 ρ))
    (hm : ∀ᶠ n in atTop, ∀ X, ∀ e ∈ equalRegions (k n), 0 < M n X e)
    (hi : ∀ᶠ n in atTop, Integrable
      (fun X => histLoss f X (subdivide (equalRegions (k n)) (M n X))) (sampleLaw f n))
    (hl : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (subdivide (equalRegions (k n)) (M n X)) ∂sampleLaw f n)
      atTop (𝓝 L)) : ρ ≤ L := by
  obtain ⟨C,hC⟩ := equal_region_risk h
  have ht := hk.sub ((tendsto_const_nhds (x := C)).div_atTop scale_limit)
  rw [sub_zero] at ht
  refine le_of_tendsto_of_tendsto ht hl ?_
  filter_upwards [eventually_gt_atTop 0,hm,hi] with n hn hmn hin
  have hp := scale_pos hn
  rw [← scale_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC hn (M n) hmn hin) (sq_nonneg _))
  rw [← scale_cube n]
  exact le_of_eq (by field_simp)

end OracleCount.PseudoRegular
