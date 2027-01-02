module

public import PseudoRegular.PathSandwich
public import PriceLimit.Defs
import Mathlib.Tactic

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open AlmostSure PriceLimit

variable {B : Bins} {W : ℝ → ℝ} {u : ℝ → ℝ}
variable {K k b : ℕ} {s d τ δ L : ℝ}

/-- Energy is additive on any regular grid. -/
theorem mergeEnergy_grid (B : Bins) (W : ℝ → ℝ) (K : ℕ) (d : ℝ) :
    ∑ k ∈ Finset.range K, mergeEnergy B W (k*d) (k*d+d) = mergeEnergy B W 0 (K*d) := by
  induction K with
  | zero => simp [mergeEnergy,binWeight]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,mergeEnergy_add,Nat.cast_succ,add_mul,one_mul]

theorem mergeCurve_ene (hb : PartOn 0 (K*d) B) (hd : 0 < d) (W : ℝ → ℝ) :
    ene d (fun i => mergeCurve B W (i*d)) 0 K ≤ mergeEnergy B W 0 (K*d) := by
  rw [← mergeEnergy_grid,ene,← Finset.range_eq_Ico]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 : (i:ℝ)+1 ≤ K := by exact_mod_cast Finset.mem_range.mp hi
  have h2 : i*d+d ≤ K*d := by simpa [add_mul] using mul_le_mul_of_nonneg_right h1 hd.le
  have hv := mergeCurve_energy hb W (show 0 ≤ i*d by positivity)
    (show i*d < i*d+d by linarith) h2
  rw [add_sub_cancel_left] at hv
  simpa only [Nat.cast_add_one,add_mul,one_mul] using hv

/-- A bounded-energy interpolant supplies a discrete admissible curve
on any refinement into b equal subcells per block. -/
theorem mergeCurve_curve (hb : PartOn 0 (K*τ) B) (hd : 0 < d) (he : b*d = τ)
    (hc : mergeEnergy B W 0 (K*τ) ≤ 5*(K*τ)) :
    Curve d 5 (K*b) (fun i => mergeCurve B W (i*d)) := by
  have h : ((K*b:ℕ):ℝ)*d = K*τ := by rw [Nat.cast_mul,mul_assoc,he]
  rw [← h] at hb hc
  exact (mergeCurve_ene hb hd W).trans hc

open Classical in
/-- Blocks with excessive displacement from their left endpoint. -/
def moveBad (K : ℕ) (τ δ : ℝ) (u : ℝ → ℝ) : Finset ℕ :=
  (Finset.range K).filter (fun k => ∃ x ∈ Icc (k*τ) (k*τ+τ), δ*√τ < |u x-u (k*τ)|)

theorem mem_moveBad :
    k ∈ moveBad K τ δ u ↔ k < K ∧ ∃ x ∈ Icc (k*τ) (k*τ+τ), δ*√τ < |u x-u (k*τ)| := by
  simp [moveBad]

theorem moveBad_energy (hb : PartOn 0 (K*τ) B) (ht : 0 < τ) (hδ : 0 < δ)
    (hk : k ∈ moveBad K τ δ (mergeCurve B W)) :
    δ^2 ≤ mergeEnergy B W (k*τ) (k*τ+τ) := by
  obtain ⟨hk,x,⟨hx,hy⟩,hu⟩ := mem_moveBad.mp hk
  have hi : (k:ℝ)+1 ≤ K := by exact_mod_cast hk
  have hl : k*τ+τ ≤ K*τ := by simpa [add_mul] using mul_le_mul_of_nonneg_right hi ht.le
  have hlt : k*τ < x := hx.lt_of_ne (by
    rintro he
    rw [← he,sub_self,abs_zero] at hu
    exact (not_lt_of_ge (by positivity : 0 ≤ δ*√τ)) hu)
  have he := mergeCurve_energy hb W (by positivity) hlt (hy.trans hl)
  have hm := mergeEnergy_add B W (k*τ) x (k*τ+τ)
  have hn := mergeEnergy_nonneg B W hy
  have hsq := pow_le_pow_left₀ (by positivity) hu.le 2
  rw [mul_pow,sq_sqrt ht.le,sq_abs] at hsq
  refine le_trans ?_ (he.trans (by linarith only [hm,hn]))
  rw [le_div_iff₀ (sub_pos.mpr hlt)]
  exact (mul_le_mul_of_nonneg_left (by linarith : x-k*τ ≤ τ) (sq_nonneg δ)).trans hsq

theorem moveBad_card (hb : PartOn 0 (K*τ) B) (ht : 0 < τ) (hδ : 0 < δ)
    (hc : mergeEnergy B W 0 (K*τ) ≤ 5*(K*τ)) :
    ((moveBad K τ δ (mergeCurve B W)).card : ℝ) ≤ 5*(K*τ)/δ^2 := by
  classical
  rw [le_div_iff₀ (by positivity),← nsmul_eq_mul,← Finset.sum_const]
  rw [← mergeEnergy_grid] at hc
  refine (Finset.sum_le_sum fun i hi => moveBad_energy hb ht hδ hi).trans ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => mergeEnergy_nonneg _ _ (by linarith)).trans hc

end OracleCount.PseudoRegular
