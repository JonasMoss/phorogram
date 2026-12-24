module
public import HaarRisk.NoiseEnvelope
public import HaarRisk.WindowGrid
import Mathlib.Tactic

/-! From local maxima to a simultaneous envelope for adaptive families. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}
    {s : ℝ} {A : ℝ → ℝ}

structure WindowControl (μ : Measure Ω) (X : ℝ → Ω → ℝ) (A : ℝ → ℝ) : Prop where
  mono : MonotoneOn A (Icc 0 1)
  local_bound : ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 → ∀ S : Finset ℝ,
    (∀ t ∈ S, t ∈ Icc l r) → ∃ M : Ω → ℝ,
    Integrable (fun ω => M ω ^ 2) μ ∧
    (∀ ω, ∀ t ∈ S, |X t ω - X l ω| ≤ M ω) ∧
    (∫ ω, M ω ^ 2 ∂μ) ≤ 4 * (A r-A l)

/-- The majorant dominates even a family selected after seeing the entire process. -/
theorem WindowControl.band (h : WindowControl μ X A) (P : Bins) (hs : 0 < s) :
    NoiseBound μ X P s (2*s) (48/s*(A 1-A 0)) := by
  classical
  let S := P.image Prod.fst ∪ P.image Prod.snd
  let l := fun j : ℕ => min 1 ((j:ℝ)*s)
  let r := fun j : ℕ => min 1 (((j:ℝ)+3)*s)
  have hx (j : ℕ) : ∃ M : Ω → ℝ, Integrable (fun ω => M ω ^ 2) μ ∧
      (∀ ω, ∀ t ∈ S, t ∈ Icc (l j) (r j) → |X t ω - X (l j) ω| ≤ M ω) ∧
      (∫ ω, M ω ^ 2 ∂μ) ≤ 4 * (A (r j)-A (l j)) := by
    have hl : 0 ≤ l j := le_min zero_le_one (by positivity)
    have hlr : l j ≤ r j := min_le_min le_rfl
      (mul_le_mul_of_nonneg_right (by linarith) hs.le)
    obtain ⟨M,hi,hb,he⟩ := h.local_bound _ _ hl hlr (min_le_left _ _)
      (S.filter (· ∈ Icc (l j) (r j))) (fun _ ht => (Finset.mem_filter.mp ht).2)
    exact ⟨M,hi,fun ω t ht h' => hb ω t (Finset.mem_filter.mpr ⟨ht,h'⟩),he⟩
  choose M hi hb he using hx
  obtain ⟨N,hN⟩ := exists_nat_gt (1/s)
  refine ⟨fun ω => 4/s * ∑ j ∈ Finset.range N, M j ω ^ 2,
    (integrable_finsetSum _ (fun j _ => hi j)).const_mul _,fun ω => by positivity,?_,?_⟩
  · rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]
    have h1 := Finset.sum_le_sum (s := Finset.range N) (fun j _ => he j)
    rw [← Finset.mul_sum] at h1
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
      (window_energy h.mono hs N) (by norm_num : (0:ℝ) ≤ 4))) (by positivity : 0 ≤ 4/s)).trans_eq
      (by ring)
  intro ω J hj hd hp
  apply window_charge (fun x => X x ω) (fun j => M j ω) S hs
    ((div_lt_iff₀ hs).mp hN).le hp hd
  · exact fun e he => ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hj he)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hj he))⟩
  intro j _ t ht hw
  have hl : l j = (j:ℝ)*s := min_eq_right (hw.1.trans (hw.2.trans (min_le_left _ _)))
  simpa only [hl] using hb j ω t ht ⟨hl.le.trans hw.1,hw.2⟩

theorem WindowControl.above (h : WindowControl μ X A) (P : Bins) (hs : 0 < s) :
    NoiseBound μ X P s 1 (96/s*(A 1-A 0)) :=
  NoiseBound.scales P (sub_nonneg.mpr (h.mono (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one)) (fun _ ha => h.band P ha) hs

end OracleCount.HaarRisk
