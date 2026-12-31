import Greedy.NoiseCount
import HaarRisk.PaperKmt
import AlmostSure.Bins
import Count.UniformTime

/-!
# Centred counts of a uniform sample as a Brownian path

`tally u i` is the number of observations below i/n, minus i. `coupling` puts these n+1 numbers next
to a Brownian motion X at the times 0, ..., n, with an error that is rarely above n^(1/12). It is the
theorem of Komlós, Major and Tusnády in the form used here.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace GrownNoise
open OracleCount OracleCount.HaarRisk

/-- Number of observations below i/n, minus its mean i. -/
def tally {n : ℕ} (u : Fin n → ℝ) (i : ℕ) : ℝ := n * leftCDF u ((i:ℝ)/n) - i

/-- Brownian motion next to the counts of a uniform sample. -/
structure Coupled (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (V : Ω → Fin n → ℝ)
    (X : ℝ≥0 → Ω → ℝ) (d : Ω → ℝ) : Prop where
  sample : MeasurePreserving V P (iidLaw uniformTime n)
  brownian : IsPreBrownianReal X P
  near : ∀ᵐ ω ∂P, ∀ i ≤ n, |tally (V ω) i - (X i ω - (i:ℝ)/n * X n ω)| ≤ d ω

theorem count_eq {Ω : Type*} {U : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} {V : Fin n → ℝ}
    (h : ∀ i, V i = U i ω) (t : ℝ) :
    (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, (Iic t).indicator (fun _ => (1:ℝ)) (U k ω) = rightCDF V t := by
  rw [Finset.sum_range, rightCDF, inv_mul_eq_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [h i]; rfl

theorem right_mem {n : ℕ} (V : Fin n → ℝ) (t : ℝ) : rightCDF V t ∈ Icc (0:ℝ) 1 := by
  have h : ∀ i, (if V i ≤ t then (1:ℝ) else 0) ∈ Icc (0:ℝ) 1 := fun i => by split_ifs <;> simp
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h i).1) n.cast_nonneg, ?_⟩
  refine div_le_one_of_le₀ ?_ n.cast_nonneg
  exact (Finset.sum_le_sum fun i _ => (h i).2).trans (by simp)

/-- No observation of a uniform sample is a multiple of 1/n. -/
theorem off_grid (n : ℕ) : ∀ᵐ u ∂iidLaw uniformTime n, ∀ i : ℕ,
    leftCDF u ((i:ℝ)/n) = rightCDF u ((i:ℝ)/n) := by
  have h : ∀ᵐ u ∂iidLaw uniformTime n, ∀ (i : ℕ) (k : Fin n), u k ≠ (i:ℝ)/n := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_
    exact (measurePreserving_eval (fun _ : Fin n => uniformTime) k).quasiMeasurePreserving.ae
      (p := fun x => x ≠ (i:ℝ)/n) (by simp [ae_iff])
  filter_upwards [h] with u hu i
  unfold leftCDF rightCDF
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [(hu i k).le_iff_lt]

theorem coupling : ∃ A K c : ℝ, 0 < A ∧ 0 < K ∧ 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (V : Ω → Fin n → ℝ) (X : ℝ≥0 → Ω → ℝ) (d : Ω → ℝ), Coupled n Ω P V X d ∧
      ∀ x : ℝ, 0 ≤ x → P.real {ω | A * Real.log n + x < d ω} ≤ K * Real.exp (-c*x) := by
  obtain ⟨A, K, c, hA, hK, hc, H⟩ := exists_classicalKMT
  refine ⟨A, K, c, hA, hK, hc, fun n hn => ?_⟩
  obtain ⟨Ω, mΩ, P, hP, U, W, hi, hU, hW, ht⟩ := H n hn
  obtain ⟨V, hV, hVe⟩ := exists_sample hi hU n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
  have hc0 : ((n:ℝ≥0))⁻¹ ≠ 0 := by simp [hn.ne']
  refine ⟨Ω, mΩ, P, hP, V, _, fun ω => √(n:ℝ) * ratDev U W n ω,
    ⟨hV, hW.toIsPreBrownianReal.smul hc0, ?_⟩, fun x hx => ?_⟩
  · filter_upwards [hVe, hW.cont, hV.quasiMeasurePreserving.ae (off_grid n)] with ω hv hc hg i hin
    let F : RatUnit → ℝ := fun q => |√(n:ℝ) * (((n:ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      (Iic (q.val:ℝ)).indicator (fun _ => (1:ℝ)) (U k ω)) - (q.val:ℝ)) - rawBridge W q.val ω|
    have hbd : BddAbove (range F) := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (rawBridge_continuous hc).continuousOn (s := Icc (0:ℝ) 1)
      refine ⟨√(n:ℝ)*1 + B, ?_⟩
      rintro _ ⟨q, rfl⟩
      refine (abs_sub _ _).trans (add_le_add ?_ (hB _ q.2))
      rw [abs_mul, abs_of_pos hr, count_eq hv]
      refine mul_le_mul_of_nonneg_left ?_ hr.le
      have := right_mem (V ω) q.val
      rw [abs_le]
      exact ⟨by linarith [this.1, q.2.2], by linarith [this.2, q.2.1]⟩
    have hin' : (i:ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hin
    let q : RatUnit := ⟨(i:ℚ)/n, by push_cast; exact ⟨by positivity, hin'⟩⟩
    have hq : ((q.val:ℚ):ℝ) = (i:ℝ)/n := by simp [q]
    have h1 := le_ciSup hbd q
    simp only [F] at h1
    rw [count_eq hv, hq, ← hg i] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hr.le
    refine le_trans (le_of_eq ?_) h2
    rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr]
    congr 1
    have e1 : clamp ((i:ℝ)/n) = (n:ℝ≥0)⁻¹ * i := by
      apply NNReal.coe_injective
      rw [clamp_of_mem ⟨by positivity, hin'⟩]; push_cast; rw [inv_mul_eq_div]
    have e2 : (n:ℝ≥0)⁻¹ * (n:ℝ≥0) = 1 := inv_mul_cancel₀ (by simp [hn.ne'])
    have e3 : (√(((n:ℝ≥0)⁻¹ : ℝ≥0):ℝ))⁻¹ = √(n:ℝ) := by
      push_cast; rw [Real.sqrt_inv, inv_inv]
    have e4 : √(n:ℝ) * √(n:ℝ) = n := Real.mul_self_sqrt hn'.le
    rw [e2, e3, rawBridge, clamp_of_mem ⟨by positivity, hin'⟩, e1, tally]
    calc _ = n * (leftCDF (V ω) ((i:ℝ)/n) - i/n) - √(n:ℝ) *
          (W ((n:ℝ≥0)⁻¹ * i) ω - (i:ℝ)/n * W 1 ω) := by field_simp
      _ = _ := by linear_combination (-(leftCDF (V ω) ((i:ℝ)/n) - i/n)) * e4
  · refine le_trans (le_of_eq ?_) (ht x hx)
    congr 1; ext ω
    simp only [mem_ofPred_eq]
    rw [div_lt_iff₀ hr, mul_comm (√(n:ℝ))]

end GrownNoise
