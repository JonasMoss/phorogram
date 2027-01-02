module
public import FactorFour.Exists
public import FactorFour.LikeLocal
import Mathlib.Tactic

/-! Measurable likelihood fits with any positive tolerance exist, for every sample. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot
variable {k n : ℕ} {w : ℝ} {s t : Fin (k+1) → ℝ}

theorem logScore_fitted (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (X : Fin n → ℝ) :
    logScore X (fitted X t) = -∑ i, Real.log (freq X t i / width t i) * freq X t i :=
  logScore_step hw ht fun _ => rfl

theorem exists_log_marks (hw : 0 < w) (ht : t ∈ Cuts k w) (X : Fin n → ℝ) {e : ℝ} (he : 0 < e) :
    ∃ u ∈ Cuts k w, (∀ j, u j ∈ Marks w) ∧
      logScore X (fitted X u) ≤ logScore X (fitted X t) + e := by
  obtain ⟨u,hu,hm,hf,hn⟩ := exists_shift hw ht X (show 0 < e*w/(k+1) by positivity)
  refine ⟨u,hu,hm,?_⟩
  rw [logScore_fitted hw.le hu,logScore_fitted hw.le ht]
  simp only [hf]
  have h1 (i : Fin k) : Real.log (freq X t i/width t i) * freq X t i ≤
      Real.log (freq X t i/width u i) * freq X t i + e/(k+1) := by
    have a := width_pos hw ht i
    have b := width_pos hw hu i
    have he' : 0 < e/(k+1) := by positivity
    rcases (freq_nonneg X t i).eq_or_lt with h0 | h0
    · rw [← h0]; simpa using he'.le
    have c : freq X t i ≤ 1 := (le_abs_self _).trans (freq_abs hw.le ht X i)
    have d := Real.log_le_sub_one_of_pos (div_pos b a)
    have g : width u i/width t i - 1 ≤ e/(k+1) := by
      have : width u i/width t i - 1 = (width u i - width t i)/width t i := by field_simp
      rw [this,div_le_iff₀ a]
      refine (hn i).trans ?_
      have : e*w/(k+1) = e/(k+1)*w := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (ht.2.2 i) he'.le
    have h2 : Real.log (freq X t i/width t i) - Real.log (freq X t i/width u i) =
        Real.log (width u i/width t i) := by
      rw [Real.log_div h0.ne' a.ne',Real.log_div h0.ne' b.ne',Real.log_div b.ne' a.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_right (d.trans g) h0.le]
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h2
  have h3 : (k:ℝ)*(e/(k+1)) ≤ e := by
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- For every width and positive tolerance there is a measurable likelihood fit. -/
theorem exists_log_fits (hw : 0 < w) (hs : s ∈ Cuts k w) (n : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ T : (Fin n → ℝ) → Fin (k+1) → ℝ, LogFits w e T := by
  refine exists_fitsFor hs (fun t ht => ?_) (-(k*|Real.log (1/w)|)) (fun X t ht => ?_)
    (fun X t ht e he => exists_log_marks hw ht X he) he
  · simp only [logScore_fitted hw.le ht]
    have h (l) := freq_meas (n := n) (T := fun _ => t) hw.le measurable_const (fun _ => ht) l
    exact (Finset.measurable_fun_sum _ fun l _ =>
      ((h l).div_const _).log.mul (h l)).neg
  · rw [logScore_fitted hw.le ht,neg_le_neg_iff]
    have := Finset.sum_le_card_nsmul Finset.univ
      (fun l => Real.log (freq X t l/width t l) * freq X t l) |Real.log (1/w)| fun l _ => by
        have c : freq X t l ≤ 1 := (le_abs_self _).trans (freq_abs hw.le ht X l)
        rcases (freq_nonneg X t l).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        have a := Real.log_le_log (div_pos h0 (width_pos hw ht l))
          (div_le_div₀ zero_le_one c hw (ht.2.2 l))
        have b := mul_le_mul_of_nonneg_right (a.trans (le_abs_self _)) h0.le
        exact b.trans (mul_le_of_le_one_right (abs_nonneg _) c)
    rwa [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at this

end OracleCount.FactorFour
