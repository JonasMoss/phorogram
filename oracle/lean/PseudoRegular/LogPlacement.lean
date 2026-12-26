module

public import PseudoRegular.LogDensity
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

variable {f : ℝ → ℝ} {t : ℝ}

theorem startDens_ae (f : ℝ → ℝ) (t : ℝ) :
    startSlope (ext f) (runSlope f) t =ᵐ[unitVol] startDens f t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simp only [startSlope,startDens,runSlope,ext_eq (Ioc_subset_Icc_self hx),indicator_of_mem hx]

theorem startDens_int (h : H1Density f) (ht : 0 < t) : Integrable (startDens f t) unitVol := by
  have hi := (start_deriv h.dens ht univ).1
  rw [Measure.restrict_univ] at hi
  exact hi.congr (startDens_ae f t)

theorem start_support (h : H1Density f) (ht : 0 < t) :
    ∀ᵐ x ∂unitVol, Supports (fun s => runD (ext f) (runSlope f) s x) t (startDens f t x) := by
  filter_upwards [runD_hasDeriv h.dens ht,startDens_ae f t] with x hx he
  rw [← he]
  exact supports_of_deriv (runD_concave h.dens x) ht hx

theorem start_envelope (hp : LargePrice) (h : H1Density f) :
    ∃ A : ℝ, ∀ᶠ t : ℝ in atTop, ∀ᵐ x ∂unitVol,
      ‖t^2/log t*startDens f t x‖ ≤ A * runWeight f x := by
  obtain ⟨A,ha,he⟩ := log_envelope hp h
  refine ⟨4*A,?_⟩
  filter_upwards [eventually_gt_atTop (2:ℝ),he,
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually he] with t ht h1 h2
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  have hl := log_pos ht1
  filter_upwards [h1,h2,start_support h ht0] with x hx hy hs
  let F := fun s => runD (ext f) (runSlope f) s x
  let K := runWeight f x * regularK
  have hd : 0 ≤ startDens f t x := by
    have h3 : F t ≤ F (t+1) := runD_mono h.dens x ht0.le (by show 0 ≤ t+1; positivity) (by linarith)
    have h4 : F (t+1) ≤ F t + startDens f t x * (t+1-t) := hs _ (by positivity)
    nlinarith
  rw [Real.norm_of_nonneg (by positivity)]
  have h3 : 0 ≤ t/log t*(K-F t) := hx.1
  have h4 : t/log t*(K-F (t/2)) ≤ 2*(A*runWeight f x) := by
    have h5 : (t/2)/log (t/2)*(K-F (t/2)) ≤ A*runWeight f x := hy.2
    have ht2 : 1 < t/2 := by linarith
    have hl2 := log_pos ht2
    have h6 : 0 ≤ K-F (t/2) := nonneg_of_mul_nonneg_right hy.1 (by dsimp; positivity)
    have h7 : t/log t ≤ 2*((t/2)/log (t/2)) := by
      rw [← mul_div_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact div_le_div_of_nonneg_left ht0.le hl2 (log_le_log (by positivity) (by linarith))
    linarith [mul_le_mul_of_nonneg_right h7 h6]
  have hs' := Supports.compare (F := F) (K := K) hs ht1 (by norm_num : (0:ℝ) < 1/2)
  rw [show t*(1/2) = t/2 by ring] at hs'
  linarith


/-- Work along arbitrary sequences so that a single null set suffices for
all the differentiability assertions. -/
theorem start_scaled_l1 (hp : LargePrice) (h : H1Density f) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {T a : ι → ℝ} {c : ℝ} (ht : Tendsto T l atTop)
    (ha : Tendsto a l (𝓝 c)) :
    Tendsto (fun i => ∫ x, |a i * (T i ^ 2/log (T i)*startDens f (T i) x) -
      c * (binRate/2*smallWeight f x)| ∂unitVol) l (𝓝 0) := by
  obtain ⟨A,hA⟩ := start_envelope hp h
  refine tendsto_iff_seq_tendsto.mpr fun u hu => ?_
  have ht' := ht.comp hu
  have ha' := ha.comp hu
  have he : ∀ᵐ x ∂unitVol, ∀ n : ℕ, 0 < T (u n) →
      Supports (fun s => runD (ext f) (runSlope f) s x) (T (u n)) (startDens f (T (u n)) x) := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : 0 < T (u n)
    · exact (start_support h hn).mono fun _ hs _ => hs
    · exact ae_of_all _ fun _ hn' => absurd hn' hn
  let W := fun x => c * (binRate/2*smallWeight f x)
  have hw : Integrable W unitVol := ((smallWeight_int h).const_mul _).const_mul _
  let V := fun n x => |a (u n)*(T (u n)^2/log (T (u n))*startDens f (T (u n)) x) - W x|
  have hh : Tendsto (fun n => ∫ x, V n x ∂unitVol) atTop (𝓝 (∫ _x, (0:ℝ) ∂unitVol)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (|c|+1)*(A*runWeight f x) + |W x|) ?_ ?_
      ((((runWeight_int h).const_mul A).const_mul _).add hw.abs) ?_
    · filter_upwards [ht'.eventually (eventually_gt_atTop 0)] with n hn
      exact (((((startDens_int h hn).const_mul _).const_mul _).sub hw).abs).aestronglyMeasurable
    · filter_upwards [ht'.eventually hA,ha'.abs.eventually_lt_const (lt_add_one _)] with n hn hn'
      filter_upwards [hn] with x hx
      unfold V
      rw [Real.norm_eq_abs,abs_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul]
      rw [Real.norm_eq_abs] at hx
      exact mul_le_mul hn'.le hx (abs_nonneg _) (by positivity)
    · filter_upwards [he,weight_log_gap hp h] with x hx hx'
      have hlim := hx'.slopes (d := fun n => startDens f (T (u n)) x) ht'
        ((ht'.eventually (eventually_gt_atTop 0)).mono fun n hn => hx n hn)
      have hzero := ((ha'.mul hlim).sub_const (W x)).abs
      rwa [show c*(binRate/2*smallWeight f x) = W x from rfl,sub_self,abs_zero] at hzero
  rw [integral_zero] at hh
  exact hh

end OracleCount.PseudoRegular
