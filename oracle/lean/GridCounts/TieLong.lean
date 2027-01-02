module
public import GridCounts.TieVisitRoot
public import GridCounts.TieLongBins
public import GridCounts.VisitPhysical
import Mathlib.Tactic

/-! # Long bins in both fits on a fixed window

For oracle/notes/ratio-one-general.md, §5, Step 3a(a).
The same sample envelope controls all paths with n-scaled excess
at most one over the single sample bin. At natural width w the
second moment of the envelope is at most a constant divided by w.
-/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem tie_long {m M E D R : ℝ} (hm : 0 < m) (hM : m ≤ M) (hR : 1 ≤ R) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
      {n : ℕ} {T G A B w : ℝ}, VisitData f n T G A B m M E R →
      M*R/T ≤ 1/2 → 0 < w → w ≤ R → 2 ≤ (n:ℝ)*(m*w/T) →
      ∃ V : (Fin n → ℝ) → ℝ, Measurable V ∧ (∀ z, 0 ≤ V z) ∧
        Integrable (fun z => V z ^ 2) (iidLaw (densLaw f) n) ∧
        (∫ z, V z ^ 2 ∂iidLaw (densLaw f) n) ≤ H/w ∧
        ∀ᵐ z ∂iidLaw (densLaw f) n, ∀ {S : Set ℝ} {F : ℝ → ℝ → ℝ}
          {x : ℕ → ℝ} {j : ℕ} {q : ℝ → ℝ},
          BestPath S F x j → x 0 = A → x j = B → BoundedSlope A B D q →
          (n:ℝ)*(pathCost (histogramFee (observedMass n (draw n z)) q 0) x 0 j -
            histogramFee (observedMass n (draw n z)) q 0 A B) ≤ 1 →
          ((longBins x j (w/T)).card:ℝ) ≤ V z := by
  obtain ⟨H,hH,hroot⟩ := tie_visit_root
  let K := tieVisitFactor m M D E R
  have hM' := hm.trans_le hM
  have hr := zero_lt_one.trans_le hR
  have hK : 0 ≤ K := by unfold K tieVisitFactor; positivity
  refine ⟨(3+24*K^2*H)*(4*M*R/m),by positivity,?_⟩
  intro f _ n T G A B w h hbig hw hwR hc
  rcases le_or_gt (T*(B-A)) w with hsmall|hlarge
  · refine ⟨fun _ => 0,measurable_const,fun _ => le_rfl,integrable_const _,?_,?_⟩
    · simp only [zero_pow (by decide : 2 ≠ 0),integral_zero]
      positivity
    exact ae_of_all _ fun _ _ _ _ _ _ hx hA hB _ _ => by
      rw [hx.longBins_empty hA hB h.time hsmall]
      simp
  have hab := sub_pos.mp (pos_of_mul_pos_right (hw.trans hlarge) h.time.le)
  have hlow := visitClock_lower h.cont hm h.lower h.start h.ordered h.stop
  have hhigh := visitClock_upper h.cont (fun t ht => hm.le.trans (h.lower t ht)) h.upper
    h.start h.ordered h.stop
  have hmass : visitClock f B - visitClock f A ≤ M*R/T := by
    refine hhigh.trans ?_
    rw [le_div_iff₀ h.time]
    nlinarith only [mul_le_mul_of_nonneg_left h.size hM'.le]
  have hcount : 1 ≤ (n:ℝ)*(visitClock f B - visitClock f A) := by
    refine (one_le_two.trans hc).trans (mul_le_mul_of_nonneg_left (le_trans ?_ hlow)
      (Nat.cast_nonneg _))
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' h.time).mpr hlarge.le) hm.le
  obtain ⟨d,J,hd,hsize,hwidth,hJ,hf⟩ := visit_scales h.time hm hM hR hbig hw hwR hc
  have hclock := (visitClock_strict h.cont h.pos h.lower
    ⟨h.start,h.ordered.trans h.stop⟩ ⟨h.start.trans h.ordered,h.stop⟩ hab).le
  obtain ⟨k,l,hk,hl,hcov⟩ := visit_root_pair hd measureReal_nonneg measureReal_le_one hclock
    (hmass.trans hsize)
  obtain ⟨u,hu,hu₀,hi,hu',h₁⟩ := hroot h hab (hmass.trans hbig) hcount hd hk hJ
  obtain ⟨v,hv,hv₀,hj,hv',h₂⟩ := hroot h hab (hmass.trans hbig) hcount hd hl hJ
  obtain ⟨hI,hbnd⟩ := visit_pair_moment K J hu hv hi hj hu' hv'
  refine ⟨_,?_,?_,hI,hbnd.trans ?_,?_⟩
  · fun_prop
  · intro z
    have := hu₀ z
    have := hv₀ z
    positivity
  · refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 3+24*K^2*H)).trans_eq ?_
    ring
  · filter_upwards [h₁,h₂] with z hz hz' S F x j q hx hA hB hq he
    exact (Nat.cast_le.mpr (hx.longBins_le_visits hA hB h.time hw)).trans
      (knotVisits_le_pair h.cont hm h.lower h.start h.stop h.time hw hwidth hcov
        (hz hx hA hB hq he) (hz' hx hA hB hq he))

end OracleCount.GridCone
