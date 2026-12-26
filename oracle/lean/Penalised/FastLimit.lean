module
public import Penalised.FastScale
import Mathlib.Tactic

/-! Uniform normalized noise for the fast-width regime. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real Filter Topology MeasureTheory

variable {w L d : ℕ → ℝ} {a A M J : ℝ}

def error (a A M J L d v : ℝ) :=
  let t := threshold a A L v / L
  (t-1) + longPrice a A (14*log L)/L + (t*(M+J)/2)/d + M/L

theorem Scales.error_zero (h : Scales w L d) (ha : 0 < a) (A M J : ℝ) :
    Tendsto (fun n => error a A M J (L n) (d n) (mass a w n)) atTop (𝓝 0) := by
  have ht := threshold_ratio ha A h.gap_top (h.mass_ratio ha)
  have hg : Tendsto (fun n => longPrice a A (14*log (L n))/L n) atTop (𝓝 0) := by
    have hu := (log_ratio h.gap_top).const_mul (64*(4*A/a+2)*14)
    rw [mul_zero] at hu
    refine hu.congr ?_
    intro n
    unfold longPrice
    ring
  have hh := ((ht.mul_const (M+J)).div_const 2).div_atTop h.count_top
  have he := (((ht.sub_const 1).add hg).add hh).add
    ((tendsto_const_nhds (x := M)).div_atTop h.gap_top)
  simpa only [error,sub_self,add_zero] using he

def Controls (Q : Measure ℝ) {n : ℕ} (X : Fin n → ℝ) (w L d M J ε : ℝ) :=
  ∀ D, Valid w D → ∀ (z : ℝ × ℝ → ℝ),
    (∀ e ∈ D, 0 ≤ z e ∧ z e ≤ M) → AdjacentBound D z J → ∀ p : ℝ,
      noise Q X D z / (d*L) ≤
        Price.noiseCap p (total (longs D (splitAt d L)) z/d)
          (total (shorts D (splitAt d L)) z/d) + ε*(1+total D z/d)

private theorem normalize {Q : Measure ℝ} {n : ℕ} {X : Fin n → ℝ}
    {a A w L d v r : ℝ} (h : Ready a A w L d v)
    (ha : 0 < a) (hA : 0 < A) (hm : 0 ≤ M) (hj : 0 ≤ J) (hr : r ≤ d)
    (hall : ∀ D, Valid w D → ∀ z : ℝ × ℝ → ℝ,
      (∀ e ∈ D, 0 ≤ z e ∧ z e ≤ M) → AdjacentBound D z J →
      noise Q X D z ≤ threshold a A L v * min (total (shorts D (splitAt d L)) z)
        (total D z / 2) + threshold a A L v/2*(M+J) +
          longPrice a A (14*log L)*total (longs D (splitAt d L)) z + M*r) :
    Controls Q X w L d M J (error a A M J L d v) := by
  intro D hd z hz had p
  let S := total (shorts D (splitAt d L)) z
  let U := total (longs D (splitAt d L)) z
  let T := threshold a A L v
  let G := longPrice a A (14*log L)
  have hl : 0 < L := by linarith [h.large]
  have hd' := h.count
  have hT : L ≤ T := h.floor
  have hG : 0 ≤ G := by
    have hx : 0 < 14*log L := by linarith [h.log_min]
    unfold G longPrice
    positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun e he => (hz e (Finset.mem_filter.mp he).1).1
  have hU : 0 ≤ U := Finset.sum_nonneg fun e he => (hz e (Finset.mem_filter.mp he).1).1
  have heq : U+S = total D z := (add_comm U S).trans (split_total D _ z)
  have hbound : noise Q X D z ≤ T * min S ((U+S)/2) + (T/2*(M+J)+G*U+M*d) := by
    rw [heq]
    refine (hall D hd z hz had).trans ?_
    change T * min S (total D z/2) + T/2*(M+J) + G*U + M*r ≤ _
    linarith only [mul_le_mul_of_nonneg_left hr hm]
  refine (scaled_noise p hd' hl hT hbound).trans ?_
  rw [add_assoc,← heq]
  refine add_le_add le_rfl ?_
  have he : error a A M J L d v =
      (T/L-1) + G/L + (T/L*(M+J)/2)/d + M/L := rfl
  rw [he]
  have ht : 0 ≤ T/L-1 := sub_nonneg.mpr ((one_le_div hl).mpr hT)
  have ht' := hl.trans_le hT
  have h1 : 0 ≤ (T/L*(M+J)/2)/d := by positivity
  have h2 : 0 ≤ G/L := by positivity
  have h3 : 0 ≤ M/L := by positivity
  have hs : 0 ≤ S/d := by positivity
  have hu : 0 ≤ U/d := by positivity
  rw [show (T-L)/L = T/L-1 by field_simp,
    show (T/2*(M+J)+G*U+M*d)/(d*L) =
     T/L*(M+J)/2/d + G/L*(U/d) + M/L by field_simp, add_div U S]
  linarith only [ht,h2,mul_nonneg ht hu,mul_nonneg h2 hs,
    mul_nonneg h1 (add_nonneg hu hs),mul_nonneg h3 (add_nonneg hu hs)]

set_option maxHeartbeats 700000 in
theorem Scales.failure (h : Scales w L d) (ha : 0 < a) (hA : 0 < A)
    {f g : ℝ → ℝ} (hf : Dens f g) (hs : Slopes f a A) (hm : 0 ≤ M) (hj : 0 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (law (densLaw f) n).real {X | ¬ Controls (densLaw f) X (w n) (L n) (d n) M J
        (error a A M J (L n) (d n) (mass a w n))} ≤ C/L n := by
  have := hf.prob
  obtain ⟨C,hC,hall⟩ := simultaneous_noise ha hA
  refine ⟨C,hC,?_⟩
  filter_upwards [h.ready ha hA,eventually_ge_atTop 2] with n hn hn'
  obtain ⟨hr,hx⟩ := hn
  have hc : 0 ≤ tiltSize (L n) (mass a w n) := by unfold tiltSize; positivity
  obtain ⟨R,_,_,_,hp,hu⟩ := hall hf hn' hs hr.width hr.unit hr.grid hr.large hr.overhead
    hr.count hc hr.tilt hr.support hr.cover hr.window hr.singles hr.pairs hr.mass_min
    hr.admissible hr.rounding hr.log_min hx
  have hprob := hp 1 one_pos
  rw [one_mul,one_mul] at hprob
  refine le_trans ?_ hprob
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hu] with X hX hbad
  by_contra hnot
  exact hbad (normalize hr ha hA hm hj (le_of_not_ge hnot)
    (fun D hd z => hX D hd z M J hm hj))

/-- The original two growth hypotheses give a uniform vanishing error
and a vanishing outer probability of failure. -/
theorem Dense.uniform_noise (h : Dense w) (ha : 0 < a) (hA : 0 < A)
    {f g : ℝ → ℝ} (hf : Dens f g) (hs : Slopes f a A) (hm : 0 ≤ M) (hj : 0 ≤ J) :
    let L := gap w
    let d := countScale L
    let ε := fun n => error a A M J (L n) (d n) (mass a w n)
    Tendsto ε atTop (𝓝 0) ∧
    Tendsto (fun n => (law (densLaw f) n).real
      {X | ¬ Controls (densLaw f) X (w n) (L n) (d n) M J (ε n)}) atTop (𝓝 0) := by
  intro L d ε
  obtain ⟨C,_,hu⟩ := h.scales.failure ha hA hf hs hm hj
  exact ⟨h.scales.error_zero ha A M J,squeeze_zero'
    (Eventually.of_forall fun _ => measureReal_nonneg) hu
    (tendsto_const_nhds.div_atTop h.gap_top)⟩

end OracleCount.Penalised.Extreme.Fast
