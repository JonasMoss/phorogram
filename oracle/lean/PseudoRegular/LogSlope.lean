module

public import PseudoRegular.StageF
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Deriv

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

/-- Logarithmic approach to a finite ceiling. -/
def LogGap (F : ℝ → ℝ) (K c : ℝ) : Prop :=
  Tendsto (fun t => t / log t * (K - F t)) atTop (𝓝 c)

def binRate : ℝ := ((6:ℝ) ^ (1/3:ℝ))⁻¹

theorem binRate_pos : 0 < binRate := by unfold binRate; positivity

/-- The universal large-price assertion in the small-budget draft. -/
def LargePrice : Prop := LogGap priceU regularK (binRate/2)

variable {F : ℝ → ℝ} {K c a : ℝ}

theorem LogGap.dilate (h : LogGap F K c) (ha : 0 < a) :
    Tendsto (fun t => t / log t * (K - F (t*a))) atTop (𝓝 (c/a)) := by
  have hl := ((tendsto_const_nhds (x := log a)).div_atTop tendsto_log_atTop)
  have ht := ((show Tendsto (fun t => t/log t*(K-F t)) atTop (𝓝 c) from h).comp
    (tendsto_id.atTop_mul_const ha)).mul (hl.const_add 1)
  rw [add_zero,mul_one] at ht
  refine (ht.div_const a).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_id.atTop_mul_const ha).eventually (eventually_gt_atTop 1)] with t ht ht'
  have h1 := log_pos ht
  have h2 := log_pos (show 1 < t*a from ht')
  have h0 : 0 < t := by linarith
  simp only [Function.comp_apply,id_eq]
  field_simp
  rw [log_mul h0.ne' ha.ne']
  ring

theorem LogGap.secants (h : LogGap F K c) (ha : 0 < a) (ha1 : a ≠ 1) :
    Tendsto (fun t => (t/log t*(K-F t) - t/log t*(K-F (t*a))) / (a-1))
      atTop (𝓝 (c/a)) := by
  have he : (c-c/a)/(a-1) = c/a := by
    rw [div_eq_iff (sub_ne_zero.mpr ha1)]
    field_simp
  simpa only [he] using (Tendsto.sub h (h.dilate ha)).div_const (a-1)


def Supports (F : ℝ → ℝ) (t d : ℝ) : Prop :=
  ∀ u, 0 < u → F u ≤ F t + d*(u-t)

theorem supports_of_deriv (hf : ConcaveOn ℝ (Ici 0) F) {t d : ℝ} (ht : 0 < t)
    (hd : HasDerivAt F d t) : Supports F t d := by
  intro u hu
  rcases lt_trichotomy u t with h|rfl|h
  · have hs := hf.le_slope_of_hasDerivAt hu.le ht.le h hd
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith
  · simp
  · have hs := hf.slope_le_of_hasDerivAt ht.le hu.le h hd
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith

theorem Supports.compare {t d : ℝ} (h : Supports F t d) (ht : 1 < t) (ha : 0 < a) :
    t/log t*(K-F t) - t/log t*(K-F (t*a)) ≤ (t^2/log t*d)*(a-1) := by
  have ht0 : 0 < t := by linarith
  have hl := log_pos ht
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hl]
  linarith [mul_le_mul_of_nonneg_left (h (t*a) (by positivity)) ht0.le]

/-- A concave function with this gap has the same leading constant
for every choice of supporting slope, including at a corner. -/
theorem LogGap.slopes (h : LogGap F K c) {ι : Type*} {l : Filter ι} {t d : ι → ℝ}
    (ht : Tendsto t l atTop) (hd : ∀ᶠ i in l, Supports F (t i) (d i)) :
    Tendsto (fun i => (t i)^2/log (t i)*d i) l (𝓝 c) := by
  have hc : Tendsto (fun a : ℝ => c/a) (𝓝 1) (𝓝 c) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := c)).div
      (tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 1) (𝓝 1)) one_ne_zero
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · obtain ⟨a,ha,hay⟩ := ((show ∀ᶠ a in 𝓝[>] (1:ℝ), 1 < a from self_mem_nhdsWithin).and
      (hc.mono_left nhdsWithin_le_nhds |>.eventually_const_lt hy)).exists
    have ha1 : 1 < a := ha
    have ha0 := zero_lt_one.trans ha1
    filter_upwards [ht.eventually (eventually_gt_atTop 1),hd,
      ((h.secants ha0 ha1.ne').comp ht).eventually_const_lt hay] with i hi hs hlow
    exact hlow.trans_le ((div_le_iff₀ (sub_pos.mpr ha1)).mpr (hs.compare hi ha0))
  · obtain ⟨a,ha,ha0,hay⟩ := ((show ∀ᶠ a in 𝓝[<] (1:ℝ), a < 1 from self_mem_nhdsWithin).and
      ((show ∀ᶠ a in 𝓝[<] (1:ℝ), 0 < a from nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)).and
        (hc.mono_left nhdsWithin_le_nhds |>.eventually_lt_const hy))).exists
    have ha1 : a < 1 := ha
    have hap : 0 < a := ha0
    filter_upwards [ht.eventually (eventually_gt_atTop 1),hd,
      ((h.secants hap ha1.ne).comp ht).eventually_lt_const hay] with i hi hs hhigh
    exact lt_of_le_of_lt ((le_div_iff_of_neg (sub_neg.mpr ha1)).mpr (hs.compare hi hap)) hhigh

end OracleCount.PseudoRegular
