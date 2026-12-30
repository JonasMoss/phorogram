module
public import Patterns.WindowTail
public import Penalised.ClockLaw
public import Penalised.Fourth
import Mathlib.Tactic

/-! # A common small increment event for Brownian paths

See oracle/notes/split-patterns.md, section 7.1. A fixed window is
reduced to the unit Wiener law. On a mesh of N cells, use intervals
of twice the mesh width so every close pair shares a window.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open OracleCount.Penalised.Local
open scoped NNReal Topology

variable {ι : Type} {S : ι → Pattern} {l r L d : ℝ} {P : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem clock_measure (hB : IsBrownianReal B μ) (hl : 0 ≤ l) (hd : 0 < d)
    {E : Set Path} (he : MeasurableSet E) :
    μ.real (scaledPath B l d ⁻¹' E) = wiener.real E := by
  unfold Measure.real
  rw [← Measure.map_apply_of_aemeasurable (scaledPath_aemeasurable hB hl hd) he,
    scaledPath_map hB hl hd]

/-- One-sided convergence on the unit interval. -/
def UnitLower (S : ι → Pattern) (P : ℝ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ D : ℝ in atTop,
    wiener.real {W : Path | optimum S D W < P (log D)-ε} ≤ δ

theorem unit_to_pointwise [Finite ι] (hB : IsBrownianReal B μ)
    (h : UnitLower S P) : Pointwise S B μ P := by
  intro ε he δ hd
  obtain ⟨D,hD⟩ := eventually_atTop.1 (h ε he δ hd)
  refine ⟨D,?_⟩
  intro L l r _ hl hlr hlarge
  let A := {W : Path | optimum S (L*(r-l)) W < P (log (L*(r-l)))-ε}
  have hm : MeasurableSet A := measurableSet_lt
    ((local_measurable S (L*(r-l)) 0 1).comp
      (show Measurable (fun W : Path => (W : ℝ → ℝ)) from
        measurable_pi_iff.mpr fun _ => ContinuousMap.measurable_eval _)) measurable_const
  have hw := sub_pos.mpr hlr
  refine le_trans ?_ (hD _ hlarge)
  rw [← clock_measure hB hl hw hm]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
  filter_upwards [scaledPath_ae hB hl hw] with ω hω
  intro hlow
  have hsc (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      path B ω (l+(r-l)*x) - path B ω l = √(r-l) * scaledPath B l (r-l) ω x := by
    rw [hω x hx.1,mul_div_cancel₀ _ (sqrt_pos.mpr hw).ne']
    rfl
  change localOpt S L l r (path B ω) < _ at hlow
  rw [scale_opt S L hlr hsc,mul_comm (r-l)] at hlow
  exact lt_of_mul_lt_mul_right hlow hw.le

def fourth : ℝ := ∫ W, osc W ^ 4 ∂wiener

theorem fourth_pos : 0 ≤ fourth :=
  integral_nonneg fun _ => by positivity

private theorem osc_bound (W : Path) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |W x - W 0| ≤ osc W :=
  le_ciSup (f := fun t : Icc (0:ℝ) 1 => |W t - W 0|)
    (isCompact_range (by fun_prop)).bddAbove ⟨x,hx⟩

private theorem osc_measurable : Measurable osc := by
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_ciSup
    (f := fun (x : Icc (0:ℝ) 1) (W : Path) => |W x - W 0|)
    (fun W => (isCompact_range
      (show Continuous (fun x : Icc (0:ℝ) 1 => |W x - W 0|) by fun_prop)).bddAbove)
    fun _ => (by fun_prop : Continuous _).lowerSemicontinuous

def rough (B : ℝ≥0 → Ω → ℝ) (L l d : ℝ) : Set Ω :=
  {ω | ∃ x ∈ Icc l (l+d), ∃ y ∈ Icc l (l+d), 1/L < |path B ω x - path B ω y|}

theorem rough_prob (hB : IsBrownianReal B μ) (hl : 0 ≤ l) (hd : 0 < d) (hL : 0 < L) :
    μ.real (rough B L l d) ≤ fourth * (2*L)^4 * d^2 := by
  let a := 2 * L * √d
  have ha : 0 < a := by unfold a; positivity
  let A := {W : Path | (1/a)^4 ≤ osc W ^ 4}
  have hm : MeasurableSet A := measurableSet_le measurable_const (osc_measurable.pow_const 4)
  have hprob : wiener.real A ≤ fourth * (2*L)^4 * d^2 := by
    have hb := mul_meas_ge_le_integral_of_nonneg (ae_of_all wiener (fun W => by positivity))
      fourth_int ((1/a)^4)
    change (1/a)^4 * wiener.real A ≤ fourth at hb
    rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity : 0 < a^4)] at hb
    have he : a^4 = (2*L)^4 * d^2 := by
      rw [show a = 2 * L * √d from rfl,mul_pow,show (√d)^4 = d^2 by
        rw [show 4 = 2*2 from rfl,pow_mul,sq_sqrt hd.le]]
    rw [he] at hb
    linarith only [hb]
  rw [← clock_measure hB hl hd hm] at hprob
  refine le_trans ?_ hprob
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
  filter_upwards [scaledPath_ae hB hl hd] with ω hω
  rintro ⟨x,hx,y,hy,hxy⟩
  let W := scaledPath B l d ω
  have inc (z) (hz : z ∈ Icc l (l+d)) : |path B ω z-path B ω l| ≤ √d * osc W := by
    have ht : (z-l)/d ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hz.1) hd.le,(div_le_iff₀ hd).mpr (by linarith [hz.2])⟩
    have hh := osc_bound (scaledPath B l d ω) ht
    rw [hω _ ht.1,hω _ le_rfl,mul_div_cancel₀ _ hd.ne',add_sub_cancel,mul_zero,
      add_zero,sub_self,zero_div,sub_zero,abs_div,abs_of_pos (sqrt_pos.mpr hd)] at hh
    exact (div_le_iff₀' (sqrt_pos.mpr hd)).mp hh
  have hw : 1/L ≤ 2 * (√d * osc W) := by
    linarith only [hxy, abs_sub_le (path B ω x) (path B ω l) (path B ω y),
      inc x hx, (show |path B ω l-path B ω y| ≤ √d * osc W by rw [abs_sub_comm]; exact inc y hy)]
  apply pow_le_pow_left₀ (by positivity : 0 ≤ 1/a) _ 4
  rw [div_le_iff₀ ha]
  unfold a
  linarith only [(div_le_iff₀ hL).mp hw]

/-- All displacements of at most one mesh step. -/
def Calm (L N : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x-y| ≤ 1/N → |w x-w y| ≤ 1/L

theorem cell_index {N : ℕ} (hN : 0 < (N:ℝ)) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i ∈ Finset.range (N+1), (i:ℝ)/N ≤ x ∧ x ≤ (i:ℝ)/N + 1/N := by
  let i := ⌊x*N⌋₊
  have h : (i:ℝ) ≤ x*N := Nat.floor_le (mul_nonneg hx.1 hN.le)
  have hi : (i:ℝ) ≤ N := h.trans (mul_le_of_le_one_left hN.le hx.2)
  refine ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hi)),
    (div_le_iff₀ hN).mpr h,?_⟩
  rw [← add_div,le_div_iff₀ hN]
  exact (Nat.lt_floor_add_one _).le

theorem calm_prob (hB : IsBrownianReal B μ) (hL : 0 < L) {N : ℕ} (hN : 0 < (N:ℝ)) :
    μ.real {ω | ¬ Calm L N (path B ω)} ≤
      ((N:ℝ)+1) * (fourth * (2*L)^4 * (2/N)^2) := by
  let F := fun i : ℕ => rough B L (i/N : ℝ) (2/N)
  have sub : {ω | ¬ Calm L N (path B ω)} ⊆ ⋃ i ∈ Finset.range (N+1), F i := by
    intro ω hω
    change ¬ Calm _ _ _ at hω
    unfold Calm at hω
    push Not at hω
    obtain ⟨x,hx,y,hy,hxy,ho⟩ := hω
    obtain ⟨i,hi,ha,hb⟩ := cell_index hN
      (show min x y ∈ Icc (0:ℝ) 1 from ⟨le_min hx.1 hy.1,(min_le_left _ _).trans hx.2⟩)
    have hδ : 2/(N:ℝ) = 1/N + 1/N := by ring
    obtain ⟨h₁,h₂⟩ := abs_le.mp hxy
    refine mem_iUnion₂.mpr ⟨i,hi,x,⟨ha.trans (min_le_left _ _),?_⟩,
      y,⟨ha.trans (min_le_right _ _),?_⟩,ho⟩
    all_goals rcases min_le_iff.mp hb with h|h <;> linarith
  refine (measureReal_mono sub (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le _ F).trans ?_)
  have h := Finset.sum_le_sum (s := Finset.range (N+1)) fun i _ =>
    rough_prob hB (by positivity : 0 ≤ (i:ℝ)/N) (by positivity : 0 < (2:ℝ)/N) hL
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using h

#print axioms unit_to_pointwise
#print axioms calm_prob

end OracleCount.Patterns.Window
