module

public import RegularSecond.Spline.Bessel

/-! # The slope against the oscillating factor

v is a slope with modulus $(Ct)^{1/2}$ and energy A. `wave` is
$R(m)=\int v(v-v_J)\mathsf b(mt)dt$. It is $O(m^{-1/2}+\sqrt J/m+1/J)$ for all m, and much smaller
except for few m. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot (unitVol)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {u v w : ℝ → ℝ} {A C : ℝ} {m j J K : ℕ}

theorem slope_memLp (h : SlopeL2 v A) : MemLp v 2 unitVol := h.sq.restrict _
theorem slope_energy (h : SlopeL2 v A) : ∫ x, v x ^ 2 ∂unitVol = A := h.energy

theorem slope_var (h : Slope v A C) (hm : 0 < m) : ∫ x, (v x - av m v x) ^ 2 ∂unitVol ≤ C / m := by
  have hi : MemLp (fun x => v x - av m v x) 2 unitVol :=
    (slope_memLp h.toSlopeL2).sub (av_memLp hm v)
  rw [← sum_ucell hm (sq_int hi)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h.variation hm)
  exact cell_congr fun x hx => by rw [av_cell hm hx]

/-- Three factors, the last bounded by 1. -/
theorem cs3 (hu : MemLp u 2 unitVol) (hw : MemLp w 2 unitVol) (m : ℕ) :
    |∫ x, u x * w x * wav (m * x) ∂unitVol| ≤ √(∫ x, u x ^ 2 ∂unitVol) * √(∫ x, w x ^ 2 ∂unitVol) := by
  have h1 := mul_bdd_memLp hw (measurable_wav_mul m) fun x => wav_abs _
  simp only [mul_assoc]
  exact (cs hu h1).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (int_mul_bdd_sq_le hw (measurable_wav_mul m) fun x => wav_abs _)) (sqrt_nonneg _))

theorem int3 (hu : MemLp u 2 unitVol) (hw : MemLp w 2 unitVol) (m : ℕ) :
    Integrable (fun x => u x * w x * wav (m * x)) unitVol := by
  have h1 := mul_bdd_memLp hw (measurable_wav_mul m) fun x => wav_abs _
  have : Integrable (fun x => u x * (w x * wav (m * x))) unitVol := hu.integrable_mul h1
  simpa only [mul_assoc] using this

theorem wav_memLp (m : ℕ) : MemLp (fun x => wav (m * x)) 2 unitVol :=
  MemLp.of_bound (measurable_wav_mul m).aestronglyMeasurable 1
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact wav_abs _)

theorem rise_wav (hm : 0 < m) (J j : ℕ) : |rise (fun x => wav (m * x)) J j| ≤ 1 / m := by
  have : (j:ℝ) / J ≤ (j + 1) / J := by gcongr; linarith
  rw [rise, ucell_eq, ← intervalIntegral.integral_of_le this]
  exact wav_interval hm _ _

theorem step_wav (hm : 0 < m) (hJ : 0 < J) (s : ℕ → ℝ) :
    |∫ x, s (meshTag J x) * wav (m * x) ∂unitVol| ≤ 1 / m * ∑ j ∈ Finset.range J, |s j| := by
  rw [int_tag_mul hJ s (wav_memLp m), Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (rise_wav hm J j) (abs_nonneg _)

/-- A step function on the cells of the spline. -/
theorem wave_step (h : Slope v A C) (hm : 0 < m) (hJ : 0 < J) (δ : ℕ → ℝ) :
    |∫ x, v x * δ (meshTag J x) * wav (m * x) ∂unitVol| ≤
      (√(C / J) + J / m * √A) * √(∫ x, δ (meshTag J x) ^ 2 ∂unitVol) := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hv := slope_memLp h.toSlopeL2
  have hd := tag_memLp hJ δ
  have hr : MemLp (fun x => v x - av J v x) 2 unitVol := hv.sub (av_memLp hJ v)
  have e : ∫ x, v x * δ (meshTag J x) * wav (m * x) ∂unitVol =
      (∫ x, (v x - av J v x) * δ (meshTag J x) * wav (m * x) ∂unitVol) +
        ∫ x, (J * rise v J (meshTag J x) * δ (meshTag J x)) * wav (m * x) ∂unitVol := by
    have := integral_add (int3 hr hd m) (int3 (av_memLp hJ v) hd m)
    refine Eq.trans ?_ this
    congr 1; ext x; ring
  have h1 := (cs3 hr hd m).trans
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (slope_var h hJ)) (sqrt_nonneg _))
  have h2 := step_wav hm hJ fun j => J * rise v J j * δ j
  have e1 : ∫ x, δ (meshTag J x) ^ 2 ∂unitVol = (∑ j ∈ Finset.range J, δ j ^ 2) / J :=
    int_tag hJ fun j => δ j ^ 2
  have e2 : (∑ j ∈ Finset.range J, (J * rise v J j) ^ 2) / J ≤ A := by
    rw [← slope_energy h.toSlopeL2, ← int_tag hJ fun j => (J * rise v J j) ^ 2]
    exact av_sq_le hJ hv
  have h3 : ∑ j ∈ Finset.range J, |J * rise v J j * δ j| ≤
      J * (√A * √(∫ x, δ (meshTag J x) ^ 2 ∂unitVol)) := by
    simp only [abs_mul (_ * _)]
    have := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range J) (fun j => |J * rise v J j|) fun j => |δ j|
    simp only [sq_abs] at this
    refine this.trans ?_
    rw [e1]
    rw [div_le_iff₀ hJ'] at e2
    have e3 : √(J:ℝ) * √J = J := mul_self_sqrt hJ'.le
    rw [sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have : √(∑ j ∈ Finset.range J, (J * rise v J j) ^ 2) ≤ √A * √J := by
      rw [← sqrt_mul h.energy_nonneg]; exact sqrt_le_sqrt e2
    calc _ ≤ √A * √J * √(∑ j ∈ Finset.range J, δ j ^ 2) := by gcongr
      _ = _ := by
        have : √(J:ℝ) ≠ 0 := (sqrt_pos.mpr hJ').ne'
        field_simp
        rw [sq_sqrt hJ'.le]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add h1 (h2.trans ?_)
  calc _ ≤ 1 / (m:ℝ) * (J * (√A * √(∫ x, δ (meshTag J x) ^ 2 ∂unitVol))) := by gcongr
    _ = _ := by ring

/-- $R(m)$ -/
def wave (v : ℝ → ℝ) (J m : ℕ) : ℝ := ∫ x, v x * (v x - av J v x) * wav (m * x) ∂unitVol

theorem wav_cell_zero (hm : 0 < m) (j : ℕ) : rise (fun x => wav (m * x)) m j = 0 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have : (j:ℝ) / m ≤ (j + 1) / m := by gcongr; linarith
  rw [rise, ucell_eq, ← intervalIntegral.integral_of_le this,
    intervalIntegral.integral_comp_mul_left wav hm'.ne', mul_div_cancel₀ _ hm'.ne',
    mul_div_cancel₀ _ hm'.ne', wav_periodic.intervalIntegral_add_eq (j:ℝ) 0, zero_add, wav_mean,
    smul_zero]

theorem sq_wave_own (h : Slope v A C) (hm : 0 < m) :
    |∫ x, v x * v x * wav (m * x) ∂unitVol| ≤ √(C / m) * (2 * √A) := by
  have hv := slope_memLp h.toSlopeL2
  have ha := av_memLp hm v
  have hr : MemLp (fun x => v x - av m v x) 2 unitVol := hv.sub ha
  have hs : MemLp (fun x => v x + av m v x) 2 unitVol := hv.add ha
  have e0 : ∫ x, av m v x * av m v x * wav (m * x) ∂unitVol = 0 := by
    have := int_tag_mul hm (fun j => m * rise v m j * (m * rise v m j)) (wav_memLp m)
    refine this.trans (Finset.sum_eq_zero fun j _ => ?_)
    rw [wav_cell_zero hm, mul_zero]
  have e : ∫ x, v x * v x * wav (m * x) ∂unitVol =
      ∫ x, (v x - av m v x) * (v x + av m v x) * wav (m * x) ∂unitVol := by
    have := integral_add (int3 hr hs m) (int3 ha ha m)
    rw [e0, add_zero] at this
    rw [← this]; congr 1; ext x; ring
  rw [e]
  refine (cs3 hr hs m).trans ?_
  gcongr
  · exact slope_var h hm
  · refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt h.energy_nonneg]
    have h1 := av_sq_le hm hv
    rw [slope_energy h.toSlopeL2] at h1
    calc _ ≤ ∫ x, (2 * v x ^ 2 + 2 * av m v x ^ 2) ∂unitVol := by
          refine integral_mono (sq_int hs) (((sq_int hv).const_mul 2).add ((sq_int ha).const_mul 2))
            fun x => ?_
          dsimp only; nlinarith [sq_nonneg (v x - av m v x)]
      _ ≤ _ := by
          rw [integral_add ((sq_int hv).const_mul 2) ((sq_int ha).const_mul 2), integral_const_mul,
            integral_const_mul, slope_energy h.toSlopeL2]
          linarith

/-- Partial integrals of the oscillating factor over the cells. -/
theorem sum_rise_wav (hm : 0 < m) (J k : ℕ) :
    |∑ j ∈ Finset.range k, rise (fun x => wav (m * x)) J j| ≤ 1 / m := by
  have hc (j : ℕ) : (j:ℝ) / J ≤ ((j + 1 : ℕ):ℝ) / J := by gcongr; simp
  have hi (a b : ℝ) : IntervalIntegrable (fun x => wav (m * x)) volume a b :=
    intervalIntegrable_const (c := (1:ℝ)) |>.mono_fun (measurable_wav_mul m).aestronglyMeasurable
      (.of_forall fun t => by simpa [Real.norm_eq_abs] using wav_abs (m * t))
  have := intervalIntegral.sum_integral_adjacent_intervals (f := fun x => wav (m * x)) (μ := volume)
    (a := fun j : ℕ => (j:ℝ) / J) (n := k) fun j _ => hi _ _
  have e : ∑ j ∈ Finset.range k, rise (fun x => wav (m * x)) J j =
      ∑ j ∈ Finset.range k, ∫ x in ((j:ℝ) / J)..(((j + 1 : ℕ):ℝ) / J), wav (m * x) :=
    Finset.sum_congr rfl fun j _ => by
      rw [intervalIntegral.integral_of_le (hc j), rise, ucell_eq]; push_cast; rfl
  rw [e, this]
  exact wav_interval hm _ _

end OracleCount.RegularSecond.Spline
