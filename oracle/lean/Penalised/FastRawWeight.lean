module
public import Penalised.FastRawMeas
public import Penalised.FastEventRaw
public import Penalised.FastEventPhase
import Mathlib.Tactic

/-! Raw weighted counts. The origin of the tile lattice varies, while the
partition stays fixed. The identity uses all bins and all grid indices
needed for locations in the unit interval. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawWeight
open MeasureTheory Set Real Function EventRaw EventPhase Classical

def weight (mark : Bool) (d : ℝ) (v : ℝ → ℝ) (e : ℝ × ℝ) :=
  if keep mark d e then v (point mark e) else 0

def total (mark : Bool) (d : ℝ) (v : ℝ → ℝ) (D : Bins) :=
  ∑ e ∈ D, weight mark d v e

def part (mark : Bool) (d : ℝ) (v : ℝ → ℝ) (y h : ℝ) (I : Set ℝ) (D : Bins) :=
  ∑ e ∈ bins D d mark y h I, v (point mark e)

def thin (mark : Bool) (d : ℝ) (v : ℝ → ℝ) (h τ : ℝ) (I : Set ℝ) (s : ℝ) (D : Bins) :=
  ∑ e ∈ D, (phases h τ I (point mark e)).indicator (fun _ => weight mark d v e) s

variable {D : Bins} {h τ y d s M : ℝ} {m : ℤ} {I : Set ℝ} {v : ℝ → ℝ} {mark : Bool}

theorem point_mem (hp : FreePartition D) {e : ℝ × ℝ} (he : e ∈ D) (mark : Bool) :
    point mark e ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hl,hm,hr⟩ := hp.proper _ he
  cases mark
  · exact ⟨hl.trans hm.le,hr⟩
  exact ⟨hl,hm.le.trans hr⟩

theorem point_meas (mark : Bool) : Measurable (point mark) := by
  cases mark
  · exact measurable_snd
  exact measurable_fst

theorem keep_meas (mark : Bool) (d : ℝ) : MeasurableSet {e | keep mark d e} := by
  cases mark
  · exact (measurableSet_lt measurable_const (measurable_snd.sub measurable_fst)).inter
      (measurableSet_lt measurable_snd measurable_const)
  exact measurableSet_le (measurable_snd.sub measurable_fst) measurable_const

theorem weight_meas (mark : Bool) (d : ℝ) (hv : Measurable v) :
    Measurable (weight mark d v) :=
  Measurable.ite (keep_meas mark d) (hv.comp (point_meas mark)) measurable_const

theorem bound (hp : FreePartition D) {e : ℝ × ℝ} (he : e ∈ D)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, |v t| ≤ M) (mark : Bool) (d : ℝ) :
    |weight mark d v e| ≤ M := by
  have hb := hv _ (point_mem hp he mark)
  unfold weight
  split
  · exact hb
  rw [abs_zero]
  exact (abs_nonneg _).trans hb

theorem part_eq (mark : Bool) (d : ℝ) (v : ℝ → ℝ) (y h : ℝ) (I : Set ℝ) (D : Bins) :
    part mark d v y h I D =
      ∑ e ∈ D, I.indicator (fun _ => weight mark d v e) ((point mark e-y)/h) := by
  rw [part,bins,Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hk : keep mark d e <;> simp [indicator,weight,hk]

theorem part_one (mark : Bool) (d y h : ℝ) (I : Set ℝ) (D : Bins) :
    part mark d (fun _ => 1) y h I D = ((bins D d mark y h I).card:ℝ) := by
  simp [part]

theorem sum_part (hp : FreePartition D) (hh : 0 < h) (ht : 0 < τ)
    (hI : I ⊆ Ioo 0 τ) (hm : 1 ≤ (m:ℝ)*h*τ) (hs : s ∈ Ico 0 (h*τ))
    (mark : Bool) (d : ℝ) (v : ℝ → ℝ) :
    ∑ k ∈ Finset.Icc (-1) m, part mark d v (origin h τ s k) h I D =
      thin mark d v h τ I s D := by
  simp_rw [part_eq]
  rw [Finset.sum_comm,thin]
  refine Finset.sum_congr rfl fun e he => ?_
  have hu := sum_eq (x := point mark e) (s := s) (J := Finset.Icc (-1) m)
    hh ht hI fun _ hi => index_mem hh ht hI hm (point_mem hp he mark) hs hi
  have hf (A : Set ℝ) (a : ℝ) : A.indicator (fun _ => weight mark d v e) a =
      A.indicator (1 : ℝ → ℝ) a * weight mark d v e := by
    simp [indicator,ite_mul]
  simp_rw [hf]
  rw [← Finset.sum_mul,hu]

theorem phase_average (hh : 0 < h) (ht : 0 < τ) (hmeas : MeasurableSet I)
    (hI : I ⊆ Ioo 0 τ) (mark : Bool) (d : ℝ) (v : ℝ → ℝ) (D : Bins) :
    (∫ s in Ico 0 (h*τ), thin mark d v h τ I s D) =
      h * volume.real I * total mark d v D := by
  unfold thin total
  rw [integral_finsetSum,Finset.mul_sum]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_indicator_const _ (phases_meas hmeas _ _ _),phase_mass hh ht hmeas hI,
      smul_eq_mul]
  intro e _
  exact (integrable_const _).indicator (phases_meas hmeas _ _ _)


section Integrals
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {fit : Ω → Bins} {w : ℝ}
    (hf : RawMeas.Graph fit μ) (hv : ∀ᵐ X ∂μ, Valid w (fit X)) (hw : 0 < w)
    (hg : Measurable v) (hb : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ M)

include hf hv hw hg hb

theorem total_int (mark : Bool) (d : ℝ) :
    Integrable (fun X => total mark d v (fit X)) μ := by
  refine RawMeas.integrable (g := fun _ => weight mark d v) hf hv hw
    ((weight_meas mark d hg).comp measurable_snd) (M := M) ?_
  filter_upwards [hv] with X hX e he
  exact bound hX.1 he hb mark d

theorem part_int (hm : MeasurableSet I) (mark : Bool) (d y h : ℝ) :
    Integrable (fun X => part mark d v y h I (fit X)) μ := by
  simp_rw [part_eq]
  let g := fun (_ : Ω) (e : ℝ × ℝ) =>
    I.indicator (fun _ => weight mark d v e) ((point mark e-y)/h)
  refine RawMeas.integrable (g := g) hf hv hw ?_ (M := M) ?_
  · have hm' : MeasurableSet {q : Ω × ℝ × ℝ | (point mark q.2-y)/h ∈ I} :=
      ((((point_meas mark).comp measurable_snd).sub_const y).div_const h) hm
    exact Measurable.ite hm' ((weight_meas mark d hg).comp measurable_snd) measurable_const
  filter_upwards [hv] with X hX e he
  have ha := bound hX.1 he hb mark d
  unfold g indicator
  split
  · exact ha
  rw [abs_zero]
  exact (abs_nonneg _).trans ha
theorem thin_int (hm : MeasurableSet I) (mark : Bool) (d h τ : ℝ) :
    Integrable (uncurry fun s X => thin mark d v h τ I s (fit X))
      ((volume.restrict (Ico 0 (h*τ))).prod μ) := by
  let ν := volume.restrict (Ico 0 (h*τ))
  let g := fun (q : ℝ × Ω) (e : ℝ × ℝ) =>
    (phases h τ I (point mark e)).indicator (fun _ => weight mark d v e) q.1
  have hp : ∀ᵐ q ∂ν.prod μ, Valid w (fit q.2) := Measure.quasiMeasurePreserving_snd.ae hv
  refine RawMeas.integrable (g := g) (hf.snd ν) hp hw ?_ (M := M) ?_
  · have hm' := EventPhase.measurable (Ω := (ℝ × Ω) × ℝ × ℝ) hm
      ((point_meas mark).comp measurable_snd) measurable_fst.fst h τ
    exact Measurable.ite hm' ((weight_meas mark d hg).comp measurable_snd) measurable_const
  filter_upwards [hp] with q hq e he
  have ha := bound hq.1 he hb mark d
  unfold g indicator
  split
  · exact ha
  rw [abs_zero]
  exact (abs_nonneg _).trans ha

/-- Average the actual fitted partition. Endpoint contributions at each
fixed phase are ordinary expectations on the original sample space.
The weight may include the indicator of an arbitrary Borel piece. -/
theorem average (hh : 0 < h) (ht : 0 < τ) (hmeas : MeasurableSet I)
    (hI : I ⊆ Ioo 0 τ) (hm : 1 ≤ (m:ℝ)*h*τ) (mark : Bool) (d : ℝ) :
    (∫ s in Ico 0 (h*τ), ∑ k ∈ Finset.Icc (-1) m,
      ∫ X, part mark d v (origin h τ s k) h I (fit X) ∂μ) / (h*τ) =
      (volume.real I / τ) * ∫ X, total mark d v (fit X) ∂μ := by
  have hi := thin_int hf hv hw hg hb hmeas mark d h τ
  have he : (∫ s in Ico 0 (h*τ), ∑ k ∈ Finset.Icc (-1) m,
      ∫ X, part mark d v (origin h τ s k) h I (fit X) ∂μ) =
      ∫ s in Ico 0 (h*τ), ∫ X, thin mark d v h τ I s (fit X) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
    rw [← integral_finsetSum _ (fun k _ => part_int hf hv hw hg hb hmeas mark d
      (origin h τ s k) h)]
    apply integral_congr_ae
    filter_upwards [hv] with X hX
    exact sum_part hX.1 hh ht hI hm hs mark d v
  rw [he,integral_integral_swap hi]
  simp_rw [phase_average hh ht hmeas hI]
  rw [integral_const_mul]
  field_simp

end Integrals
end OracleCount.Penalised.Extreme.Fast.RawWeight
