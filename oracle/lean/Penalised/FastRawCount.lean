module
public import Penalised.FastRawWeight
import Mathlib.Tactic

/-! Compare the probability of a collapsed cut with raw endpoint counts.
Every witnessed cut supplies an endpoint even on a failed tile.
Only the converse needs isolation and spacing. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawCount
open Real MeasureTheory Set EventRaw RawWeight Classical

variable {n : ℕ} {X : Fin n → ℝ} {fit : (Fin n → ℝ) → Bins}
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    {d y h a M w : ℝ} {I : Set ℝ} {v : ℝ → ℝ} {mark : Bool}

theorem event_null (hf : EventMeas.Observable fit μ) (hI : MeasurableSet I)
    (d : ℝ) (mark : Bool) (y h : ℝ) : NullMeasurableSet (event fit d mark y h I) μ := by
  cases mark
  · exact EventMeas.cuts_null hf d y h hI
  exact EventMeas.marks_null hf d y h hI

theorem witness (hp : FreePartition (fit X)) (hh : 0 < h)
    (he : X ∈ event fit d mark y h I) :
    (bins (fit X) d mark y h I).Nonempty := by
  have ht (t : ℝ) : (y+h*t-y)/h = t := by rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hh.ne']
  cases mark
  · obtain ⟨t,hm,l,u,r,hc⟩ := he
    refine ⟨(l,y+h*t),Finset.mem_filter.mpr ⟨hc.1,⟨hc.2.2.1,?_⟩,?_⟩⟩
    · obtain ⟨_,h₁,h₂⟩ := hc.ordered hp
      exact (h₁.trans_lt h₂).trans_le (hp.proper _ hc.2.1).2.2
    simpa only [point,Bool.false_eq_true,ite_false,ht] using hm
  obtain ⟨t,hm,l,u,r,hc,hu⟩ := he
  exact ⟨(y+h*t,u),Finset.mem_filter.mpr ⟨(hc.short hu).1,(hc.short hu).2,by
    simpa only [point,ite_true,ht] using hm⟩⟩
theorem under (hp : FreePartition (fit X)) (hh : 0 < h)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ v x) (ha : ∀ t, (t-y)/h ∈ I → a ≤ v t) :
    (event fit d mark y h I).indicator (fun _ => a) X ≤ part mark d v y h I (fit X) := by
  have hn : ∀ e ∈ bins (fit X) d mark y h I, 0 ≤ v (point mark e) :=
    fun _ he => hpos _ (point_mem hp (Finset.mem_filter.mp he).1 mark)
  by_cases he : X ∈ event fit d mark y h I
  · rw [indicator_of_mem he]
    obtain ⟨e,hm⟩ := witness hp hh he
    exact (ha _ (Finset.mem_filter.mp hm).2.2).trans (Finset.single_le_sum hn hm)
  rw [indicator_of_notMem he]
  exact Finset.sum_nonneg hn

theorem upper (hc : ((bins (fit X) d mark y h I).card:ℝ) =
      (event fit d mark y h I).indicator (fun _ => (1:ℝ)) X)
    (ha : ∀ t, (t-y)/h ∈ I → v t ≤ a) :
    part mark d v y h I (fit X) ≤ (event fit d mark y h I).indicator (fun _ => a) X := by
  calc
    _ ≤ ∑ _ ∈ bins (fit X) d mark y h I, a :=
      Finset.sum_le_sum fun _ he => ha _ (Finset.mem_filter.mp he).2.2
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,hc]; simp [indicator,ite_mul]
theorem prob_le (hf : EventMeas.Observable fit μ) (hv : ∀ᵐ X ∂μ, Valid w (fit X))
    (hw : 0 < w) (hh : 0 < h) (hg : Measurable v)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ M) (hI : MeasurableSet I)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ v x) (ha : ∀ t, (t-y)/h ∈ I → a ≤ v t)
    (mark : Bool) (d : ℝ) :
    a * μ.real (event fit d mark y h I) ≤ ∫ X, part mark d v y h I (fit X) ∂μ := by
  have he := event_null hf hI d mark y h
  have ht := (integrable_const a).indicator₀ he
  have hi := part_int (RawMeas.single hf) hv hw hg hb hI mark d y h
  have hu := integral_mono_ae ht hi (hv.mono fun _ hx => under hx.1 hh hpos ha)
  rwa [integral_indicator₀ he,setIntegral_const,smul_eq_mul,mul_comm] at hu

end OracleCount.Penalised.Extreme.Fast.RawCount
