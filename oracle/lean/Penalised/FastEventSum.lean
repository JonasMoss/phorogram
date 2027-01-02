module
public import Penalised.FastEventTile
import Mathlib.Tactic

/-! Charge local tolerance failures in the two selection inequalities
only once across disjoint physical tiles. No independence is used. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EventSum
open Real Set Filter Topology MeasureTheory Function EventMeas

variable {ι : Type*} {n : ℕ} {fit : (Fin n → ℝ) → Bins} {μ : Measure (Fin n → ℝ)}
  {s : Finset ι} {X : Fin n → ℝ} {y : ι → ℝ} {w d h τ α δ ε z : ℝ}

theorem count (hfit : NearMax w ε (criterion α z X) (fit X)) (hh : 0 < h)
    (hdis : Pairwise (Disjoint on fun i => Ioo (y i) (y i+h*τ)))
    (he : ∀ i ∈ s, X ∈ failure fit d (y i) h (Ioo 0 τ) w δ α z) :
    (s.card:ℝ)*δ ≤ 2*ε := by
  choose! t ht hl using he
  choose! l u r hc hn using hl
  let p := fun i => y i+h*t i
  have hp (i : ι) (hi : i ∈ s) : p i ∈ Ioo (y i) (y i+h*τ) :=
    ⟨lt_add_of_pos_right _ (mul_pos hh (ht i hi).1),
      add_lt_add_right (mul_lt_mul_of_pos_left (ht i hi).2 hh) _⟩
  have hinj : InjOn p (s : Set ι) := by
    intro i hi j hj heq
    by_contra hne
    exact disjoint_left.mp (hdis hne) (hp i hi) (heq.symm ▸ hp j hj)
  exact ShapeCore.count_failures hfit hc hinj hn

theorem sum_prob [IsProbabilityMeasure μ] (hf : Observable fit μ)
    (hfit : ∀ᵐ X ∂μ, NearMax w ε (criterion α z X) (fit X))
    (hh : 0 < h) (hw : 0 < w) (hδ : 0 < δ)
    (hdis : Pairwise (Disjoint on fun i => Ioo (y i) (y i+h*τ)))
    (d : ℝ) (s : Finset ι) :
    ∑ i ∈ s, μ.real (failure fit d (y i) h (Ioo 0 τ) w δ α z) ≤ 2*ε/δ := by
  classical
  let E := fun i => failure fit d (y i) h (Ioo 0 τ) w δ α z
  let F := fun i => (E i).indicator (fun _ => (1:ℝ))
  have he (i) : NullMeasurableSet (E i) μ :=
    failure_null hf d (y i) h measurableSet_Ioo hw δ α z
  have hi (i) (_ : i ∈ s) : Integrable (F i) μ := (integrable_const _).indicator₀ (he i)
  have heq (i) : ∫ X, F i X ∂μ = μ.real (E i) := by
    rw [show F i = (E i).indicator (fun _ => (1:ℝ)) from rfl,integral_indicator₀ (he i)]
    simp
  have hb : ∀ᵐ X ∂μ, ∑ i ∈ s, F i X ≤ 2*ε/δ := by
    filter_upwards [hfit] with X hX
    let t := s.filter fun i => X ∈ E i
    have ha := count (s := t) (δ := δ) (d := d) hX hh hdis
      (fun _ hi => (Finset.mem_filter.mp hi).2)
    have hcard : ∑ i ∈ s, F i X = (t.card:ℝ) := by
      rw [← Finset.sum_boole]
      simp only [F,indicator]
    rw [hcard,le_div_iff₀ hδ]
    exact ha
  have h := integral_mono_ae (integrable_finsetSum s hi) (integrable_const _) hb
  rw [integral_finsetSum s hi] at h
  simpa only [heq,integral_const,probReal_univ,one_smul,E] using h

open EventApply ScanBlocks

/-- Finite sums of the probabilities in both directions. Cells in
different tiles need not line up. The local tolerance is expressed in
the original units and is the same on the whole family. -/
theorem aggregate [IsProbabilityMeasure μ] {L x γ a₁ a₂ D : ℝ} {κ : Type}
    {o : ι → κ → ℝ} (hf : Observable fit μ)
    (hfit : ∀ᵐ X ∂μ, NearMax w 1 (criterion α (ScanBlocks.threshold L x 0) X) (fit X))
    (hh : 0 < h) (hw : 0 < w) (hδ : 0 < δ)
    (hdis : Pairwise (Disjoint on fun i => Ioo (y i) (y i+h*τ)))
    (hbound : ∀ i ∈ s, EventTile.Bounds μ fit w (y i) h τ L x α δ γ a₁ a₂ D (o i)) :
    let M := fun i I => μ.real (marks fit (h/L^6) (y i) h I)
    let N := fun i I => μ.real (cuts fit (h/L^6) (y i) h I)
    let bad := (s.card:ℝ)*(D/L^6)
    let T := Ioo 0 τ
    let S := fun i => interior L (o i)
    (∑ i ∈ s, M i (S i)) ≤ a₂ * rare (x-γ) / EventApply.shift L *
      ((∑ i ∈ s, N i T) + bad) + 2/δ + bad ∧
    a₁ * rare (x+γ) * EventApply.shift L *
      ((∑ i ∈ s, N i (S i)) - bad) - 2/δ - bad ≤ ∑ i ∈ s, M i T := by
  intro M N bad T S
  have hb := sum_prob hf hfit hh hw hδ hdis (h/L^6) s
  rw [mul_one] at hb
  have hu := Finset.sum_le_sum (s := s) (fun i hi => (hbound i hi).1)
  have hl := Finset.sum_le_sum (s := s) (fun i hi => (hbound i hi).2)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at hu hl
  constructor
  · exact hu.trans (add_le_add_left (add_le_add_right hb _) _)
  · exact le_trans (sub_le_sub (sub_le_sub le_rfl hb) le_rfl) hl

end OracleCount.Penalised.Extreme.Fast.EventSum
