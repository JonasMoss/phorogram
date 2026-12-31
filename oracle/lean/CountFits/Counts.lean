module
public import CountFits.Kernel
public import NearZero.Cells
public import SharpRisk.Pooled
import Mathlib.Tactic

/-! Everything that the rule uses depends on the sample through the counts in the cells. -/
open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.CountFits
open GeneralPilot SharpRisk

variable {n G J : ℕ} {X Y : Fin n → ℝ} {g : ℝ → ℝ} {B : Bins}

/-- The numbers of observations in the cells [i/G,(i+1)/G). -/
def counts (G : ℕ) (X : Fin n → ℝ) (i : Fin G) : ℕ :=
  (Finset.univ.filter fun k => X k ∈ Ico ((i:ℝ)/G) (((i:ℝ)+1)/G)).card

theorem counts_measurable (G : ℕ) : Measurable fun X : Fin n → ℝ => counts G X := by
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [counts,Finset.card_filter]
  exact Finset.measurable_sum _ fun k _ =>
    Measurable.ite (measurableSet_Ico.preimage (measurable_pi_apply k)) measurable_const measurable_const

theorem tag_card (hG : 0 < G) (h : counts G X = counts G Y) (c : ℕ) :
    (Finset.univ.filter fun k => tag G (X k) = c).card = (Finset.univ.filter fun k => tag G (Y k) = c).card := by
  have key (c) (hc : c < G) : (Finset.univ.filter fun k => tag G (X k) = c).card =
      (Finset.univ.filter fun k => tag G (Y k) = c).card := by
    have := congrFun h ⟨c,hc⟩
    simpa only [counts,← tag_iff hG hc] using this
  have tot (Z : Fin n → ℝ) : (n:ℕ) = ∑ c ∈ Finset.range (G+1), (Finset.univ.filter fun k => tag G (Z k) = c).card := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n))) (f := fun k => tag G (Z k))
      (t := Finset.range (G+1)) fun k _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (tag_le G _)))
    simpa using this
  rcases lt_trichotomy c G with hc|rfl|hc
  · exact key c hc
  · have h1 := tot X
    have h2 := tot Y
    rw [Finset.sum_range_succ] at h1 h2
    rw [Finset.sum_congr rfl fun d hd => key d (Finset.mem_range.mp hd)] at h1
    omega
  · have e (Z : Fin n → ℝ) : (Finset.univ.filter fun k => tag G (Z k) = c) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ => ((tag_le G (Z k)).trans_lt hc).ne
    rw [e,e]

/-- Samples with the same counts have the same cells up to their order. -/
theorem same_tags (hG : 0 < G) (h : counts G X = counts G Y) :
    ∃ σ : Fin n ≃ Fin n, ∀ k, tag G (Y (σ k)) = tag G (X k) := by
  have e (c : ℕ) : {k // tag G (X k) = c} ≃ {k // tag G (Y k) = c} := by
    refine Fintype.equivOfCardEq ?_
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact tag_card hG h c
  exact ⟨Equiv.ofFiberEquiv e,fun k => Equiv.ofFiberEquiv_map e k⟩

theorem pilot_counts (hG : 0 < G) (h : counts G X = counts G Y) :
    linPilot (avgKernel J G) X = linPilot (avgKernel J G) Y := by
  obtain ⟨σ,hσ⟩ := same_tags hG h
  funext x
  unfold linPilot
  congr 1
  rw [← Equiv.sum_comp σ fun k => avgKernel J G x (Y k)]
  exact Finset.sum_congr rfl fun k _ => by simp only [avgKernel,hσ]

theorem score_counts (hG : 0 < G) (h : counts G X = counts G Y) :
    cvScore (avgKernel J G) X = cvScore (avgKernel J G) Y := by
  unfold cvScore
  rw [pilot_counts hG h]
  obtain ⟨σ,hσ⟩ := same_tags hG h
  congr 2
  refine Finset.sum_equiv (σ.prodCongr σ) (fun p => ?_) fun p _ => ?_
  · simp
  · simp only [avgKernel,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,hσ]

theorem mass_counts (hG : 0 < G) (h : counts G X = counts G Y) {l r : ℝ} (hl : OnGrid G l) (hr : OnGrid G r)
    (hlr : l ≤ r) : sampleMass X l r = sampleMass Y l r := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  obtain ⟨a,-,rfl⟩ := hl
  obtain ⟨b,hb,rfl⟩ := hr
  have hab : a ≤ b := by exact_mod_cast (div_le_div_iff_of_pos_right hG').mp hlr
  have hw : (0:ℝ) < 1/G := by positivity
  have e (c : ℕ) : (c:ℝ)/G = c*(1/G) := by ring
  rw [e,e,NearZero.mass_cells hw hab,NearZero.mass_cells hw hab]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := congrFun h ⟨j,(Finset.mem_Ico.mp hj).2.trans_le hb⟩
  rw [sampleMass_card,sampleMass_card]
  simp only [counts] at this
  simp only [mul_one_div,Nat.cast_add,Nat.cast_one]
  congr 2

theorem histogram_counts (hG : 0 < G) (h : counts G X = counts G Y) (hB : PartitionOn (OnGrid G) B) :
    histogram X B = histogram Y B := by
  funext x
  refine Finset.sum_congr rfl fun e he => ?_
  rw [sampleHeight,sampleHeight,mass_counts hG h (hB.knots e he).1 (hB.knots e he).2 (hB.proper e he).2.1.le]

theorem gridFit_counts (hG : 0 < G) (h : counts G X = counts G Y) (hB : GridFit g Y G B) : GridFit g X G B := by
  have e {C} (hC : PartitionOn (OnGrid G) C) : histLoss g X C = histLoss g Y C := by
    unfold histLoss; rw [histogram_counts hG h hC]
  exact ⟨hB.1,fun C hC => by rw [e hB.1,e hC]; exact hB.2 C hC⟩

/-- One sample with given counts. -/
def sampleOf (n G : ℕ) (c : Fin G → ℕ) : Fin n → ℝ := Function.invFun (counts G) c

theorem counts_sampleOf (X : Fin n → ℝ) : counts G (sampleOf n G (counts G X)) = counts G X :=
  Function.invFun_eq ⟨X,rfl⟩

theorem countable_counts {β : Type*} (F : (Fin G → ℕ) → β) (b : β) :
    MeasurableSet {X : Fin n → ℝ | F (counts G X) = b} :=
  counts_measurable G (MeasurableSet.of_discrete (s := {c | F c = b}))

end OracleCount.CountFits
