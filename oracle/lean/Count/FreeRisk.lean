module

public import Count.FreeRange
public import Count.BlockFrequency
public import Count.Upper

/-! The limiting counts have matching orders even when the unrestricted
infimum is not attained. No selection of an optimizing partition is needed. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount

theorem free_counts_lower :
    ∃ c : ℝ, 0 < c ∧ WithHighProbability (fun n X =>
      c * (n:ℝ)^(2/3:ℝ) ≤ freeMinCount X ∧ freeMinCount X ≤ freeMaxCount X) := by
  obtain ⟨D,c,_,hc,h⟩ := occupied_lower
  refine ⟨c,hc,?_⟩
  intro δ hδ
  filter_upwards [h δ hδ,eventually_gt_atTop 0] with n hn hn0
  obtain ⟨E,hm,hp,hE⟩ := hn
  refine ⟨E,hm,hp,?_⟩
  intro X hx
  obtain ⟨k,hk,he⟩ := (free_counts_mem X).1
  obtain ⟨B,hB,hl,rfl⟩ := mem_nearCounts.mp (mem_limitCounts.mp hk (c/(n:ℝ)^3) (by positivity))
  exact ⟨((hE X hx).2 B (nearFit_free_iff.mpr ⟨hB,hl.le⟩)).trans_eq he.symm,
    (free_counts_range X).2.1⟩

/-- One extra unit of scaled loss covers every limiting count. The comparator
gives a budget on the sample without choosing an unrestricted optimizer. -/
theorem expected_freeMaxCount_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫ X, freeMaxCount X ∂iidLaw linearLaw n) ≤ C * (n:ℝ)^(2/3:ℝ) := by
  obtain ⟨A,hA,hcomp⟩ := common_comparator
  obtain ⟨C,hC,hu⟩ := occupied_majorant (A+1) (by positivity)
  refine ⟨C+16,by positivity,?_⟩
  intro n
  let T := (n:ℝ) ^ (1/3:ℝ)
  obtain ⟨ht,hn,he⟩ := cube_scale n
  have hi := (free_counts_integrable n).2
  rw [← he]
  change _ ≤ (C+16)*T^2
  by_cases hT : 16 ≤ T
  · obtain ⟨D,hm,h0,hdi,hde,hb⟩ := hcomp n T hT hn
    have hD := hdi.add (integrable_const (1:ℝ))
    have hmean : (∫ X, D X + 1 ∂iidLaw linearLaw n) ≤ (A+1)*T := by
      rw [integral_add hdi (integrable_const _),integral_const,probReal_univ,one_smul]
      linarith only [hde,hT]
    obtain ⟨U,_,_,hui,hue,hU⟩ := hu n T (by linarith) hn (fun X => D X+1)
      (hm.add measurable_const) (fun X => by linarith [h0 X]) hD hmean
    have hn' : 0 < (n:ℝ) := by rw [hn]; exact pow_pos (by linarith : 0 < T) _
    have hbound : ∀ᵐ X ∂iidLaw linearLaw n, freeMaxCount X ≤ U X := by
      filter_upwards [hb,hU] with X hgrid huX
      obtain ⟨B,hB,hcost⟩ := hgrid _ (Nat.le_ceil (4*T))
      obtain ⟨k,hk,heq⟩ := (free_counts_mem X).2
      obtain ⟨F,hF,hl,rfl⟩ := mem_nearCounts.mp (mem_limitCounts.mp hk (1/(n:ℝ)) (by positivity))
      rw [heq]
      apply huX _ _ hF
      have he' := mul_le_mul_of_nonneg_left
        (hl.le.trans (add_le_add (freeLoss_le X hB) le_rfl)) hn'.le
      rw [mul_add,mul_one_div_cancel hn'.ne'] at he'
      exact he'.trans (add_le_add hcost le_rfl)
    exact (integral_mono_ae hi hui hbound).trans (hue.trans (by linarith only [sq_nonneg T]))
  · have hbound := integral_mono hi (integrable_const (n:ℝ))
      (fun X => (free_counts_range X).2.2)
    rw [integral_const,probReal_univ,one_smul,hn] at hbound
    have hsmall := mul_le_mul_of_nonneg_right (show T ≤ C+16 by linarith) (sq_nonneg T)
    exact hbound.trans (by linarith only [hsmall])

/-- Both unrestricted limiting counts have expectation of order n^(2/3). -/
theorem expected_free_counts :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(2/3:ℝ) ≤ (∫ X, freeMinCount X ∂iidLaw linearLaw n) ∧
      (∫ X, freeMinCount X ∂iidLaw linearLaw n) ≤
        (∫ X, freeMaxCount X ∂iidLaw linearLaw n) ∧
      (∫ X, freeMaxCount X ∂iidLaw linearLaw n) ≤ C*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨c,hc,h⟩ := free_counts_lower
  obtain ⟨C,hC,hupper⟩ := expected_freeMaxCount_upper
  refine ⟨c/2,C,by positivity,hC,?_⟩
  filter_upwards [h (1/2) (by norm_num)] with n hn
  obtain ⟨E,hm,hp,hE⟩ := hn
  obtain ⟨hi,hj⟩ := free_counts_integrable n
  refine ⟨?_,integral_mono hi hj (fun X => (free_counts_range X).2.1),hupper n⟩
  let b := c*(n:ℝ)^(2/3:ℝ)
  have hb : 0 ≤ b := by unfold b; positivity
  have hle (X : Fin n → ℝ) : E.indicator (fun _ => b) X ≤ freeMinCount X := by
    by_cases hx : X ∈ E
    · rw [indicator_of_mem hx]
      exact (hE X hx).1
    · rw [indicator_of_notMem hx]
      exact (free_counts_range X).1
  refine le_trans ?_ (integral_mono ((integrable_const b).indicator hm) hi hle)
  rw [integral_indicator_const _ hm,smul_eq_mul]
  rw [measureReal_compl hm,probReal_univ] at hp
  exact le_trans (by unfold b; exact le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (show 1/2 ≤ (iidLaw linearLaw n).real E by linarith) hb)

end OracleCount
