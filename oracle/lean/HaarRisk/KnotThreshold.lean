module

public import HaarRisk.KnotMenu
public import HaarRisk.KnotSlice
import Mathlib.Tactic

/-! The score threshold when a single contrast varies. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Menu
open MeasureTheory ProbabilityTheory Set
variable {ι : Type} [DecidableEq ι] (M : Menu ι)

def high (z : ι → ℝ) := M.sets.sup' M.ne (M.score z)

def usingSplit (i : ι) := M.sets.filter (fun S => i ∈ S)

theorem live (i : ι) : (M.usingSplit i).Nonempty := by
  obtain ⟨S,hS,hi⟩ := M.cover i
  exact ⟨S, Finset.mem_filter.mpr ⟨hS,hi⟩⟩

def highIn (z : ι → ℝ) (i : ι) := (M.usingSplit i).sup' (M.live i) (M.score z)

def deficit (z : ι → ℝ) (i : ι) := (M.high z - M.highIn z i) / 2

omit [DecidableEq ι] in
theorem score_le {S : Finset ι} (hs : S ∈ M.sets) (z : ι → ℝ) :
    M.score z S ≤ M.high z := Finset.le_sup' _ hs

omit [DecidableEq ι] in
theorem top (z : ι → ℝ) : ∃ S ∈ M.sets, M.high z = M.score z S :=
  Finset.exists_mem_eq_sup' M.ne _

theorem topIn (z : ι → ℝ) (i : ι) :
    ∃ S ∈ M.sets, i ∈ S ∧ M.highIn z i = M.score z S := by
  obtain ⟨S,hS,hs⟩ := Finset.exists_mem_eq_sup' (M.live i) (M.score z)
  exact ⟨S,(Finset.mem_filter.mp hS).1,(Finset.mem_filter.mp hS).2,hs⟩

theorem score_le_in {S : Finset ι} (hs : S ∈ M.sets) {i : ι} (hi : i ∈ S) (z : ι → ℝ) :
    M.score z S ≤ M.highIn z i := Finset.le_sup' _ (Finset.mem_filter.mpr ⟨hs,hi⟩)

theorem deficit_nonneg (z : ι → ℝ) (i : ι) : 0 ≤ M.deficit z i := by
  obtain ⟨S,hS,_,he⟩ := M.topIn z i
  unfold deficit
  rw [he]
  exact div_nonneg (sub_nonneg.mpr (M.score_le hS z)) (by norm_num)

omit [DecidableEq ι] in
theorem continuous_score (S : Finset ι) : Continuous (fun z => M.score z S) := by
  unfold score
  fun_prop

omit [DecidableEq ι] in
theorem continuous_high : Continuous M.high :=
  Continuous.finset_sup'_apply M.ne (fun S _ => M.continuous_score S)

theorem continuous_highIn (i : ι) : Continuous (fun z => M.highIn z i) :=
  Continuous.finset_sup'_apply (M.live i) (fun S _ => M.continuous_score S)

theorem continuous_deficit (i : ι) : Continuous (fun z => M.deficit z i) :=
  (M.continuous_high.sub (M.continuous_highIn i)).div_const 2

def zeroAt (z : ι → ℝ) (i : ι) := Function.update z i (-M.μ i)

def threshold (z : ι → ℝ) (i : ι) :=
  M.high (M.zeroAt z i) - M.highIn (M.zeroAt z i) i

theorem score_update (z : ι → ℝ) (i : ι) (x : ℝ) (S : Finset ι) :
    M.score (Function.update z i x) S =
    M.score (M.zeroAt z i) S + if i ∈ S then (M.μ i + x)^2 else 0 := by
  unfold score zeroAt
  have he : ∀ j, (M.μ j + Function.update z i x j)^2 =
      (M.μ j + Function.update z i (-M.μ i) j)^2 + if i = j then (M.μ i+x)^2 else 0 := by
    intro j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj,Ne.symm hj]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  ring

theorem highIn_update (z : ι → ℝ) (i : ι) (x : ℝ) :
    M.highIn (Function.update z i x) i = M.highIn (M.zeroAt z i) i + (M.μ i+x)^2 := by
  apply le_antisymm
  · obtain ⟨S,hs,hi,e⟩ := M.topIn (Function.update z i x) i
    rw [e, M.score_update, ite_eq_left hi]
    exact add_le_add_left (M.score_le_in hs hi _) _
  · obtain ⟨S,hs,hi,e⟩ := M.topIn (M.zeroAt z i) i
    have h := M.score_le_in hs hi (Function.update z i x)
    rw [M.score_update, ite_eq_left hi, ← e] at h
    exact h

theorem high_update (z : ι → ℝ) (i : ι) (x : ℝ) :
    M.high (Function.update z i x) =
      max (M.high (M.zeroAt z i)) (M.highIn (M.zeroAt z i) i + (M.μ i+x)^2) := by
  apply le_antisymm
  · obtain ⟨S,hs,e⟩ := M.top (Function.update z i x)
    rw [e, M.score_update]
    split_ifs with hi
    · exact le_max_of_le_right (add_le_add_left (M.score_le_in hs hi _) _)
    · rw [add_zero]
      exact le_max_of_le_left (M.score_le hs _)
  · apply max_le
    · obtain ⟨S,hs,e⟩ := M.top (M.zeroAt z i)
      apply le_trans _ (M.score_le hs _)
      rw [M.score_update, e]
      split_ifs <;> simp [sq_nonneg]
    · rw [← M.highIn_update]
      have h := M.deficit_nonneg (Function.update z i x) i
      unfold deficit at h
      linarith

theorem deficit_update (z : ι → ℝ) (i : ι) (x : ℝ) :
    M.deficit (Function.update z i x) i = gap (M.μ i) (M.threshold z i) x := by
  unfold deficit gap threshold
  rw [M.high_update, M.highIn_update]
  simp only [max_def]
  split_ifs <;> linarith

theorem continuous_threshold (i : ι) : Continuous (fun z => M.threshold z i) := by
  have h : Continuous (fun z => M.zeroAt z i) := by
    refine continuous_pi fun j => ?_
    by_cases e : j = i
    · subst j; simp [zeroAt]; exact continuous_const
    · simp only [zeroAt, Function.update_of_ne e]; exact continuous_apply _
  exact (M.continuous_high.comp h).sub ((M.continuous_highIn i).comp h)

variable [Fintype ι]

theorem threshold_ae (i : ι) :
    ∀ᵐ z ∂law ι, (M.μ i + z i)^2 ≠ M.threshold z i := by
  apply slice_ae i
  · exact (isClosed_eq (by fun_prop) (M.continuous_threshold i)).measurableSet.compl
  intro z
  simpa only [threshold, zeroAt, Function.update_idem, Function.update_self] using
    no_boundary (M.μ i) (M.threshold z i)

/-- Every maximizing rule agrees a.e., even without a tie convention. -/
theorem ae_mem (pick : (ι → ℝ) → Finset ι) (hp : ∀ z, M.Wins z (pick z)) :
    ∀ᵐ z ∂law ι, ∀ i, i ∈ pick z ↔ M.deficit z i = 0 := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [M.threshold_ae i] with z hz
  have hw : M.high z = M.score z (pick z) := by
    obtain ⟨T,ht,he⟩ := M.top z
    exact le_antisymm (he ▸ (hp z).2 T ht) (M.score_le (hp z).1 z)
  constructor
  · intro hi
    apply le_antisymm _ (M.deficit_nonneg z i)
    unfold deficit
    rw [hw]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (M.score_le_in (hp z).1 hi _))
      (by norm_num)
  intro h
  by_contra hi
  have he := M.score_update z i (z i) (pick z)
  rw [Function.update_eq_self, ite_eq_right hi, add_zero] at he
  have ha := M.highIn_update z i (z i)
  rw [Function.update_eq_self] at ha
  have hb := M.high_update z i (z i)
  rw [Function.update_eq_self] at hb
  apply hz
  unfold threshold
  unfold deficit at h
  linarith [M.score_le (hp z).1 (M.zeroAt z i), le_max_left (M.high (M.zeroAt z i))
    (M.highIn (M.zeroAt z i) i + (M.μ i + z i)^2)]

end OracleCount.Knot.Menu
