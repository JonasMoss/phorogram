module
public import Penalised.FastMatch
import Mathlib.Tactic

/-! Selection of interior knots with a short enough preceding bin. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.Bias
open MeasureTheory Set Real
open scoped Classical

variable {P : Bins} {w H R : ℝ}

/-- Omit the initial endpoint and endpoints of bins longer than R.
An arbitrary further thinning of this set loses at most one bin per knot. -/
theorem eligible (hP : Valid (w+H) P) (hw : 0 < w) (hH : 0 ≤ H) (hR : 0 < R) :
    ∃ K : Finset ℝ, 0 ∉ K ∧ 1 ∉ K ∧ (∀ t ∈ K, 0 ≤ t ∧ t+H ≤ 1) ∧
      (∀ e ∈ P, e.2 ∈ K → e.2-e.1 ≤ R) ∧ K.card ≤ P.card ∧
      ∀ G : Finset ℝ, G ⊆ K →
        ((P.filter fun e => e.1 ∉ G).card:ℝ) ≤ 1+1/R+((K \ G).card:ℝ) := by
  let B := P.filter fun e => R < e.2-e.1
  let F := P.image Prod.fst
  let T := B.image Prod.snd
  let K := F \ (insert 0 T)
  have hleft (t : ℝ) (ht : t ∈ F) : 0 ≤ t ∧ t+H < 1 := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
    have hh := hP.1.proper _ he
    exact ⟨hh.1,by linarith [hh.2.2,hP.2 _ he]⟩
  have hsub : K ⊆ F := Finset.sdiff_subset
  refine ⟨K,fun hk => (Finset.mem_sdiff.mp hk).2 (Finset.mem_insert_self ..),?_,
    fun t ht => ⟨(hleft _ (hsub ht)).1,(hleft _ (hsub ht)).2.le⟩,?_,
    (Finset.card_le_card hsub).trans Finset.card_image_le,?_⟩
  · intro hk
    linarith [(hleft _ (hsub hk)).2]
  · intro e he hk
    by_contra! h
    have hb : e ∈ B := Finset.mem_filter.mpr ⟨he,h⟩
    exact (Finset.mem_sdiff.mp hk).2
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd hb))
  intro G _
  have hlen : ∑ e ∈ P, (e.2-e.1) = 1 := by
    simpa using sum_integral_eq hP.1 (intervalIntegrable_const (c := (1:ℝ)))
  have hb : (B.card:ℝ) ≤ 1/R := by
    rw [le_div_iff₀ hR,← nsmul_eq_mul,← Finset.sum_const]
    refine (Finset.sum_le_sum (s := B) (g := fun e : Cell => e.2-e.1)
      fun e he => (Finset.mem_filter.mp he).2.le).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun e he _ => sub_nonneg.mpr (hP.1.proper _ he).2.1.le)).trans_eq hlen
  let A := P.filter fun e => e.1 ∉ G
  have hinj : Set.InjOn Prod.fst (↑A : Set Cell) := by
    intro e he f hf hef
    have he' := (Finset.mem_filter.mp he).1
    have hf' := (Finset.mem_filter.mp hf).1
    rcases hP.1.sep e he' f hf' with h|h|h
    · exact h
    · linarith [(hP.1.proper e he').2.1]
    · linarith [(hP.1.proper f hf').2.1]
  have ha : A.image Prod.fst ⊆ insert 0 T ∪ (K \ G) := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨he',hg⟩ := Finset.mem_filter.mp he
    by_cases hx : e.1 ∈ insert 0 T
    · exact Finset.mem_union_left _ hx
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem Prod.fst he',hx⟩,hg⟩)
  have hcard : A.card ≤ 1+B.card+(K \ G).card := by
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_card ha).trans ((Finset.card_union_le _ _).trans ?_)
    have ht : T.card ≤ B.card := Finset.card_image_le
    have h := Finset.card_insert_le 0 T
    omega
  exact (show (A.card:ℝ) ≤ 1+B.card+((K \ G).card:ℝ) by
    exact_mod_cast hcard).trans (by gcongr)

end OracleCount.Penalised.Extreme.Fast.Bias
