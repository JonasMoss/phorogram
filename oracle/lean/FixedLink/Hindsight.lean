import FixedLink.BestLoss
import FixedLink.Exists
import Mathlib.Tactic

/-! # Hindsight with a fixed number of bins

`bestLoss f K` was defined with partitions into at most K bins. It is the loss of a best choice of
K cuts (`bestLoss_eq`). So the bound for hindsight holds for every density in H¹[0,1], with the
heights of any best histogram (`hindsight_cuts`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.FactorFour.FixedLink
open GeneralPilot Budget
variable {K n : ℕ} {f : ℝ → ℝ} {t : Fin (K+1) → ℝ} {B : Bins}

/-- The bins of positive width between the cuts t. -/
def binsOf (t : Fin (K+1) → ℝ) : Bins :=
  (Finset.univ.filter fun i : Fin K => t i.castSucc < t i.succ).image
    fun i => (t i.castSucc, t i.succ)

theorem binsOf_inj (ht : t ∈ Cuts K 0) : InjOn (fun i : Fin K => (t i.castSucc, t i.succ))
    (Finset.univ.filter fun i : Fin K => t i.castSucc < t i.succ : Finset (Fin K)) := by
  intro i hi j hj he
  have hi := (Finset.mem_filter.1 hi).2
  have hj := (Finset.mem_filter.1 hj).2
  have h1 : t i.castSucc = t j.castSucc := congrArg Prod.fst he
  have h2 : t i.succ = t j.succ := congrArg Prod.snd he
  have hm := mono le_rfl ht
  rcases lt_trichotomy i j with h | h | h
  · have := hm (Fin.succ_le_castSucc_iff.mpr h); linarith
  · exact h
  · have := hm (Fin.succ_le_castSucc_iff.mpr h); linarith

theorem binsOf_free (ht : t ∈ Cuts K 0) : FreePartition (binsOf t) := by
  have hm := mono le_rfl ht
  refine ⟨fun e he => ?_, fun _ _ => ⟨trivial, trivial⟩, fun e he d hd => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    exact ⟨(mem01 le_rfl ht _).1, (Finset.mem_filter.1 hi).2, (mem01 le_rfl ht _).2⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inr (Or.inl (hm (Fin.succ_le_castSucc_iff.mpr h)))
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inr (hm (Fin.succ_le_castSucc_iff.mpr h)))
  · obtain ⟨i, hi⟩ := exists_bin ht hx
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i,
      hi.1.trans_lt hi.2⟩), hi⟩

theorem binsOf_card (t : Fin (K+1) → ℝ) : (binsOf t).card ≤ K :=
  Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (by simp))

/-- The two descriptions of a histogram agree. -/
theorem binsOf_loss (ht : t ∈ Cuts K 0) : stepLoss f (binsOf t) (mean f) = loss f (average f t) := by
  refine intervalIntegral.integral_congr fun x _ => ?_
  have h1 : ∑ e ∈ binsOf t, (Ico e.1 e.2).indicator (fun _ => mean f e) x = average f t x := by
    rw [binsOf, Finset.sum_image (binsOf_inj ht), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [Ico_eq_empty h, indicator_empty]
  simp only [h1]; ring

theorem binsOf_heights (ht : t ∈ Cuts K 0) :
    ∑ e ∈ binsOf t, mean f e = ∑ i, height f t i := by
  rw [binsOf, Finset.sum_image (binsOf_inj ht), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h1
  · rfl
  · have h2 : t i.succ = t i.castSucc :=
      le_antisymm (not_lt.1 h1) (mono le_rfl ht (Fin.castSucc_le_succ i))
    unfold height width
    rw [h2, sub_self, div_zero]

/-- A partition into at most K bins is a choice of K cuts, some of which may coincide. -/
theorem exists_step (hB : FreePartition B) (hK : B.card ≤ K) (c : ℝ × ℝ → ℝ) :
    ∃ u ∈ Cuts K 0, ∃ a : Fin K → ℝ, stepLoss f B c = loss f (step u a) := by
  classical
  let A := B.image Prod.fst
  let e := A.orderEmbOfFin rfl
  have hA : A.card ≤ K := Finset.card_image_le.trans hK
  have heA (i) : ∃ d ∈ B, d.1 = e i := Finset.mem_image.1 (A.orderEmbOfFin_mem rfl i)
  have hAe {d : ℝ × ℝ} (hd : d ∈ B) : ∃ i, e i = d.1 := by
    have : d.1 ∈ range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ hd
    exact this
  have he01 (i) : 0 ≤ e i ∧ e i < 1 := by
    obtain ⟨d, hd, h1⟩ := heA i
    have := hB.proper d hd
    rw [← h1]; exact ⟨this.1, this.2.1.trans_le this.2.2⟩
  let u : Fin (K+1) → ℝ := fun j => if h : (j:ℕ) < A.card then e ⟨j, h⟩ else 1
  let g : ℝ → ℝ := fun x => ∑ d ∈ B, (Ico d.1 d.2).indicator (fun _ => c d) x
  have hg {d : ℝ × ℝ} (hd : d ∈ B) {x : ℝ} (hx : x ∈ Ico d.1 d.2) : g x = c d := by
    change ∑ d ∈ B, _ = _
    rw [Finset.sum_eq_single_of_mem d hd fun d' hd' hne => indicator_of_notMem (fun h => ?_) _,
      indicator_of_mem hx]
    rcases hB.sep d' hd' d hd with h1 | h1 | h1
    · exact hne h1
    · linarith [h.2, hx.1]
    · linarith [h.1, hx.2]
  have hu : u ∈ Cuts K 0 := by
    refine ⟨?_, ?_, fun j => sub_nonneg.2 ?_⟩
    · obtain ⟨d, hd, h1⟩ := hB.covers 0 ⟨le_rfl, one_pos⟩
      have hd0 : d.1 = 0 := le_antisymm h1.1 (hB.proper d hd).1
      obtain ⟨i, hi⟩ := hAe hd
      have hc : 0 < A.card := i.pos
      change (if h : ((0 : Fin (K+1)):ℕ) < A.card then e ⟨_, h⟩ else 1) = 0
      rw [dite_eq_left (by simpa using hc)]
      refine le_antisymm ?_ (he01 _).1
      rw [← hd0, ← hi]
      exact e.monotone (Fin.mk_le_of_le_val (by simp))
    · change (if h : ((Fin.last K : Fin (K+1)):ℕ) < A.card then e ⟨_, h⟩ else 1) = 1
      rw [dite_eq_right (by simpa using hA)]
    · change (if h : _ then _ else _) ≤ (if h : _ then _ else _)
      by_cases h2 : (j.succ:ℕ) < A.card
      · have h1 : (j.castSucc:ℕ) < A.card := by simp at h2 ⊢; omega
        rw [dite_eq_left h1, dite_eq_left h2]
        exact e.monotone (Fin.mk_le_mk.2 (by simp))
      · rw [dite_eq_right h2]
        split_ifs with h1
        · exact (he01 _).2.le
        · exact le_rfl
  refine ⟨u, hu, fun j => g (u j.castSucc), ?_⟩
  refine intervalIntegral.integral_congr_ae (ae_Ico.mono fun x hx hx' => ?_)
  obtain ⟨j, hj⟩ := exists_bin hu (hx hx')
  rw [step_eq (mono le_rfl hu) _ hj]
  have key : g x = g (u j.castSucc) := by
    obtain ⟨d, hd, hdx⟩ := hB.covers x (hx hx')
    obtain ⟨i, hi⟩ := hAe hd
    have h1 : (j.castSucc:ℕ) < A.card := by
      by_contra h1
      have e1 : u j.castSucc = 1 := dite_eq_right h1
      have := hj.1
      rw [e1] at this
      linarith [(hx hx').2]
    have e1 : u j.castSucc = e ⟨j.castSucc, h1⟩ := dite_eq_left h1
    -- the bin of x starts at or before the cut
    have h2 : d.1 ≤ u j.castSucc := by
      rw [e1, ← hi]
      refine e.monotone (Fin.le_iff_val_le_val.2 ?_)
      by_contra h3
      have h3 : (j.succ:ℕ) ≤ i := by simp at h3 ⊢; omega
      have h4 : (j.succ:ℕ) < A.card := h3.trans_lt i.2
      have e2 : u j.succ = e ⟨j.succ, h4⟩ := dite_eq_left h4
      have h5 : u j.succ ≤ e i := by rw [e2]; exact e.monotone (Fin.le_iff_val_le_val.2 h3)
      rw [hi] at h5
      linarith [hj.2, hdx.1]
    rw [hg hd hdx, hg hd ⟨h2, hj.1.trans_lt hdx.2⟩]
  change (f x - g x)^2 = _
  rw [key]; ring

/-- **The least loss with at most K bins is the loss of a best choice of K cuts.** -/
theorem bestLoss_eq (h : H1Density f) (hK : 0 < K) (ht : SquareBest f t) :
    bestLoss f K = loss f (average f t) := by
  apply le_antisymm
  · rw [← binsOf_loss ht.1]
    exact bestLoss_mean f (binsOf_free ht.1) (binsOf_card t)
  · have := budget_nonempty hK
    refine le_ciInf fun B => ?_
    obtain ⟨u, hu, a, he⟩ := exists_step (f := f) B.2.1 B.2.2 (mean f)
    rw [he]
    exact (ht.2 u hu).trans (average_min h hu a)

/-- **With a fixed number K of bins hindsight gains at most (Σ aᵢ)/n.** Let f be a density in
H¹[0,1], and t a best choice of K cuts for f. Such a choice exists by `exists_square`. Let L be the
least loss of a histogram of n observations with at most K bins, chosen with f and the sample known.
Its mean exceeds the loss of the best K-bin histogram of f by at least 0 and at most the sum of the
heights of that histogram, divided by n. -/
theorem hindsight_cuts (h : H1Density f) (hK : 0 < K) (hn : 0 < n) (ht : SquareBest f t) :
    0 ≤ (∫ X, budgetLoss f X K ∂sampleLaw f n) - loss f (average f t) ∧
    (∫ X, budgetLoss f X K ∂sampleLaw f n) - loss f (average f t) ≤ 1/n * ∑ i, height f t i := by
  rw [← bestLoss_eq h hK ht, ← binsOf_heights ht.1]
  exact hindsight h hn (binsOf_free ht.1) (binsOf_card t)
    ((binsOf_loss ht.1).trans (bestLoss_eq h hK ht).symm)

end OracleCount.FactorFour.FixedLink
