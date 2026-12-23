module

public import PhiFinite.LossDom
public import PhiFinite.LossPassSq
import Mathlib.Tactic

/-! # The first passage over a threshold

The time of the first passage and the errors of Lemma 7 in `oracle/notes/phi-law-finite.md` are
measurable. The time depends on the path up to it only. So the path after it can be replaced by a
new bridge (`pass_fresh`), and the loss is the loss of the new bridge with the floor below 0
(`loss_later`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

variable {m : ℝ} {s : ℕ → ℝ} {n k : ℕ}

/-! ### The time of the first passage -/

theorem first_iff : Live m s n ∧ firstUp m s = k ↔
    k ≤ n ∧ m < psum s k ∧ ∀ j < k, psum s j ≤ m := by
  constructor
  · rintro ⟨⟨j, hj, hj'⟩, rfl⟩
    refine ⟨(Nat.sInf_le hj').trans hj, Nat.sInf_mem (s := {j | m < psum s j}) ⟨j, hj'⟩,
      fun i hi => ?_⟩
    exact not_lt.mp fun h => Nat.notMem_of_lt_sInf hi h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨k, h1, h2⟩, le_antisymm (Nat.sInf_le h2) ?_⟩
    refine le_csInf ⟨k, h2⟩ fun j hj => ?_
    by_contra! h
    exact absurd (h3 j h) (not_le.mpr hj)

/-- Before the first passage nothing is above m, and at it the walk is. -/
theorem firstUp_spec {m : ℝ} {s : ℕ → ℝ} {n : ℕ} (hm : 0 ≤ m) (h : Live m s n) :
    1 ≤ firstUp m s ∧ firstUp m s ≤ n ∧ m < psum s (firstUp m s) ∧
      ∀ j < firstUp m s, psum s j ≤ m := by
  obtain ⟨h1, h2, h3⟩ := first_iff.mp ⟨h, rfl⟩
  refine ⟨Nat.one_le_iff_ne_zero.mpr fun h0 => ?_, h1, h2, h3⟩
  rw [h0, MeshExcess.psum_zero] at h2
  linarith

theorem sum_joint (j : ℕ) : Measurable fun p : ℝ × (ℕ → ℝ) => psum p.2 j :=
  (MeshExcess.psum_measurable j).comp measurable_snd

theorem live_measurable (n : ℕ) : MeasurableSet {p : ℝ × (ℕ → ℝ) | Live p.1 p.2 n} := by
  have e : {p : ℝ × (ℕ → ℝ) | Live p.1 p.2 n} =
      ⋃ j ∈ Finset.range (n+1), {p : ℝ × (ℕ → ℝ) | p.1 < psum p.2 j} := by
    ext p
    simp only [Live, mem_ofPred_eq, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop]
  rw [e]
  exact Finset.measurableSet_biUnion _ fun j _ => measurableSet_lt measurable_fst (sum_joint j)

theorem firstUp_measurable : Measurable fun p : ℝ × (ℕ → ℝ) => firstUp p.1 p.2 := by
  refine measurable_to_countable' fun k => ?_
  have h1 : MeasurableSet {p : ℝ × (ℕ → ℝ) | ∀ j, psum p.2 j ≤ p.1} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (sum_joint j) measurable_fst
  have h2 : MeasurableSet {p : ℝ × (ℕ → ℝ) | p.1 < psum p.2 k ∧ ∀ j < k, psum p.2 j ≤ p.1} := by
    simp only [ofPred_and, ofPred_forall]
    exact (measurableSet_lt measurable_fst (sum_joint k)).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (sum_joint j) measurable_fst)
  have e : (fun p : ℝ × (ℕ → ℝ) => firstUp p.1 p.2) ⁻¹' {k} =
      {p : ℝ × (ℕ → ℝ) | p.1 < psum p.2 k ∧ ∀ j < k, psum p.2 j ≤ p.1} ∪
        ({p : ℝ × (ℕ → ℝ) | ∀ j, psum p.2 j ≤ p.1} ∩ {_p | k = 0}) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      by_cases h3 : ∃ j, p.1 < psum p.2 j
      · obtain ⟨j, hj⟩ := h3
        exact .inl (first_iff.mp ⟨⟨j, le_rfl, hj⟩, h⟩).2
      · push Not at h3
        refine .inr ⟨h3, ?_⟩
        rw [← h, firstUp, show {j | p.1 < psum p.2 j} = ∅ from
          eq_empty_of_forall_notMem fun j hj => absurd (h3 j) (not_le.mpr hj), Nat.sInf_empty]
    · rintro (h | ⟨h, rfl⟩)
      · exact (first_iff.mpr ⟨le_refl k, h⟩).2
      · rw [firstUp, show {j | p.1 < psum p.2 j} = ∅ from
          eq_empty_of_forall_notMem fun j hj => absurd (h j) (not_le.mpr hj), Nat.sInf_empty]
  rw [e]
  exact h2.union (h1.inter (MeasurableSet.const _))

/-- The path with the end x and the threshold m, as a function of all three. -/
theorem path_joint (n : ℕ) : Measurable fun p : (ℝ × ℝ) × (ℕ → ℝ) =>
    (p.1.1, bridge n p.1.2 p.2) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((bridge_joint n).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem time_joint (n : ℕ) : Measurable fun p : (ℝ × ℝ) × (ℕ → ℝ) =>
    firstUp p.1.1 (bridge n p.1.2 p.2) := firstUp_measurable.comp (path_joint n)

theorem live_joint (n : ℕ) :
    MeasurableSet {p : (ℝ × ℝ) × (ℕ → ℝ) | Live p.1.1 (bridge n p.1.2 p.2) n} :=
  (live_measurable n).preimage (path_joint n)

/-- A function of the first passage and of the path. -/
theorem at_time {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : ℕ → α → β} {τ : α → ℕ}
    (hf : ∀ k, Measurable (f k)) (hτ : Measurable τ) : Measurable fun a => f (τ a) a := by
  have h1 : Measurable fun p : ℕ × α => f p.1 p.2 := measurable_from_prod_countable_right hf
  exact h1.comp (hτ.prodMk measurable_id)

theorem rest_joint (n k : ℕ) : Measurable fun p : (ℝ × ℝ) × (ℕ → ℝ) =>
    p.1.2 - psum (bridge n p.1.2 p.2) k :=
  (measurable_snd.comp measurable_fst).sub ((sum_joint k).comp (path_joint n))

/-- In stage 9 the threshold m and the end x are functions of the outside. -/
theorem passErr_measurable (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℕ → ℝ) => passErr p.1.1 p.1.2 n p.2 := by
  classical
  have h1 (k : ℕ) : Measurable fun p : (ℝ × ℝ) × (ℕ → ℝ) =>
      gapErr (n-k) (p.1.2 - psum (bridge n p.1.2 p.2) k) := by
    unfold gapErr
    have := continuous_abs.measurable.comp (rest_joint n k)
    exact ((this.div_const _).const_add _).div_const _
  unfold passErr
  exact Measurable.ite (live_joint n) (at_time h1 (time_joint n)) measurable_const

theorem lastErr_measurable (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℕ → ℝ) => lastErr p.1.1 p.1.2 n p.2 := by
  classical
  unfold lastErr
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact (MeasurableSet.const _).inter ((live_joint n).inter
    ((measurableSet_singleton n).preimage (time_joint n)))

theorem passErr_integrable (m x : ℝ) (n : ℕ) : Integrable (passErr m x n) gaussLaw := by
  have hm : Measurable (passErr m x n) :=
    (passErr_measurable n).comp
      (measurable_const.prodMk measurable_id : Measurable fun g => ((m, x), g))
  have h1 : Integrable (fun g => gapErr 0 x + 1 + (3*(1 + |x|/n)^2 + 6*(1 + tailFour n g)))
      gaussLaw := (integrable_const _).add ((integrable_const _).add
        (((integrable_const _).add (tailFour_integrable n)).const_mul _))
  refine h1.mono' hm.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  have h0 := gapErr_nonneg 0 x
  have h2 : 0 ≤ tailFour n g := Finset.sum_nonneg fun _ _ => by positivity
  rw [Real.norm_of_nonneg (passErr_nonneg m x n g)]
  unfold passErr
  dsimp only
  split_ifs with h
  · have h3 := (first_iff.mp ⟨h, rfl⟩).1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.le_zero.mp h3, MeshExcess.psum_zero, sub_zero, Nat.sub_zero]
      have : 0 ≤ (1 + |x|/((0:ℕ):ℝ))^2 := by positivity
      linarith
    · have h4 := gap_sq hn h3 x g
      nlinarith [sq_nonneg (gapErr (n - firstUp m (bridge n x g))
        (x - psum (bridge n x g) (firstUp m (bridge n x g))) - 1)]
  · positivity

theorem lastErr_integrable (m x : ℝ) (n : ℕ) : Integrable (lastErr m x n) gaussLaw := by
  have hm : Measurable (lastErr m x n) :=
    (lastErr_measurable n).comp
      (measurable_const.prodMk measurable_id : Measurable fun g => ((m, x), g))
  refine (integrable_const |x - m|).mono' hm.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  unfold lastErr
  dsimp only
  split_ifs
  · rw [Real.norm_eq_abs]
  · rw [norm_zero]; positivity

/-! ### The loss after the first passage -/

/-- If nothing is above m before k, the loss is the loss of the path after k. -/
theorem loss_later {s' : ℕ → ℝ} (hk : k ≤ n) (h1 : ∀ j < k, psum s j ≤ m)
    (h2 : ∀ j ≤ n - k, psum s (k+j) = psum s k + psum s' j) :
    loss 0 m s n = loss (k%2) (m - psum s k) s' (n-k) := by
  have e1 : top m s n = psum s k + top (m - psum s k) s' (n-k) := by
    refine le_antisymm (top_le_iff.mpr ⟨?_, fun j hj => ?_⟩) ?_
    · linarith [floor_le_top (m - psum s k) s' (n-k)]
    · rcases lt_or_ge j k with h | h
      · linarith [floor_le_top (m - psum s k) s' (n-k), h1 j h]
      · have h3 := h2 (j-k) (by omega)
        rw [show k+(j-k) = j by omega] at h3
        linarith [le_top (m := m - psum s k) (s := s') (show j-k ≤ n-k by omega)]
    · have : top (m - psum s k) s' (n-k) ≤ top m s n - psum s k := by
        refine top_le_iff.mpr ⟨by linarith [floor_le_top m s n], fun j hj => ?_⟩
        linarith [h2 j hj, le_top (m := m) (s := s) (show k+j ≤ n by omega)]
      linarith
  have e2 : topPar 0 m s n = psum s k + topPar (k%2) (m - psum s k) s' (n-k) := by
    refine le_antisymm (topPar_le_iff.mpr ⟨?_, fun j hj hj2 => ?_⟩) ?_
    · linarith [floor_le_topPar (k%2) (m - psum s k) s' (n-k)]
    · rcases lt_or_ge j k with h | h
      · linarith [floor_le_topPar (k%2) (m - psum s k) s' (n-k), h1 j h]
      · have h3 := h2 (j-k) (by omega)
        rw [show k+(j-k) = j by omega] at h3
        linarith [le_topPar (m := m - psum s k) (s := s') (show j-k ≤ n-k by omega)
          (show (j-k)%2 = k%2 by omega)]
    · have : topPar (k%2) (m - psum s k) s' (n-k) ≤ topPar 0 m s n - psum s k := by
        refine topPar_le_iff.mpr ⟨by linarith [floor_le_topPar 0 m s n], fun j hj hj2 => ?_⟩
        linarith [h2 j hj, le_topPar (m := m) (s := s) (show k+j ≤ n by omega)
          (show (k+j)%2 = 0 by omega)]
      linarith
  rw [loss, loss, e1, e2]; ring

/-- If the first passage is at the end, the loss is the overshoot for odd n, and zero for even n. -/
theorem loss_last {m : ℝ} (_hm : 0 ≤ m) {s : ℕ → ℝ} {n : ℕ} (h : Live m s n)
    (h1 : firstUp m s = n) : loss 0 m s n = if Odd n then psum s n - m else 0 := by
  obtain ⟨-, h2, h3⟩ := first_iff.mp ⟨h, h1⟩
  have e1 : top m s n = psum s n := le_antisymm (top_le_iff.mpr ⟨h2.le, fun j hj => by
    rcases hj.eq_or_lt with rfl | hj
    · exact le_rfl
    · exact (h3 j hj).trans h2.le⟩) (le_top le_rfl)
  split_ifs with h4
  · have h5 := Nat.odd_iff.mp h4
    have e2 : topPar 0 m s n = m := le_antisymm (topPar_le_iff.mpr ⟨le_rfl, fun j hj hj2 =>
      h3 j (lt_of_le_of_ne hj fun h => by omega)⟩) (floor_le_topPar _ _ _ _)
    rw [loss, e1, e2]
  · have h5 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp h4)
    refine le_antisymm ?_ (loss_nonneg _ _ _ _)
    rw [loss, e1]
    linarith [le_topPar (m := m) (s := s) (le_refl n) h5]

theorem loss_dead (h : ¬ Live m s n) : loss 0 m s n = 0 := by
  have h1 : top m s n ≤ m := top_le_iff.mpr ⟨le_rfl, fun j hj => not_lt.mp fun h2 => h ⟨j, hj, h2⟩⟩
  refine le_antisymm ?_ (loss_nonneg _ _ _ _)
  rw [loss]; linarith [floor_le_topPar 0 m s n]

/-! ### The path after the first passage is a new bridge -/

theorem bridge_low {k n : ℕ} (hk : k ≤ n) (x : ℝ) (g h : ℕ → ℝ) {j : ℕ} (hj : j ≤ k) :
    psum (bridge n x (bend k (n-k) g h)) j = psum (bridge n x g) j := by
  rw [bridge_psum, bridge_psum, bend_out _ _ _ _ (.inl hj), bend_out _ _ _ _ (.inr (by omega))]

/-- The paths that pass the threshold. -/
def liveSet (m x : ℝ) (n : ℕ) : Set (ℕ → ℝ) := {g | Live m (bridge n x g) n}

theorem liveSet_measurable (m x : ℝ) (n : ℕ) : MeasurableSet (liveSet m x n) :=
  (live_joint n).preimage (measurable_const.prodMk measurable_id : Measurable fun g => ((m, x), g))

/-- The path with new steps after the first passage. -/
def renew (m x : ℝ) (n : ℕ) (g h : ℕ → ℝ) : ℕ → ℝ :=
  bend (firstUp m (bridge n x g)) (n - firstUp m (bridge n x g)) g h

/-- The new path passes at the same time and at the same place. -/
theorem renew_first {m x : ℝ} {n : ℕ} {g : ℕ → ℝ} (hg : g ∈ liveSet m x n) (h : ℕ → ℝ) :
    renew m x n g h ∈ liveSet m x n ∧
      firstUp m (bridge n x (renew m x n g h)) = firstUp m (bridge n x g) := by
  obtain ⟨h1, h2, h3⟩ := first_iff.mp ⟨hg, rfl⟩
  refine first_iff.mpr ⟨h1, ?_, fun j hj => ?_⟩
  · rw [renew, bridge_low h1 x g h le_rfl]; exact h2
  · rw [renew, bridge_low h1 x g h hj.le]; exact h3 j hj

theorem renew_psum {m x : ℝ} {n : ℕ} {g : ℕ → ℝ} (hg : g ∈ liveSet m x n) (h : ℕ → ℝ) :
    psum (bridge n x (renew m x n g h)) (firstUp m (bridge n x g)) =
      psum (bridge n x g) (firstUp m (bridge n x g)) :=
  bridge_low (first_iff.mp ⟨hg, rfl⟩).1 x g h le_rfl

theorem renew_loss {m x : ℝ} {n : ℕ} {g : ℕ → ℝ} (hg : g ∈ liveSet m x n) (h : ℕ → ℝ) :
    let τ := firstUp m (bridge n x g)
    let S := psum (bridge n x g) τ
    loss 0 m (bridge n x (renew m x n g h)) n =
      loss (τ%2) (m - S) (bridge (n-τ) (x - S) h) (n-τ) := by
  obtain ⟨h1, h2, h3⟩ := first_iff.mp ⟨hg, rfl⟩
  dsimp only
  rw [← renew_psum hg h]
  refine loss_later h1 (fun j hj => ?_) fun j hj => ?_
  · rw [renew, bridge_low h1 x g h hj.le]; exact h3 j hj
  · rw [renew_psum hg h]
    exact bridge_bend h1 x g h hj

/-- **After the first passage the path is a new bridge.** -/
theorem pass_fresh {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) (m x : ℝ) (n : ℕ) :
    ∫⁻ g in liveSet m x n, F g ∂gaussLaw =
      ∫⁻ g in liveSet m x n, ∫⁻ h, F (renew m x n g h) ∂gaussLaw ∂gaussLaw := by
  let A (k : ℕ) : Set (ℕ → ℝ) := {g | Live m (bridge n x g) n ∧ firstUp m (bridge n x g) = k}
  have hj : Measurable fun g : ℕ → ℝ => ((m, x), g) := measurable_const.prodMk measurable_id
  have hA (k : ℕ) : MeasurableSet (A k) := (liveSet_measurable m x n).inter
    ((measurableSet_singleton k).preimage ((time_joint n).comp hj))
  have hU : liveSet m x n = ⋃ k ∈ Finset.range (n+1), A k := by
    ext g
    simp only [mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro h
      exact ⟨_, Nat.lt_succ_iff.mpr (first_iff.mp ⟨h, rfl⟩).1, h, rfl⟩
    · rintro ⟨k, -, h, -⟩; exact h
  have hd : (↑(Finset.range (n+1)) : Set ℕ).PairwiseDisjoint A := fun i _ j _ hij =>
    Set.disjoint_left.mpr fun g h1 h2 => hij (h1.2.symm.trans h2.2)
  rw [hU, lintegral_biUnion_finset hd fun k _ => hA k,
    lintegral_biUnion_finset hd fun k _ => hA k]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 (g h : ℕ → ℝ) : bend k (n-k) g h ∈ A k ↔ g ∈ A k := by
    have h2 : (∀ j < k, psum (bridge n x (bend k (n-k) g h)) j ≤ m) ↔
        ∀ j < k, psum (bridge n x g) j ≤ m :=
      forall_congr' fun j => forall_congr' fun hj => by rw [bridge_low hk' x g h hj.le]
    simp only [A, mem_ofPred_eq, first_iff, bridge_low hk' x g h le_rfl, h2]
  have h2 : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) => (A k).indicator F (bend k (n-k) p.1 p.2) :=
    (hF.indicator (hA k)).comp (bend_measurable k (n-k))
  rw [← lintegral_indicator (hA k), ← (window_fresh k (n-k)).lintegral_comp
    (hF.indicator (hA k)), lintegral_prod _ h2.aemeasurable, ← lintegral_indicator (hA k)]
  refine lintegral_congr fun g => ?_
  by_cases hg : g ∈ A k
  · rw [indicator_of_mem hg]
    refine lintegral_congr fun h => ?_
    rw [indicator_of_mem ((h1 g h).mpr hg), renew, hg.2]
  · rw [indicator_of_notMem hg]
    refine (lintegral_congr fun h => ?_).trans lintegral_zero
    exact indicator_of_notMem (fun h2 => hg ((h1 g h).mp h2)) _

/-- The same for a function that is zero without a passage. -/
theorem pass_whole {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) (m x : ℝ) (n : ℕ)
    (h0 : ∀ g, g ∉ liveSet m x n → F g = 0) : ∫⁻ g, F g ∂gaussLaw =
      ∫⁻ g in liveSet m x n, ∫⁻ h, F (renew m x n g h) ∂gaussLaw ∂gaussLaw := by
  rw [← pass_fresh hF, ← lintegral_indicator (liveSet_measurable m x n)]
  refine lintegral_congr fun g => ?_
  by_cases hg : g ∈ liveSet m x n
  · rw [indicator_of_mem hg]
  · rw [indicator_of_notMem hg, h0 g hg]

end OracleCount.PhiFinite
