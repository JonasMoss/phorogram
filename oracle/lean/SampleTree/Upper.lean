import SampleTree.Split

/-! # The upper bound for noise of size 1

Among the trees with at most k nodes take one on which ∑ y_I² is largest. Keep y on it and put 0 elsewhere. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace SampleTree

variable {Θ : Set Coeff} {b : Coeff}

/-- A measurable choice of a largest one among finitely many functions. -/
lemma exists_largest {α Ω : Type*} [MeasurableSpace Ω] [DecidableEq α] {S : Finset α} (hS : S.Nonempty) {g : α → Ω → ℝ}
    (hg : ∀ T, Measurable (g T)) :
    ∃ U : Ω → α, (∀ y, U y ∈ S) ∧ (∀ y, ∀ T ∈ S, g T y ≤ g (U y) y) ∧ ∀ T, MeasurableSet {y | U y = T} := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ => a, by simp, by simp, fun T => .const _⟩
  | cons a S ha hS ih =>
    obtain ⟨U, h1, h2, h3⟩ := ih
    have hm : MeasurableSet {y | g (U y) y < g a y} := by
      have : {y | g (U y) y < g a y} = ⋃ T ∈ S, {y | U y = T} ∩ {y | g T y < g a y} := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
        exact ⟨fun h => ⟨U y, h1 y, rfl, h⟩, fun ⟨T, _, e, h⟩ => by rwa [e]⟩
      rw [this]
      exact S.measurableSet_biUnion fun T _ => (h3 T).inter (measurableSet_lt (hg T) (hg a))
    classical
    refine ⟨fun y => if g (U y) y < g a y then a else U y, fun y => ?_, fun y T hT => ?_, fun T => ?_⟩
    · dsimp only; split_ifs <;> simp [h1 y]
    · dsimp only
      rcases Finset.mem_cons.1 hT with rfl | hT
      · split_ifs with h; exacts [le_rfl, not_lt.1 h]
      · split_ifs with h; exacts [(h2 y T hT).trans h.le, h2 y T hT]
    · have : {y | (if g (U y) y < g a y then a else U y) = T} =
          {y | g (U y) y < g a y} ∩ {_y | a = T} ∪ {y | g (U y) y < g a y}ᶜ ∩ {y | U y = T} := by
        ext y; by_cases h : g (U y) y < g a y <;> simp [h]
      rw [this]
      exact (hm.inter (.const _)).union (hm.compl.inter (h3 T))

lemma tree_subset_words {T : Finset Node} (hT : IsTree T) {k : ℕ} (hk : T.card ≤ k) : T ⊆ words k := fun I hI => by
  have h : (Finset.range (I.length + 1)).image (fun i => I.take i) ⊆ T := fun J hJ => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hJ
    exact hT I hI _ (List.take_prefix _ _)
  have := Finset.card_le_card h
  rw [Finset.card_image_of_injOn, Finset.card_range] at this
  · exact mem_words.2 (by omega)
  · intro i hi j hj hij
    have := congrArg List.length hij
    simp only [Finset.coe_range, Set.mem_Iio, List.length_take] at hi hj this
    omega

/-- The loss of keeping y = b + z on U, when U beats T. Here L bounds the noise on both. -/
lemma loss_le {b z : Coeff} {T U : Finset Node} {L : ℝ}
    (h : ∑ I ∈ T, (b I + z I)^2 ≤ ∑ I ∈ U, (b I + z I)^2) (hT : ∑ I ∈ T, z I ^ 2 ≤ L) (hU : ∑ I ∈ U, z I ^ 2 ≤ L) :
    ∑' I, ENNReal.ofReal (((if I ∈ U then b I + z I else 0) - b I)^2) ≤
      5 * (∑' I, if I ∈ T then 0 else ENNReal.ofReal (b I ^ 2)) + ENNReal.ofReal (7 * L) := by
  set B := ∑' I, if I ∈ T then 0 else ENNReal.ofReal (b I ^ 2) with hB
  have s1 : ∑ I ∈ T ∩ U, (b I + z I)^2 + ∑ I ∈ T \ U, (b I + z I)^2 = ∑ I ∈ T, (b I + z I)^2 :=
    Finset.sum_inter_add_sum_sdiff T U _
  have s2 : ∑ I ∈ U ∩ T, (b I + z I)^2 + ∑ I ∈ U \ T, (b I + z I)^2 = ∑ I ∈ U, (b I + z I)^2 :=
    Finset.sum_inter_add_sum_sdiff U T _
  rw [Finset.inter_comm] at s2
  have p1 : ∑ I ∈ T \ U, b I ^ 2 ≤ 2 * ∑ I ∈ T \ U, (b I + z I)^2 + 2 * ∑ I ∈ T \ U, z I ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun I _ => by nlinarith [sq_nonneg (b I + 2 * z I)]
  have p2 : ∑ I ∈ U \ T, (b I + z I)^2 ≤ 2 * ∑ I ∈ U \ T, b I ^ 2 + 2 * ∑ I ∈ U \ T, z I ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun I _ => by nlinarith [sq_nonneg (b I - z I)]
  have p3 : ∑ I ∈ T \ U, z I ^ 2 ≤ ∑ I ∈ T, z I ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _
  have p4 : ∑ I ∈ U \ T, z I ^ 2 ≤ ∑ I ∈ U, z I ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _
  have key : ∑ I ∈ U, z I ^ 2 + ∑ I ∈ T \ U, b I ^ 2 ≤ 4 * ∑ I ∈ U \ T, b I ^ 2 + 7 * L := by linarith
  have hUB : ENNReal.ofReal (∑ I ∈ U \ T, b I ^ 2) ≤ B := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine (Finset.sum_le_sum fun I hI => ?_).trans (sum_le_tsum (U \ T))
    rw [ite_eq_right (Finset.mem_sdiff.1 hI).2]
  have ht : ∀ I, ENNReal.ofReal (((if I ∈ U then b I + z I else 0) - b I)^2) ≤
      (if I ∈ T then 0 else ENNReal.ofReal (b I ^ 2)) + ((if I ∈ U then ENNReal.ofReal (z I ^ 2) else 0) +
        if I ∈ T \ U then ENNReal.ofReal (b I ^ 2) else 0) := fun I => by
    by_cases h1 : I ∈ U <;> by_cases h2 : I ∈ T <;> simp [h1, h2]
  have hf : ∀ (S : Finset Node) (f : Node → ℝ), (∀ I, 0 ≤ f I) →
      ∑' I, (if I ∈ S then ENNReal.ofReal (f I) else 0) = ENNReal.ofReal (∑ I ∈ S, f I) := fun S f h0 => by
    rw [tsum_eq_sum (s := S) fun I hI => ite_eq_right hI, ENNReal.ofReal_sum_of_nonneg fun I _ => h0 I]
    exact Finset.sum_congr rfl fun I hI => ite_eq_left hI
  calc _ ≤ _ := tsum_le_tsum ht
    _ = B + ENNReal.ofReal (∑ I ∈ U, z I ^ 2 + ∑ I ∈ T \ U, b I ^ 2) := by
        rw [tsum_add, tsum_add, hf U _ fun _ => sq_nonneg _, hf (T \ U) _ fun _ => sq_nonneg _,
          ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ B + (4 * B + ENNReal.ofReal (7 * L)) := by
        gcongr
        refine (ENNReal.ofReal_le_ofReal key).trans (ENNReal.ofReal_add_le.trans ?_)
        gcongr
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        gcongr
    _ = _ := by ring

/-- The estimator for trees with at most k nodes. -/
lemma exists_estimator (k : ℕ) : ∃ m : Coeff → Coeff, Measurable m ∧ ∀ (b : Coeff) (T : Finset Node), IsTree T →
    T.card ≤ k → risk 1 m b ≤ 5 * (∑' I, if I ∈ T then 0 else ENNReal.ofReal (b I ^ 2)) + ENNReal.ofReal (58.8 * k + 56) := by
  classical
  let S := (words k).powerset.filter fun T => IsTree T ∧ T.card ≤ k
  have hS : ∀ T, T ∈ S ↔ IsTree T ∧ T.card ≤ k := fun T => by
    simp only [S, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨tree_subset_words h.1 h.2, h⟩⟩
  obtain ⟨U, h1, h2, h3⟩ := exists_largest (S := S) ⟨∅, (hS _).2 (by simp [IsTree])⟩
    (g := fun (T : Finset Node) (y : Coeff) => ∑ I ∈ T, y I ^ 2) fun T => by fun_prop
  refine ⟨fun y I => if I ∈ U y then y I else 0, Measurable.of_eval fun I => ?_, fun b T hT hk => ?_⟩
  · refine Measurable.ite ?_ (measurable_pi_apply I) measurable_const
    have : {y | I ∈ U y} = ⋃ T ∈ S.filter (I ∈ ·), {y | U y = T} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
      exact ⟨fun h => ⟨U y, ⟨h1 y, h⟩, rfl⟩, fun ⟨T, h, e⟩ => by rw [e]; exact h.2⟩
    rw [this]
    exact Finset.measurableSet_biUnion _ fun T _ => h3 T
  · have hz : ∀ z : Coeff, ∑' I, ENNReal.ofReal (((if I ∈ U (fun J => b J + 1 * z J) then b I + 1 * z I else 0) - b I)^2) ≤
        5 * (∑' I, if I ∈ T then 0 else ENNReal.ofReal (b I ^ 2)) +
          (ENNReal.ofReal (58.8 * k) + 28 * ENNReal.ofReal (allTrees k z)) := fun z => by
      have hU := (hS _).1 (h1 fun J => b J + 1 * z J)
      have h4 := h2 (fun J => b J + 1 * z J) T ((hS T).2 ⟨hT, hk⟩)
      simp only [one_mul] at hU h4 ⊢
      refine (loss_le h4 (noise_le hT (tree_subset_words hT hk) hk z)
        (noise_le hU.1 (tree_subset_words hU.1 hU.2) hU.2 z)).trans ?_
      gcongr
      rw [show 7 * (8.4 * (k:ℝ) + 4 * allTrees k z) = 58.8 * k + 28 * allTrees k z by ring]
      refine ENNReal.ofReal_add_le.trans ?_
      rw [ENNReal.ofReal_mul (p := 28) (by norm_num), ENNReal.ofReal_ofNat]
    refine (lintegral_mono hz).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_add_left measurable_const,
      lintegral_const, lintegral_const, measure_univ, mul_one, mul_one]
    gcongr
    rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
    gcongr
    rw [lintegral_const_mul _ (by fun_prop)]
    refine (mul_le_mul_right (lintegral_allTrees k) _).trans_eq ?_
    rw [ENNReal.ofReal_ofNat]; norm_num

/-- **The upper bound**, for noise of size 1. -/
theorem upper_one (Θ : Set Coeff) : minimaxRisk 1 Θ ≤ 184 * ⨆ b ∈ Θ, treeCost 1 b := by
  set a := ⨆ b ∈ Θ, treeCost 1 b with ha
  have hle : ∀ b ∈ Θ, treeCost 1 b ≤ a := fun b hb => le_iSup₂_of_le b hb le_rfl
  rcases lt_or_ge a 1 with h1 | h1
  · refine (iInf₂_le (fun _ => 0) measurable_const).trans (iSup₂_le fun b hb => ?_)
    have h : min (∑' I, ENNReal.ofReal (b I ^ 2)) 1 ≤ treeCost 1 b := le_iInf₂ fun T _ => by
      rcases T.eq_empty_or_nonempty with rfl | hT
      · simp
      · refine (min_le_right _ _).trans (le_add_left ?_)
        simpa using Finset.one_le_card.2 hT
    have h2 : ∑' I, ENNReal.ofReal (b I ^ 2) ≤ a :=
      ((min_le_iff.1 (h.trans (hle b hb))).resolve_right (not_le.2 h1))
    have h3 : risk 1 (fun _ => 0) b = ∑' I, ENNReal.ofReal (b I ^ 2) := by simp [risk]
    rw [h3]
    exact h2.trans (le_mul_of_one_le_left' (by norm_num))
  · rcases eq_or_ne a ∞ with h | h
    · simp [h]
    lift a to NNReal using h with r hr
    have hr1 : (1:ℝ) ≤ r := by exact_mod_cast h1
    obtain ⟨m, hm, H⟩ := exists_estimator ⌊2 * (r:ℝ)⌋₊
    refine (iInf₂_le m hm).trans (iSup₂_le fun b hb => ?_)
    have h2 : treeCost 1 b < 2 * r := (hle b hb).trans_lt (by
      have : r < 2 * r := by
        have : (r:ℝ) < 2 * r := by linarith
        exact_mod_cast this
      exact_mod_cast this)
    simp only [treeCost, iInf_lt_iff] at h2
    obtain ⟨T, hT, h2⟩ := h2
    have h3 : (T.card : ℝ≥0∞) ≤ 2 * r := by
      refine le_trans ?_ h2.le
      simp
    have h3' : (T.card : ℝ) ≤ 2 * r := by exact_mod_cast h3
    refine (H b T hT (Nat.le_floor h3')).trans ?_
    have h4 : ENNReal.ofReal (58.8 * ⌊2 * (r:ℝ)⌋₊ + 56) ≤ ENNReal.ofReal (173.6 * r) := ENNReal.ofReal_le_ofReal (by
      have := Nat.floor_le (by positivity : 0 ≤ 2 * (r:ℝ))
      linarith)
    calc _ ≤ 5 * (2 * (r : ℝ≥0∞)) + ENNReal.ofReal (173.6 * r) := by
          gcongr; exact le_self_add.trans h2.le
      _ = ENNReal.ofReal (5 * (2 * r) + 173.6 * r) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_mul (by norm_num)]; simp
      _ ≤ ENNReal.ofReal (184 * r) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; simp

end SampleTree
