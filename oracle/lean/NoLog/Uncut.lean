import NoLog.Pairs
import Survey.PoleOrder

/-! # A tree that does not cut the pairs

A pair is an interval of length 2^(-m-1) in [1/2,1) on which `pairs g (m+1)` is 2g on the left half and 0 on the right
half. Each constant loses at least g² 2^(-m-1) there. A pair with a small mean count is often not cut. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace NoLog
open Survey OracleCount

variable {g : ℝ} {m n k : ℕ}

/-- An interval that a tree does not cut lies in one of its bins. -/
theorem in_bin {T : Finset (ℕ × ℕ)} (j k : ℕ) (hk : k < 2^j) (h : (j,k) ∉ T) :
    ∃ e ∈ treeBins T, e.1 ≤ (dyad (j,k)).1 ∧ (dyad (j,k)).2 ≤ e.2 := by
  classical
  induction j generalizing k with
  | zero =>
    obtain rfl : k = 0 := by simpa using hk
    exact ⟨dyad (0,0), Finset.mem_image.2 ⟨(0,0), Finset.mem_sdiff.2 ⟨Finset.mem_insert_self _ _, h⟩, rfl⟩, le_rfl, le_rfl⟩
  | succ j ih =>
    by_cases hp : (j, k/2) ∈ T
    · refine ⟨dyad (j+1,k), Finset.mem_image.2 ⟨(j+1,k), Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem ?_, h⟩, rfl⟩, le_rfl, le_rfl⟩
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
      · exact .inl ⟨_, hp, by simp [leftHalf]⟩
      · exact .inr ⟨_, hp, by simp only [rightHalf, Prod.mk.injEq, true_and]; omega⟩
    · obtain ⟨e, he, h1, h2⟩ := ih (k/2) (by rw [pow_succ] at hk; omega) hp
      have a1 : 2 * ((k/2 : ℕ):ℝ) ≤ k := by exact_mod_cast (by omega : 2*(k/2) ≤ k)
      have a2 : (k:ℝ) + 1 ≤ 2 * (((k/2 : ℕ):ℝ) + 1) := by exact_mod_cast (by omega : k + 1 ≤ 2*(k/2+1))
      refine ⟨e, he, h1.trans ?_, le_trans ?_ h2⟩
      · simp only [dyad]; rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]; nlinarith [pow_pos (two_pos (α := ℝ)) j]
      · simp only [dyad]; rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]; nlinarith [pow_pos (two_pos (α := ℝ)) j]

/-- The place of a pair. -/
lemma pair_place (hk : 2^m ≤ k) (hk2 : k < 2^(m+1)) : 1/2 ≤ (dyad (m+1,k)).1 ∧ (dyad (m+1,k)).2 ≤ 1 := by
  have h1 : (2:ℝ)^m ≤ k := by exact_mod_cast hk
  have h2 : (k:ℝ) + 1 ≤ 2^(m+1) := by exact_mod_cast hk2
  constructor
  · simp only [dyad]; rw [div_le_div_iff₀ two_pos (by positivity), pow_succ]; linarith
  · simp only [dyad]; rwa [div_le_one (by positivity)]

/-- The integral of a function of the density over a pair. -/
lemma pair_int (φ : ℝ → ℝ≥0∞) (hk : 2^m ≤ k) :
    ∫⁻ x in Ico (dyad (m+1,k)).1 (dyad (m+1,k)).2, φ (pairs g (m+1) x) =
      (φ (2*g) + φ 0) * ENNReal.ofReal (1/2^(m+2)) := by
  have hP : (0:ℝ) < 2^(m+2) := by positivity
  have e1 : (dyad (m+1,k)).1 = (2*k:ℝ)/2^(m+2) := by simp only [dyad]; rw [pow_succ _ (m+1)]; field_simp
  have e2 : (dyad (m+1,k)).2 = (2*k+2:ℝ)/2^(m+2) := by simp only [dyad]; rw [pow_succ _ (m+1)]; field_simp
  have h1 : (2:ℝ)^m ≤ k := by exact_mod_cast hk
  have hh : 1/2 ≤ (2*k:ℝ)/2^(m+2) := by rw [div_le_div_iff₀ two_pos hP, pow_add]; linarith
  have l1 : (2*k:ℝ)/2^(m+2) ≤ (2*k+1)/2^(m+2) := by gcongr; linarith
  have l2 : (2*k+1:ℝ)/2^(m+2) ≤ (2*k+2)/2^(m+2) := by gcongr; linarith
  have f1 : ∀ x ∈ Ico ((2*k:ℝ)/2^(m+2)) ((2*k+1)/2^(m+2)), pairs g (m+1) x = 2*g := fun x ⟨a, b⟩ => by
    rw [div_le_iff₀ hP] at a; rw [lt_div_iff₀ hP] at b
    have : ⌊2^(m+1+1) * x⌋ = 2*(k:ℤ) := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [pairs, ite_eq_right (by rw [not_lt]; exact hh.trans ((div_le_iff₀ hP).2 a)), alt, this, ite_eq_left (by simp)]
  have f2 : ∀ x ∈ Ico ((2*k+1:ℝ)/2^(m+2)) ((2*k+2)/2^(m+2)), pairs g (m+1) x = 0 := fun x ⟨a, b⟩ => by
    have a' := a
    rw [div_le_iff₀ hP] at a; rw [lt_div_iff₀ hP] at b
    have : ⌊2^(m+1+1) * x⌋ = 2*(k:ℤ)+1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [pairs, ite_eq_right (by rw [not_lt]; exact hh.trans (l1.trans a')), alt, this, ite_eq_right (by simp)]
  rw [e1, e2, ← Ico_union_Ico_eq_Ico l1 l2, lintegral_union measurableSet_Ico
    (by rw [Ico_disjoint_Ico]; simp [l1, l2]),
    show ∫⁻ x in Ico ((2*k:ℝ)/2^(m+2)) ((2*k+1)/2^(m+2)), φ (pairs g (m+1) x) =
      ∫⁻ _ in Ico ((2*k:ℝ)/2^(m+2)) ((2*k+1)/2^(m+2)), φ (2*g) from
      setLIntegral_congr_fun measurableSet_Ico fun x hx => by simp only [f1 x hx],
    show ∫⁻ x in Ico ((2*k+1:ℝ)/2^(m+2)) ((2*k+2)/2^(m+2)), φ (pairs g (m+1) x) =
      ∫⁻ _ in Ico ((2*k+1:ℝ)/2^(m+2)) ((2*k+2)/2^(m+2)), φ 0 from
      setLIntegral_congr_fun measurableSet_Ico fun x hx => by simp only [f2 x hx],
    setLIntegral_const, setLIntegral_const, Real.volume_Ico, Real.volume_Ico, add_mul]
  congr 3 <;> ring

/-- The loss of a constant on a pair. -/
lemma pair_loss (v : ℝ) (hk : 2^m ≤ k) : ENNReal.ofReal (g^2/2^(m+1)) ≤
    ∫⁻ x in Ico (dyad (m+1,k)).1 (dyad (m+1,k)).2, ENNReal.ofReal ((v - pairs g (m+1) x)^2) := by
  rw [pair_int (fun y => ENNReal.ofReal ((v-y)^2)) hk, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ _ (m+1)]
  have : 0 ≤ ((v-2*g)^2 + (v-0)^2 - 2*g^2) * 2^(m+1) :=
    mul_nonneg (by nlinarith [sq_nonneg (v-g)]) (by positivity)
  nlinarith

/-- The mass of a pair. -/
lemma pair_mass (h0 : 0 ≤ g) (hk : 2^m ≤ k) (hk2 : k < 2^(m+1)) :
    law (Icc 0 1) (pairs g (m+1)) (Ico (dyad (m+1,k)).1 (dyad (m+1,k)).2) = ENNReal.ofReal (g/2^(m+1)) := by
  obtain ⟨a, b⟩ := pair_place hk hk2
  rw [law, withDensity_apply _ measurableSet_Ico, Measure.restrict_restrict_of_subset
    (Ico_subset_Icc_self.trans (Icc_subset_Icc (by linarith) b)), pair_int (fun y => ENNReal.ofReal y) hk, ENNReal.ofReal_zero,
    add_zero, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [pow_succ _ (m+1)]; field_simp

/-- Markov's inequality for a count. -/
theorem few {f : ℝ → ℝ} [IsProbabilityMeasure (law (Icc 0 1) f)] (e : ℝ × ℝ) {t : ℝ} (ht : 0 < t)
    (h : n * law (Icc 0 1) f (Ico e.1 e.2) ≤ ENNReal.ofReal (t/2)) : 1/2 ≤ samples f n {X | (count X e : ℝ) < t} := by
  have : IsProbabilityMeasure (samples f n) := by unfold samples; infer_instance
  have hm := measurable_count (n := n) e
  have hE : MeasurableSet {X : Sample n | (count X e : ℝ) < t} :=
    measurableSet_lt (measurable_from_nat.comp hm) measurable_const
  have h2 : samples f n {X | (count X e : ℝ) < t}ᶜ ≤ 1/2 := by
    have h3 := mul_meas_ge_le_lintegral (μ := samples f n) (f := fun X => (count X e : ℝ≥0∞))
      (measurable_from_nat.comp hm) (ENNReal.ofReal t)
    rw [count_mean] at h3
    have e : ({X : Sample n | (count X e : ℝ) < t}ᶜ : Set (Sample n)) = {X | ENNReal.ofReal t ≤ (count X e : ℝ≥0∞)} := by
      ext X
      rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, not_lt, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)]
    rw [e]
    have hk0 : ENNReal.ofReal t ≠ 0 := by simpa using ht
    rw [← ENNReal.mul_le_mul_iff_right hk0 ENNReal.ofReal_ne_top]
    refine (h3.trans h).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul, one_div, mul_comm]
  rw [ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) (prob_add_prob_compl (μ := samples f n) hE)]
  refine le_trans (ENNReal.le_sub_of_add_le_right (by norm_num) ?_) (tsub_le_tsub_left h2 1)
  rw [ENNReal.add_halves]

/-- **The loss of trees with a floor.** If a pair has mean count at most t/2, and no interval with fewer than t observations
is cut, the mean loss is at least g²/4. -/
theorem floor_loss (h0 : 0 ≤ g) (h1 : g ≤ 1) {t : ℝ} (ht : 0 < t) (hmt : n * (g/2^(m+1)) ≤ t/2)
    {B : Sample n → Survey.Bins} (hB : ∀ X, ∃ T, CutTree n T ∧ (∀ i ∈ T, t ≤ count X (dyad i)) ∧ B X = treeBins T) :
    ENNReal.ofReal (g^2/4) ≤
      ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B X) x - pairs g (m+1) x)^2)) ∂samples (pairs g (m+1)) n := by
  classical
  have hS : SqDens (pairs g (m+1)) := ⟨.of_bd (pairs_bd h0 h1 _), fun x => (pairs_mem h0 h1 x).1, pairs_avg h0 h1 m⟩
  have := hS.prob
  set f := pairs g (m+1) with hf
  set A := Finset.Ico (2^m) (2^(m+1)) with hA
  set I : ℕ → Set ℝ := fun k => Ico (dyad (m+1,k)).1 (dyad (m+1,k)).2 with hI
  set E : ℕ → Set (Sample n) := fun k => {X | (count X (dyad (m+1,k)) : ℝ) < t} with hE
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    measurableSet_lt (measurable_from_nat.comp (measurable_count _)) measurable_const
  have hdis : (A : Set ℕ).PairwiseDisjoint I := by
    intro a _ b _ hab
    have key : ∀ a b : ℕ, a < b → (dyad (m+1,a)).2 ≤ (dyad (m+1,b)).1 := fun a b h => by
      simp only [dyad]; gcongr; exact_mod_cast h
    change Disjoint (I a) (I b)
    rw [Set.disjoint_left]
    rintro x ⟨a1, a2⟩ ⟨b1, b2⟩
    rcases lt_or_gt_of_ne hab with h | h
    · linarith [key _ _ h]
    · linarith [key _ _ h]
  have hlow : ∀ X, ∑ k ∈ A, (E k).indicator (fun _ => ENNReal.ofReal (g^2/2^(m+1))) X ≤
      ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B X) x - f x)^2) := fun X => by
    obtain ⟨T, hT, hTt, hBT⟩ := hB X
    have hP : FreePartition (treeBins T) := PrunedTree.IsTree.partition hT
    have hsub : (⋃ k ∈ A, I k) ⊆ Icc (0:ℝ) 1 := iUnion₂_subset fun k hk => by
      obtain ⟨a, b⟩ := pair_place (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2
      exact Ico_subset_Icc_self.trans (Icc_subset_Icc (by linarith) b)
    refine le_trans ?_ (lintegral_mono_set hsub)
    rw [lintegral_biUnion_finset hdis fun k _ => measurableSet_Ico]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨k1, k2⟩ := Finset.mem_Ico.1 hk
    by_cases hX : X ∈ E k
    · rw [indicator_of_mem hX]
      have hn : (m+1,k) ∉ T := fun hc => absurd (hTt _ hc) (not_le.2 hX)
      obtain ⟨e, he, e1, e2⟩ := in_bin _ _ k2 hn
      refine (pair_loss (g := g) (sampleHeight X e.1 e.2) k1).trans_eq ?_
      refine setLIntegral_congr_fun measurableSet_Ico fun x hx => ?_
      rw [hBT, hist_eq, hP.histogram_eq X he ⟨e1.trans hx.1, hx.2.trans_le e2⟩]
    · rw [indicator_of_notMem hX]; exact bot_le
  refine le_trans ?_ (lintegral_mono hlow)
  rw [lintegral_finsetSum _ fun k _ => measurable_const.indicator (hEm k)]
  have hone : ∀ k ∈ A, ENNReal.ofReal (g^2/2^(m+1)) * (1/2) ≤
      ∫⁻ X, (E k).indicator (fun _ => ENNReal.ofReal (g^2/2^(m+1))) X ∂samples f n := fun k hk => by
    rw [lintegral_indicator_const (hEm k)]
    refine mul_le_mul_right (few _ ht ?_) _
    rw [pair_mass h0 (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg]
    exact ENNReal.ofReal_le_ofReal hmt
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hone)
  rw [Finset.sum_const, Nat.card_Ico, show 2^(m+1) - 2^m = 2^m by rw [pow_succ]; omega, nsmul_eq_mul,
    show (1/2:ℝ≥0∞) = ENNReal.ofReal (1/2) by rw [ENNReal.ofReal_div_of_pos two_pos]; norm_num,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; push_cast; field_simp; ring

end NoLog
