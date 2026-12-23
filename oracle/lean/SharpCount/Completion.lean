module

public import SharpCount.Basic
public import BorelCounts.Enumerate
public import BorelCounts.BlockCompare
import Mathlib.Tactic

/-! # Up-crossings and interior zeros of the count gap

On an occupied bin the fitted count is continuous and strictly increasing, and it agrees with the
empirical count at both ends. So there is at least one up-crossing, and between two up-crossings
the gap has a zero inside the bin. The completed partition in `CompletionSplit.lean` has a knot
at every such zero. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {G : ℝ → ℝ} {l r x y : ℝ}

/-! ### Counts -/

theorem mul_leftCDF (X : Fin n → ℝ) (x : ℝ) : n * leftCDF X x = countLt X x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [countLt]
  · rw [leftCDF, mul_div_cancel₀ _ (by positivity), Finset.sum_boole]; rfl

theorem countLt_mono (X : Fin n → ℝ) (h : x ≤ y) : countLt X x ≤ countLt X y :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h' => lt_of_lt_of_le h' h)

theorem countLt_le (X : Fin n → ℝ) (x : ℝ) : countLt X x ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- The mass of a bin is a difference of counts. -/
theorem mul_sampleMass (X : Fin n → ℝ) (h : l ≤ r) :
    n * sampleMass X l r = (countLt X r : ℝ) - countLt X l := by
  rw [sampleMass_eq X h, mul_sub, mul_leftCDF, mul_leftCDF]

/-- An occupied bin adds at least one to the count. -/
theorem countLt_lt (hlr : l ≤ r) (h : 0 < sampleMass X l r) : countLt X l < countLt X r := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sampleMass] at h
    · exact hn
  have h1 : 0 < (n:ℝ) * sampleMass X l r := mul_pos (by exact_mod_cast hn) h
  rw [mul_sampleMass X hlr, sub_pos] at h1
  exact_mod_cast h1

theorem sampleMass_pos_iff (hlr : l ≤ r) : 0 < sampleMass X l r ↔ countLt X l < countLt X r := by
  refine ⟨countLt_lt hlr, fun h => ?_⟩
  have h1 : 0 < (n:ℝ) * sampleMass X l r := by
    rw [mul_sampleMass X hlr, sub_pos]; exact_mod_cast h
  exact pos_of_mul_pos_right h1 n.cast_nonneg

/-- The last observation before y. -/
theorem prev_obs {i : Fin n} (h : X i < y) :
    ∃ q, X i ≤ X q ∧ X q < y ∧ ∀ k, X q < X k → y ≤ X k := by
  obtain ⟨q, hq, hm⟩ := Finset.exists_max_image (Finset.univ.filter fun k => X k < y) X
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  refine ⟨q, hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), (Finset.mem_filter.mp hq).2,
    fun k hk => ?_⟩
  by_contra! hlt
  exact hk.not_ge (hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))

/-- Without ties the count goes up by one at each observation. -/
theorem countLt_step (hi : Function.Injective X) {q : Fin n} (h : X q < y)
    (hno : ∀ k, X q < X k → y ≤ X k) : countLt X y = countLt X (X q) + 1 := by
  classical
  have : (Finset.univ.filter fun k => X k < y) =
      insert q (Finset.univ.filter fun k => X k < X q) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hk
      rcases lt_trichotomy (X k) (X q) with h1 | h1 | h1
      · exact Or.inr h1
      · exact Or.inl (hi h1)
      · exact absurd hk (hno k h1).not_gt
    · rintro (rfl | hk)
      · exact h
      · exact hk.trans h
  unfold countLt
  rw [this, Finset.card_insert_of_notMem (by simp)]

/-- If the count goes up on an interval then the interval has an observation. -/
theorem exists_obs (h : countLt X l < countLt X r) : ∃ i, X i ∈ Ico l r := by
  by_contra! hno
  refine h.not_ge (Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => ?_))
  by_contra hl
  exact hno i ⟨not_lt.mp hl, hi⟩

/-! ### Crossings of an increasing fitted count -/

/-- A strictly increasing fitted count that agrees with the empirical count at both ends is
passed by it at some observation. -/
theorem exists_up (hi : Function.Injective X) (hG : StrictMonoOn G (Icc l r))
    (h0 : G l = countLt X l) (h1 : G r = countLt X r) (hc : countLt X l < countLt X r) :
    ∃ i, X i ∈ Ico l r ∧ (countLt X (X i) : ℝ) ≤ G (X i) ∧ G (X i) < countLt X (X i) + 1 := by
  obtain ⟨j, hj⟩ := exists_obs hc
  have hlr : l < r := hj.1.trans_lt hj.2
  have hmem {i : Fin n} (h : X i ∈ Ico l r) : X i ∈ Icc l r := Ico_subset_Icc_self h
  let S := Finset.univ.filter fun i => X i ∈ Ico l r ∧ G (X i) < countLt X (X i) + 1
  have hS : S.Nonempty := by
    obtain ⟨q, h2, h3, h4⟩ := prev_obs hj.2
    have hq : X q ∈ Ico l r := ⟨hj.1.trans h2, h3⟩
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, ?_⟩⟩
    have h5 := hG (hmem hq) ⟨hlr.le, le_rfl⟩ h3
    rw [h1, countLt_step hi h3 h4] at h5
    push_cast at h5; exact h5
  obtain ⟨i, hiS, hmin⟩ := Finset.exists_min_image S X hS
  obtain ⟨-, him, hup⟩ := Finset.mem_filter.mp hiS
  refine ⟨i, him, ?_, hup⟩
  by_contra! hlt
  have h2 : countLt X l < countLt X (X i) := by
    have := hG.monotoneOn ⟨le_rfl, hlr.le⟩ (hmem him) him.1
    rw [h0] at this
    exact_mod_cast this.trans_lt hlt
  obtain ⟨k, hk⟩ := exists_obs h2
  obtain ⟨q, h3, h4, h5⟩ := prev_obs hk.2
  have hq : X q ∈ Ico l r := ⟨hk.1.trans h3, h4.trans him.2⟩
  have h6 := hG (hmem hq) (hmem him) h4
  have h7 := countLt_step hi h4 h5
  have h8 : G (X q) < countLt X (X q) + 1 := by
    refine h6.trans (hlt.trans_eq ?_); rw [h7]; push_cast; rfl
  exact h4.not_ge (hmin q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, h8⟩))

/-- Between two up-crossings the two counts agree at some point. -/
theorem zero_between (hi : Function.Injective X) (hcont : ContinuousOn G (Icc l r))
    {i j : Fin n} (him : X i ∈ Ico l r) (hjm : X j ∈ Ico l r)
    (hij : X i < X j) (hiu : G (X i) < countLt X (X i) + 1)
    (hju : (countLt X (X j) : ℝ) ≤ G (X j)) :
    ∃ z ∈ Ioo l r, G z = countLt X z := by
  let S := Finset.univ.filter fun k => X k ∈ Ioo (X i) r ∧ (countLt X (X k) : ℝ) ≤ G (X k)
  obtain ⟨p, hpS, hmin⟩ := Finset.exists_min_image S X
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hij, hjm.2⟩, hju⟩⟩
  obtain ⟨-, hpm, hpu⟩ := Finset.mem_filter.mp hpS
  obtain ⟨q, h3, h4, h5⟩ := prev_obs hpm.1
  have hqG : G (X q) < countLt X (X q) + 1 := by
    rcases h3.eq_or_lt with h | h
    · rw [← h]; exact hiu
    · by_contra! hle
      exact h4.not_ge (hmin q (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨h, h4.trans hpm.2⟩, by linarith⟩))
  have h7 := countLt_step hi h4 h5
  have hql : l ≤ X q := him.1.trans h3
  have hsub : Icc (X q) (X p) ⊆ Icc l r := Icc_subset_Icc hql hpm.2.le
  obtain ⟨z, hz, hzG⟩ := intermediate_value_Icc h4.le (hcont.mono hsub)
    (show (countLt X (X p) : ℝ) ∈ Icc (G (X q)) (G (X p)) from
      ⟨by rw [h7]; push_cast; exact hqG.le, hpu⟩)
  have hqz : X q < z := by
    refine hz.1.lt_of_ne fun h => ?_
    rw [← h, h7] at hzG; push_cast at hzG; linarith
  refine ⟨z, ⟨hql.trans_lt hqz, hz.2.trans_lt hpm.2⟩, ?_⟩
  rw [hzG, h7, countLt_step hi hqz fun k hk => hz.2.trans (h5 k hk)]

/-! ### The gap on one bin -/

/-- The gap only depends on the histogram. -/
theorem gap_congr (h : ∀ z ∈ Ico (0:ℝ) 1, histogram X C z = histogram X B z)
    (hx : x ∈ Icc (0:ℝ) 1) : gap X C x = gap X B x := by
  unfold gap
  congr 2
  rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun z hz => h z ⟨hz.1, hz.2.trans_le hx.2⟩

/-- Fitted count on the bin with ends l and r. -/
def binCount (X : Fin n → ℝ) (l r x : ℝ) : ℝ := countLt X l + (x - l) * (n * sampleHeight X l r)

theorem gap_bin (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) {e : ℝ × ℝ} (he : e ∈ B)
    (hx : x ∈ Icc e.1 e.2) : gap X B x = countLt X x - binCount X e.1 e.2 x := by
  rw [gap, hB.integral_eq_fittedCDF hX he hx, mul_sub, mul_leftCDF, fittedCDF, mul_add,
    mul_leftCDF, binCount]
  ring

theorem binCount_left (X : Fin n → ℝ) (l r : ℝ) : binCount X l r l = countLt X l := by
  simp [binCount]

theorem binCount_right (X : Fin n → ℝ) (h : l < r) : binCount X l r r = countLt X r := by
  have h1 := mul_sampleMass X h.le
  have h2 := (sub_pos.mpr h).ne'
  have h3 : (r - l) * (n * sampleHeight X l r) = n * sampleMass X l r := by
    unfold sampleHeight; field_simp
  rw [binCount, h3, h1]; ring

theorem binCount_strict (h : 0 < sampleMass X l r) (hlr : l < r) :
    StrictMono (binCount X l r) := by
  have hn : 0 < (n:ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sampleMass] at h
    · exact_mod_cast hn
  have h1 : 0 < n * sampleHeight X l r := mul_pos hn (div_pos h (sub_pos.mpr hlr))
  intro a b hab
  unfold binCount
  nlinarith

theorem binCount_cont (X : Fin n → ℝ) (l r : ℝ) : Continuous (binCount X l r) := by
  unfold binCount; fun_prop

/-- The two counts agree at every knot. -/
theorem gap_knot (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) {e : ℝ × ℝ} (he : e ∈ B) :
    gap X B e.1 = 0 ∧ gap X B e.2 = 0 := by
  have hlr := (hB.proper e he).2.1
  rw [gap_bin hB hX he ⟨le_rfl, hlr.le⟩, gap_bin hB hX he ⟨hlr.le, le_rfl⟩, binCount_left,
    binCount_right X hlr]
  simp

/-- The gap is constant zero on an empty bin. -/
theorem gap_empty (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) {e : ℝ × ℝ} (he : e ∈ B)
    (h : ¬ 0 < sampleMass X e.1 e.2) (hx : x ∈ Icc e.1 e.2) : gap X B x = 0 := by
  have hlr := (hB.proper e he).2.1
  rw [sampleMass_pos_iff hlr.le, not_lt] at h
  have h1 := countLt_mono X hx.1
  have h2 := countLt_mono X hx.2
  have h3 : countLt X e.1 = countLt X e.2 := by omega
  have h4 : (n:ℝ) * sampleHeight X e.1 e.2 = 0 := by
    rw [sampleHeight, ← mul_div_assoc, mul_sampleMass X hlr.le, h3, sub_self, zero_div]
  rw [gap_bin hB hX he hx, binCount, h4, mul_zero, add_zero, show countLt X x = countLt X e.1 by
    omega, sub_self]

/-- Every occupied bin contains an up-crossing. -/
theorem bin_exists_up (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) (hi : Function.Injective X)
    {e : ℝ × ℝ} (he : e ∈ B) (ho : 0 < sampleMass X e.1 e.2) :
    ∃ i, X i ∈ Ico e.1 e.2 ∧ gap X B (X i) ∈ Ioc (-1:ℝ) 0 := by
  have hlr := (hB.proper e he).2.1
  obtain ⟨i, h1, h2, h3⟩ := exists_up hi ((binCount_strict ho hlr).strictMonoOn _)
    (binCount_left X e.1 e.2) (binCount_right X hlr) (countLt_lt hlr.le ho)
  refine ⟨i, h1, ?_⟩
  rw [gap_bin hB hX he (Ico_subset_Icc_self h1)]
  exact ⟨by linarith, by linarith⟩

/-- Two up-crossings in one bin have a zero of the gap inside the bin. -/
theorem bin_zero (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) (hi : Function.Injective X)
    {e : ℝ × ℝ} (he : e ∈ B) {i j : Fin n} (hij : i ≠ j)
    (h1 : X i ∈ Ico e.1 e.2 ∧ gap X B (X i) ∈ Ioc (-1:ℝ) 0)
    (h2 : X j ∈ Ico e.1 e.2 ∧ gap X B (X j) ∈ Ioc (-1:ℝ) 0) :
    ∃ z ∈ Ioo e.1 e.2, gap X B z = 0 := by
  wlog h : X i < X j generalizing i j
  · exact this hij.symm h2 h1 (lt_of_le_of_ne (not_lt.mp h) fun h' => hij (hi h'.symm))
  have hlr := (hB.proper e he).2.1
  have g1 := h1.2.1
  have g2 := h2.2.2
  rw [gap_bin hB hX he (Ico_subset_Icc_self h1.1)] at g1
  rw [gap_bin hB hX he (Ico_subset_Icc_self h2.1)] at g2
  obtain ⟨z, hz, h3⟩ := zero_between hi
    (binCount_cont X e.1 e.2).continuousOn h1.1 h2.1 h (by linarith) (by linarith)
  exact ⟨z, hz, by rw [gap_bin hB hX he (Ioo_subset_Icc_self hz), h3, sub_self]⟩

end OracleCount.SharpCount
