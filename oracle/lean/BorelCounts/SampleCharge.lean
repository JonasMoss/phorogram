module

public import BorelCounts.GoodEvent
public import BorelCounts.MarkedCurve
import Mathlib.Tactic

/-! One sample, one marked minimizer. Outside the irregular samples the number of bins with
`k` observations is controlled by the energy of the fit and its near time. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount
variable {n b q k : ℕ} {X : Fin n → ℝ} {B : Bins} {σ : ℝ → Bool} {η : ℝ}

theorem countIn_window (hn : 0 < n) (X : Fin n → ℝ) (a c : ℝ) :
    countIn (window n a c) (sampleTimes n X) = (obsIn (scaledObs X) a c).card := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change (∑ i, if cdf (X i) ∈ window n a c then 1 else 0) = _
  rw [obsIn, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  simp only [window, scaledObs, mem_Ioc, div_lt_iff₀ hn', le_div_iff₀ hn', mul_comm]

theorem countIn_closeSet (hn : 0 < n) (X : Fin n → ℝ) (b : ℕ) (z₀ φ d : ℝ) :
    countIn (closeSet n b z₀ φ d) (sampleTimes n X) = (closeObs (scaledObs X) b z₀ φ d).card := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change (∑ i, if cdf (X i) ∈ closeSet n b z₀ φ d then 1 else 0) = _
  rw [closeObs, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  simp only [closeSet, scaledObs, mem_iUnion, exists_prop, mem_Icc, div_le_iff₀ hn',
    le_div_iff₀ hn', mul_comm]

theorem goodCounts_of_sample (hn : 0 < n) (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1)
    (h : sampleTimes n X ∉ BadSample n q k η) :
    GoodCounts (scaledObs X) (q ^ 8) k η q ∧ ∀ j < n / q ^ 8, ∀ i ≤ q ^ 8,
      |((obsIn (scaledObs X) (j * (q ^ 8 : ℕ)) (j * (q ^ 8 : ℕ) + i)).card : ℝ) - i| ≤
        (q : ℝ) ^ 5 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [BadSample, mem_union, mem_iUnion, not_or, not_exists, exists_prop, not_and,
    Finset.mem_range, mem_ofPred_eq, not_le] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨⟨fun i => ?_, fun j hj => ?_, fun j hj p hp => ?_, fun j hj p hp => ?_⟩,
    fun j hj i hi => ?_⟩
  · have : cdf 0 < cdf (X i) := strictMonoOn_cdf ⟨le_rfl, zero_le_one⟩
      (Ioo_subset_Icc_self (hX i)) (hX i).1
    rw [show cdf 0 = 0 by norm_num [cdf]] at this
    exact mul_pos hn' this
  · have := h₁ j (Nat.lt_succ_of_le hj)
    rw [countIn_window hn] at this
    exact this.le
  · have := h₃ j hj p hp
    rw [countIn_closeSet hn] at this
    exact this.le
  · have := h₄ j hj p hp
    rwa [show batchSteps n (j * (q ^ 8 : ℕ)) (p / (q ^ 8 : ℕ)) (sampleTimes n X) =
      latticeSteps (scaledObs X) (j * (q ^ 8 : ℕ)) (p / (q ^ 8 : ℕ)) from
      funext fun i => countIn_window hn X _ _] at this
  · have := h₂ j hj i (Nat.lt_succ_of_le hi)
    rw [countIn_window hn] at this
    exact this.le

theorem scaledFit_dev (hn : 0 < n) (t : ℝ) :
    scaledFit X σ B t - t = √(n : ℝ) * markedDev X σ B (t / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [markedDev, ← mul_assoc, Real.mul_self_sqrt hn'.le, mul_sub, mul_div_cancel₀ _ hn'.ne']
  rfl

open Classical in
/-- Blocks on which the fit moves cost energy. -/
theorem moves_card (hn : 0 < n) (hb : 0 < b) {E : ℝ} (hE : HasEnergyOn (markedDev X σ B) 0 1 E) :
    (((Finset.range (n / b)).filter (Moves (scaledFit X σ B) b)).card : ℝ) ≤ (b : ℝ) ^ 3 * E := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set M := (Finset.range (n / b)).filter (Moves (scaledFit X σ B) b)
  have hex (j : M) : ∃ s t : ℝ, (j : ℕ) * b ≤ s ∧ s < t ∧ t ≤ (j : ℕ) * b + b ∧
      1 / (b : ℝ) < |(scaledFit X σ B t - t) - (scaledFit X σ B s - s)| := by
    obtain ⟨s, hs, t, ht, h⟩ := (Finset.mem_filter.mp j.2).2
    rcases lt_trichotomy s t with hlt | rfl | hlt
    · exact ⟨s, t, hs.1, hlt, ht.2, by rwa [abs_sub_comm]⟩
    · rw [sub_self, abs_zero] at h
      exact absurd h (not_lt.mpr (by positivity))
    · exact ⟨t, s, ht.1, hlt, hs.2, h⟩
  choose s t h₁ h₂ h₃ h₄ using hex
  have hfull (j : M) : ((j : ℕ) : ℝ) * b + b ≤ n := by
    have hj := Finset.mem_range.mp (Finset.mem_filter.mp j.2).1
    have : ((j : ℕ) + 1) * b ≤ n := (Nat.mul_le_mul_right b hj).trans (Nat.div_mul_le_self n b)
    have : (((j : ℕ) : ℝ) + 1) * b ≤ n := by exact_mod_cast this
    linarith
  have hd : DisjointIntervals 0 1 (fun j : M => s j / n) (fun j => t j / n) := by
    refine ⟨fun j => ?_, fun j => div_lt_div_of_pos_right (h₂ j) hn', fun j => ?_, ?_⟩
    · exact div_nonneg ((by positivity : (0 : ℝ) ≤ (j : ℕ) * b).trans (h₁ j)) hn'.le
    · exact (div_le_one hn').mpr ((h₃ j).trans (hfull j))
    · have key (i j : M) (hij : (i : ℕ) < j) : t i / n ≤ s j / n := by
        refine div_le_div_of_nonneg_right ((h₃ i).trans (le_trans ?_ (h₁ j))) hn'.le
        have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
        nlinarith
      intro i j hij
      rcases lt_or_gt_of_ne (fun h => hij (Subtype.ext h) : (i : ℕ) ≠ j) with h | h
      · exact Or.inl (key i j h)
      · exact Or.inr (key j i h)
  have hterm (j : M) : 1 / (b : ℝ) ^ 3 ≤
      (markedDev X σ B (t j / n) - markedDev X σ B (s j / n)) ^ 2 / (t j / n - s j / n) := by
    have h := h₄ j
    rw [scaledFit_dev hn, scaledFit_dev hn, ← mul_sub] at h
    set Δ := markedDev X σ B (t j / n) - markedDev X σ B (s j / n)
    have hw : 0 < t j - s j := sub_pos.mpr (h₂ j)
    have hw' : t j - s j ≤ b := by linarith [h₁ j, h₃ j]
    have hsq : (1 / (b : ℝ)) ^ 2 ≤ n * Δ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h.le 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt hn'.le] at this
    rw [← sub_div, div_div_eq_mul_div, le_div_iff₀ hw, mul_comm (Δ ^ 2)]
    refine le_trans ?_ hsq
    calc 1 / (b : ℝ) ^ 3 * (t j - s j) ≤ 1 / (b : ℝ) ^ 3 * b :=
          mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = _ := by field_simp
  have h := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j).trans (hE.bound hd)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div,
    div_le_iff₀ (by positivity), mul_comm E] at h
  exact h

/-- In a block without movement that holds a knot, the two counts stay close. -/
theorem quiet_near (hn : 0 < n) (hq : 1 ≤ q) {S : Finset ℤ} {y : ℤ → ℝ}
    (h : FitData (scaledObs X) (scaledFit X σ B) S y) {j : ℕ}
    (ho : ∀ i ≤ q ^ 8, |((obsIn (scaledObs X) (j * (q ^ 8 : ℕ)) (j * (q ^ 8 : ℕ) + i)).card : ℝ)
      - i| ≤ (q : ℝ) ^ 5)
    (hm : ¬ Moves (scaledFit X σ B) (q ^ 8) j) (hh : Holds S y (q ^ 8) j) {t : ℝ}
    (ht : t ∈ Ioc (j * (q ^ 8 : ℕ) : ℝ) (j * (q ^ 8 : ℕ) + (q ^ 8 : ℕ))) :
    |countGap (sampleTimes n X) (markedDev X σ B) (t / n)| ≤ 5 * (q : ℝ) ^ 5 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq5 : 1 ≤ (q : ℝ) ^ 5 := one_le_pow₀ hq'
  have hb1 : (1 : ℝ) ≤ (q ^ 8 : ℕ) := by push_cast; exact one_le_pow₀ hq'
  generalize hb : q ^ 8 = b at *
  set z := scaledObs X
  set a : ℝ := j * b
  have hstep {x : ℝ} (hx : x ∈ Ioc a (a + b)) :
      |(countLt z x : ℝ) - countLe z a - (x - a)| ≤ (q : ℝ) ^ 5 + 1 ∧
      |(countLe z x : ℝ) - countLe z a - (x - a)| ≤ (q : ℝ) ^ 5 + 1 := by
    obtain ⟨i, hi⟩ : ∃ i, ⌈x - a⌉₊ = i + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (by linarith [hx.1])).ne'
    have hi₁ : (i : ℝ) < x - a := by
      have := (Nat.ceil_eq_iff (by omega)).mp hi
      simpa using this.1
    have hi₂ : x - a ≤ i + 1 := by
      have := (Nat.ceil_eq_iff (by omega)).mp hi
      exact_mod_cast this.2
    have hib : i + 1 ≤ b := by
      rw [← hi]; exact Nat.ceil_le.mpr (by linarith [hx.2])
    have o₁ := abs_le.mp (ho i (by omega))
    have o₂ := abs_le.mp (ho (i + 1) hib)
    have e₁ := countLe_add z (show a ≤ a + i by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have e₂ := countLe_add z (show a ≤ a + (i + 1 : ℕ) by
      linarith [(Nat.cast_nonneg (i + 1) : (0 : ℝ) ≤ (i + 1 : ℕ))])
    have l₁ : countLe z (a + i) ≤ countLt z x := Finset.card_le_card
      (Finset.monotone_filter_right _ fun _ _ h' => lt_of_le_of_lt h' (by linarith))
    have l₂ : countLt z x ≤ countLe z x := Finset.card_le_card
      (Finset.monotone_filter_right _ fun _ _ h' => le_of_lt h')
    have l₃ : countLe z x ≤ countLe z (a + (i + 1 : ℕ)) := Finset.card_le_card
      (Finset.monotone_filter_right _ fun _ _ h' => le_trans h' (by push_cast; linarith))
    have e₁' : (countLe z (a + i) : ℝ) = countLe z a + (obsIn z a (a + i)).card := by
      exact_mod_cast e₁
    have e₂' : (countLe z (a + (i + 1 : ℕ)) : ℝ) =
      countLe z a + (obsIn z a (a + (i + 1 : ℕ))).card := by exact_mod_cast e₂
    have l₁' : (countLe z (a + i) : ℝ) ≤ countLt z x := by exact_mod_cast l₁
    have l₂' : (countLt z x : ℝ) ≤ countLe z x := by exact_mod_cast l₂
    have l₃' : (countLe z x : ℝ) ≤ countLe z (a + (i + 1 : ℕ)) := by exact_mod_cast l₃
    have c₁ : ((i + 1 : ℕ) : ℝ) = i + 1 := by push_cast; rfl
    constructor <;> rw [abs_le] <;> constructor <;> linarith [o₁.1, o₂.2]
  obtain ⟨r, hr, hy⟩ := hh
  have hx := abs_le.mp (hstep ht).1
  have hy₁ := abs_le.mp (hstep hy).1
  have hy₂ := abs_le.mp (hstep hy).2
  have r₁ : (countLt z (y r) : ℝ) ≤ r := by exact_mod_cast h.lower r hr
  have r₂ : (r : ℝ) ≤ countLe z (y r) := by exact_mod_cast h.upper r hr
  unfold Moves at hm
  push Not at hm
  have hmv := abs_le.mp (hm t ⟨ht.1.le, ht.2⟩ (y r) ⟨hy.1.le, hy.2⟩)
  rw [h.value r hr] at hmv
  have hd : 1 / (b : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hb1
  rw [markedDev_gap hn, abs_le]
  constructor <;> linarith [hmv.1, hmv.2, hx.1, hx.2, hy₁.1, hy₂.2]

open Classical in
/-- Blocks holding a knot cost near time. -/
theorem holds_card (hn : 0 < n) (hq : 1 ≤ q) {S : Finset ℤ} {y : ℤ → ℝ}
    (h : FitData (scaledObs X) (scaledFit X σ B) S y)
    (ho : ∀ j < n / q ^ 8, ∀ i ≤ q ^ 8, |((obsIn (scaledObs X) (j * (q ^ 8 : ℕ))
      (j * (q ^ 8 : ℕ) + i)).card : ℝ) - i| ≤ (q : ℝ) ^ 5) {U : ℝ}
    (hU : ∀ r, 1 ≤ r → (n : ℝ) * volume.real
      (nearTimes (sampleTimes n X) (markedDev X σ B) 0 1 r) ≤ U * r) :
    (((Finset.range (n / q ^ 8)).filter fun j => ¬ Moves (scaledFit X σ B) (q ^ 8) j ∧
      Holds S y (q ^ 8) j).card : ℝ) * (q : ℝ) ^ 3 ≤ 5 * U := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq5 : 1 ≤ (q : ℝ) ^ 5 := one_le_pow₀ hq'
  have hbe : ((q ^ 8 : ℕ) : ℝ) = (q : ℝ) ^ 8 := by push_cast; rfl
  have hb0 : (0 : ℝ) < (q ^ 8 : ℕ) := by rw [hbe]; positivity
  set M := (Finset.range (n / q ^ 8)).filter fun j => ¬ Moves (scaledFit X σ B) (q ^ 8) j ∧
      Holds S y (q ^ 8) j with hM
  let I : ℕ → Set ℝ := fun j => window n (j * (q ^ 8 : ℕ)) (j * (q ^ 8 : ℕ) + (q ^ 8 : ℕ))
  have hsub : (⋃ j ∈ M, I j) ⊆
      nearTimes (sampleTimes n X) (markedDev X σ B) 0 1 (5 * (q : ℝ) ^ 5) := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨j, hj, hx⟩ := hx
    obtain ⟨hj, hm, hh⟩ := Finset.mem_filter.mp hj
    have hj := Finset.mem_range.mp hj
    have hfull : (j : ℝ) * (q ^ 8 : ℕ) + (q ^ 8 : ℕ) ≤ n := by
      have : (j + 1) * q ^ 8 ≤ n :=
        (Nat.mul_le_mul_right _ hj).trans (Nat.div_mul_le_self n _)
      have : ((j : ℝ) + 1) * (q ^ 8 : ℕ) ≤ n := by exact_mod_cast this
      linarith
    have hx₁ : x * n ∈ Ioc (j * (q ^ 8 : ℕ) : ℝ) (j * (q ^ 8 : ℕ) + (q ^ 8 : ℕ)) :=
      ⟨(div_lt_iff₀ hn').mp hx.1, (le_div_iff₀ hn').mp hx.2⟩
    refine ⟨⟨(div_nonneg (by positivity) hn'.le).trans_lt hx.1, ?_⟩, ?_⟩
    · rw [zero_add]; exact hx.2.trans ((div_le_one hn').mpr hfull)
    · have := quiet_near hn hq h (ho j hj) hm hh hx₁
      rwa [mul_div_cancel_right₀ _ hn'.ne'] at this
  have hdis : Set.PairwiseDisjoint (↑M : Set ℕ) I := by
    have key (i j : ℕ) (hij : i < j) : Disjoint (I i) (I j) := by
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      have h₁ := hx'.1.trans_le hx.2
      rw [div_lt_div_iff_of_pos_right hn'] at h₁
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      nlinarith
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hvol : volume.real (⋃ j ∈ M, I j) = M.card * ((q ^ 8 : ℕ) / n) := by
    rw [measureReal_biUnion_finset hdis (fun j _ => window_measurable _ _ _)
      (fun j _ => by simp [I, window])]
    rw [Finset.sum_congr rfl fun j _ => show volume.real (I j) = ((q ^ 8 : ℕ) : ℝ) / n by
      simp only [I, window]
      rw [Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_right (by linarith) hn'.le),
        ← sub_div, add_sub_cancel_left]]
    simp
  have hfin : volume (nearTimes (sampleTimes n X) (markedDev X σ B) 0 1 (5 * (q : ℝ) ^ 5)) ≠ ⊤ :=
    measure_ne_top_of_subset (s := Ioc (0 : ℝ) (0 + 1)) (fun x hx => hx.1)
      (by simp : volume (Ioc (0 : ℝ) (0 + 1)) ≠ ⊤)
  have h₁ := (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) hn'.le).trans
    (hU (5 * (q : ℝ) ^ 5) (by linarith))
  rw [hvol, hbe, mul_left_comm, mul_div_cancel₀ _ hn'.ne'] at h₁
  have hq50 : 0 < (q : ℝ) ^ 5 := by linarith
  refine le_of_mul_le_mul_right ?_ hq50
  linarith [show (M.card : ℝ) * (q : ℝ) ^ 3 * (q : ℝ) ^ 5 = M.card * (q : ℝ) ^ 8 by ring]

/-- **Deviation of the bin sizes of one marked minimizer.** -/
theorem MarkedMin.size_deviation (h : MarkedMin density X σ B) (hn : 0 < n)
    (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1) (hk : 1 ≤ k) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hq : 2 ≤ q)
    (hgood : sampleTimes n X ∉ BadSample n q k η) {E U : ℝ}
    (hE : HasEnergyOn (markedDev X σ B) 0 1 E)
    (hU : ∀ r, 1 ≤ r → (n : ℝ) * volume.real
      (nearTimes (sampleTimes n X) (markedDev X σ B) 0 1 r) ≤ U * r) :
    |(markedSize X σ B k : ℝ) - borelMass k * markedOccupied X σ B| ≤
      η * markedOccupied X σ B + 9 * (q : ℝ) ^ 8 + 5 * (q : ℝ) ^ 32 * E + 55 * U / (q : ℝ) ^ 2 := by
  classical
  obtain ⟨S, y, hS, hsize, hocc⟩ := h.fitData hn hX
  obtain ⟨hg, ho⟩ := goodCounts_of_sample hn hX hgood
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hb7 : 7 ≤ q ^ 8 := le_trans (by norm_num) (Nat.pow_le_pow_left hq 8)
  have hbe : ((q ^ 8 : ℕ) : ℝ) = (q : ℝ) ^ 8 := by push_cast; rfl
  have hb7' : (7 : ℝ) ≤ (q : ℝ) ^ 8 := by rw [← hbe]; exact_mod_cast hb7
  have hd := rank_deviation hS hg hk hη hη1 hq' hb7
  have hm := moves_card (X := X) (σ := σ) (B := B) hn (by omega : 0 < q ^ 8) hE
  have hh := holds_card hn (by omega) hS ho hU
  have hocc' : (S.card : ℝ) = markedOccupied X σ B + 1 := by exact_mod_cast hocc.symm
  rw [hsize k hk]
  rw [hocc', hbe] at hd
  rw [hbe] at hm
  set a := (((Finset.range (n / q ^ 8)).filter (Moves (scaledFit X σ B) (q ^ 8))).card : ℝ)
  set c := (((Finset.range (n / q ^ 8)).filter fun j => ¬ Moves (scaledFit X σ B) (q ^ 8) j ∧
      Holds S y (q ^ 8) j).card : ℝ)
  have hE0 := hE.nonneg
  have h₁ : (3 * (q : ℝ) ^ 8 + 2) * a ≤ 5 * (q : ℝ) ^ 32 * E := by
    calc _ ≤ (5 * (q : ℝ) ^ 8) * (((q : ℝ) ^ 8) ^ 3 * E) :=
          mul_le_mul (by linarith) hm (by positivity) (by positivity)
      _ = _ := by ring
  have h₂ : 11 * (q : ℝ) * c ≤ 55 * U / (q : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show 11 * (q : ℝ) * c * (q : ℝ) ^ 2 = 11 * (c * (q : ℝ) ^ 3) by ring]
  have hp0 := borelMass_nonneg k
  have hp1 : borelMass k ≤ 1 :=
    (Finset.single_le_sum (f := borelMass) (fun j _ => borelMass_nonneg j)
      (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).trans (borel_partial_le k)
  have hd' := abs_le.mp hd
  rw [abs_le]
  constructor <;> linarith [hd'.1, hd'.2]

end OracleCount
