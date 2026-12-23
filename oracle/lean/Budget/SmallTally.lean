module

public import Budget.SmallEscape
public import Budget.SmallChoice
public import GridGeneral.EndErr
public import GridH1.Energy
import Mathlib.Tactic

/-! # The cells of the tube

The interval is cut into M cells of equal probability. Every cell contains about n/M observations
(`counts_event`). A cell of the tube of a near minimizer has a knot, is promising, or is an escape
(`tube_tally`). -/

open MeasureTheory ProbabilityTheory Set Filter OracleCount.GridH1
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk SharpCount AlmostSure

variable {n M : ℕ} {x : ℕ → ℝ}

/-- Cuts into M cells of equal probability for the linear density. -/
structure Cut (M : ℕ) (x : ℕ → ℝ) : Prop where
  mono : Monotone x
  mem : ∀ k, x k ∈ Icc (0:ℝ) 1
  time : ∀ k ≤ M, prim lin (x k) = k/M

theorem exists_cut (hM : 0 < M) : ∃ x, Cut M x := by
  obtain ⟨g, hf⟩ := lin_posDens
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have key (k : ℕ) : ∃ y ∈ Icc (0:ℝ) 1, prim lin y = (min k M:ℕ)/M := by
    refine intermediate_value_Icc zero_le_one (prim_cont hf.cont).continuousOn ⟨?_, ?_⟩
    · rw [prim_zero]; positivity
    · rw [hf.prim_one, div_le_one hM']; exact_mod_cast min_le_right _ _
  choose x h1 h2 using key
  refine ⟨x, fun j k hjk => ?_, h1, fun k hk => by rw [h2, min_eq_left hk]⟩
  rw [← hf.strict.le_iff_le, h2, h2]
  gcongr

theorem Cut.zero (c : Cut M x) : x 0 = 0 := by
  obtain ⟨g, hf⟩ := lin_posDens
  refine hf.strict.injective ?_
  rw [c.time 0 (Nat.zero_le _), prim_zero]; simp

theorem Cut.last (c : Cut M x) (hM : 0 < M) : x M = 1 := by
  obtain ⟨g, hf⟩ := lin_posDens
  have hM' : (M:ℝ) ≠ 0 := by positivity
  refine hf.strict.injective ?_
  rw [c.time M le_rfl, hf.prim_one, div_self hM']

theorem Cut.step (c : Cut M x) (_ : 0 < M) {k : ℕ} (hk : k < M) :
    prim lin (x (k+1)) - prim lin (x k) = 1/M := by
  rw [c.time _ hk, c.time _ hk.le]; push_cast; ring

theorem Cut.length (c : Cut M x) (hM : 0 < M) {k : ℕ} (hk : k < M) :
    2/3*(1/M) ≤ x (k+1) - x k ∧ x (k+1) - x k ≤ 2*(1/M) := by
  have h1 := lin_mass (c.mem k).1 (c.mono (Nat.le_succ k)) (c.mem (k+1)).2
  rw [c.step hM hk] at h1
  constructor <;> linarith [h1.1, h1.2]

theorem Cut.cellOf_eq {N : ℕ} (c : Cut (2^N) x) {k : ℕ} (hk : k < 2^N) {z : ℝ}
    (hz : z ∈ Ioc (x k) (x (k+1))) : cellOf N (prim lin z) = k := by
  obtain ⟨g, hf⟩ := lin_posDens
  have h1 := hf.strict hz.1
  have h2 := hf.strict.monotone hz.2
  rw [c.time _ hk.le] at h1
  rw [c.time _ hk] at h2
  push_cast at h1 h2
  have h3 : (0:ℝ) < 2^N := by positivity
  rw [div_lt_iff₀ h3] at h1
  rw [le_div_iff₀ h3] at h2
  refine cellOf_unique ?_ h1 h2
  exact pos_of_mul_pos_left ((Nat.cast_nonneg k).trans_lt h1) h3.le

/-! ### Counts of the cells -/

/-- Every cell contains about n/M observations. -/
def Even (M : ℕ) (x : ℕ → ℝ) (n : ℕ) (X : Fin n → ℝ) : Prop :=
  ∀ k < M, n/M/2 ≤ (cnt (draw n X) (x k) (x (k+1)) : ℝ) ∧
    (cnt (draw n X) (x k) (x (k+1)) : ℝ) ≤ 2*(n/M)

theorem even_measurable (M : ℕ) (x : ℕ → ℝ) (n : ℕ) : MeasurableSet {X | Even M x n X} := by
  have h : {X | Even M x n X} = ⋂ k ∈ Finset.range M,
      {X : Fin n → ℝ | n/M/2 ≤ (cnt (draw n X) (x k) (x (k+1)) : ℝ)} ∩
      {X | (cnt (draw n X) (x k) (x (k+1)) : ℝ) ≤ 2*(n/M)} := by
    ext X; simp [Even]
  rw [h]
  refine Finset.measurableSet_biInter _ fun k _ => ?_
  exact (measurableSet_le measurable_const (cnt_draw_measurable n _ _)).inter
    (measurableSet_le (cnt_draw_measurable n _ _) measurable_const)

theorem counts_event (c : Cut M x) (hM : 0 < M) (hn : 0 < n) :
    (iidLaw (densLaw lin) n).real {X | Even M x n X}ᶜ ≤ 4*M^2/n := by
  have := lin_dens.prob
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let E (k : ℕ) : Set (Fin n → ℝ) :=
    {X | (1/(2*M:ℝ))^2 ≤ massErr lin X (x k) (x (k+1)) ^ 2}
  have h1 : {X | Even M x n X}ᶜ ⊆ ⋃ k ∈ Finset.range M, E k := by
    intro X hX
    simp only [mem_compl_iff, mem_ofPred_eq, Even, not_forall, not_and_or, not_le] at hX
    obtain ⟨k, hk, hX⟩ := hX
    refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, ?_⟩
    have h2 : (cnt (draw n X) (x k) (x (k+1)) : ℝ) =
        n*massErr lin X (x k) (x (k+1)) + n/M := by
      rw [cnt_draw, massErr, c.step hM hk]; ring
    rw [h2] at hX
    change (1/(2*M:ℝ))^2 ≤ _
    rw [← sq_abs (massErr _ _ _ _)]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h3 : n*(1/(2*M:ℝ)) = n/M/2 := by field_simp
    rcases hX with hX | hX
    · refine le_abs.mpr (.inr (le_of_mul_le_mul_left ?_ hn'))
      linarith
    · refine le_abs.mpr (.inl (le_of_mul_le_mul_left ?_ hn'))
      have : 0 < (n:ℝ)/M := by positivity
      linarith
  have h2 (k) (hk : k ∈ Finset.range M) : (iidLaw (densLaw lin) n).real (E k) ≤ 4*M/n := by
    have hk' := Finset.mem_range.mp hk
    have hle := c.mono (Nat.le_succ k)
    have hi : Integrable (fun X => massErr lin X (x k) (x (k+1)) ^ 2) (iidLaw (densLaw lin) n) := by
      refine Integrable.of_bound ((measurable_massErr _ _ _ _).pow_const 2).aestronglyMeasurable 1
        (Eventually.of_forall fun X => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _)
        (GridGeneral.massErr_abs_le lin_dens X (c.mem k).1 hle (c.mem (k+1)).2)
    have h3 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun X => sq_nonneg _) hi
      ((1/(2*M:ℝ))^2)
    rw [mass_var_eq lin_dens hn (c.mem k).1 hle (c.mem (k+1)).2, c.step hM hk'] at h3
    have h4 : 1/(M:ℝ)*(1-1/M)/n ≤ 1/M/n := by
      gcongr
      refine mul_le_of_le_one_right (by positivity) ?_
      have : 0 ≤ 1/(M:ℝ) := by positivity
      linarith
    have h5 := h3.trans h4
    change (1/(2*M:ℝ))^2*(iidLaw (densLaw lin) n).real (E k) ≤ _ at h5
    rw [← le_div_iff₀' (by positivity)] at h5
    refine h5.trans (le_of_eq ?_)
    field_simp
    norm_num
  calc _ ≤ (iidLaw (densLaw lin) n).real (⋃ k ∈ Finset.range M, E k) :=
        measureReal_mono h1 (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.range M, (iidLaw (densLaw lin) n).real (E k) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range M, 4*(M:ℝ)/n := Finset.sum_le_sum h2
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ### Knots -/

open Classical in
/-- The cells that contain a knot of B. -/
def knotCells (M : ℕ) (x : ℕ → ℝ) (B : Bins) : Finset ℕ :=
  (Finset.range M).filter fun k => ¬ NoKnot B (x k) (x (k+1))

theorem knotCells_card (hx : Monotone x) (B : Bins) : (knotCells M x B).card ≤ 2*B.card := by
  classical
  have h (k) (hk : k ∈ knotCells M x B) : ∃ y ∈ B.image Prod.fst ∪ B.image Prod.snd,
      y ∈ Ioo (x k) (x (k+1)) := by
    have h1 := (Finset.mem_filter.mp hk).2
    simp only [NoKnot, not_forall, not_and_or, not_not] at h1
    obtain ⟨e, he, h1 | h1⟩ := h1
    · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he), h1⟩
    · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), h1⟩
  choose! y hy hy' using h
  have hlt {j k} (hj : j ∈ knotCells M x B) (hk : k ∈ knotCells M x B) (hjk : j < k) :
      y j < y k := (hy' j hj).2.trans_le ((hx hjk).trans (hy' k hk).1.le)
  have h1 : (knotCells M x B).card ≤ (B.image Prod.fst ∪ B.image Prod.snd).card := by
    refine Finset.card_le_card_of_injOn y (fun k hk => hy k hk) fun j hj k hk hjk => ?_
    rcases lt_trichotomy j k with h2 | h2 | h2
    · exact absurd hjk (hlt hj hk h2).ne
    · exact h2
    · exact absurd hjk (hlt hk hj h2).ne'
  refine h1.trans ((Finset.card_union_le _ _).trans ?_)
  have h2 := Finset.card_image_le (s := B) (f := Prod.fst)
  have h3 := Finset.card_image_le (s := B) (f := Prod.snd)
  omega

/-- The gap of a bin is the gap of the partition. -/
theorem binGap_eq {X : Fin n → ℝ} {B : Bins} (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i)
    {e : ℝ × ℝ} (he : e ∈ B) {z : ℝ} (hz : z ∈ Icc e.1 e.2) :
    binGap (draw n X) e z = gap X B z := by
  rw [gap_bin hB hX he hz, binGap, cnt_draw, cnt_draw, mul_sampleMass X hz.1,
    mul_sampleMass X (hz.1.trans hz.2), binCount, sampleHeight, mul_div_assoc',
    mul_sampleMass X (hz.1.trans hz.2)]
  ring

/-- A cell without a knot of a near minimizer is promising if the gaps at its ends are small. -/
theorem promising_of_near {X : Fin n → ℝ} {B : Bins} {s δ a u v : ℝ} (hB : FreePartition B)
    (hX : ∀ i, 0 ≤ X i) (hs : 0 ≤ s) (hopt : val s n (draw n X) B ≤ least s n X + δ)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hno : NoKnot B u v) (h1 : |gap X B u| ≤ a)
    (h2 : |gap X B v| ≤ a) : Promising s δ a u v n (draw n X) := by
  have hP := PartOn.free.mpr hB
  obtain ⟨e, he, h3⟩ := hP.covers u ⟨hu, huv.trans_le hv⟩
  have h4 : v ≤ e.2 := by
    by_contra! h
    exact (hno e he).2 ⟨h3.2, h⟩
  refine ⟨B, hP, hno, ⟨e, he, h3.1, h4, ?_, ?_⟩, fun Q hQ _ => ?_⟩
  · rwa [binGap_eq hB hX he ⟨h3.1, h3.2.le⟩]
  · rwa [binGap_eq hB hX he ⟨h3.1.trans huv.le, h4⟩]
  · exact hopt.trans (by linarith [least_le hs X hQ])

/-- **The cells of the tube.** -/
theorem tube_tally (c : Cut M x) (hM : 0 < M) {X : Fin n → ℝ} (hr : Reg lin X)
    (hne : ∀ k < M, ∀ i, X i ≠ x (k+1)) {B : Bins} (hB : FreePartition B) {s δ a V m : ℝ}
    (hs : 0 ≤ s) (ha : 0 < a) (hopt : val s n (draw n X) B ≤ least s n X + δ)
    (hE : Even M x n X)
    (hV : ∀ (β : ℝ) (W : Finset ℕ), W ⊆ Finset.range M →
      (∀ k ∈ W, ∃ z ∈ Ioc (x k) (x (k+1)), gap X B z = β) → (W.card:ℝ) ≤ V)
    (hm : m ≤ Set.ncard {i | |gap X B (X i)| ≤ a}) {A : Finset ℕ}
    (hA : ∀ k < M, Promising s δ (2*a) (x k) (x (k+1)) n (draw n X) → k ∈ A) :
    m ≤ 2*(n/M)*((knotCells M x B).card + A.card + (6*V+4)) := by
  classical
  have hX (i) : 0 ≤ X i := (hr.mem i).1.le
  let S : Finset ℕ := (Finset.range M).filter fun k =>
    ∃ i, |gap X B (X i)| ≤ a ∧ X i ∈ Ioc (x k) (x (k+1))
  let O : Finset (Fin n) := Finset.univ.filter fun i => |gap X B (X i)| ≤ a
  let F (k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => X i ∈ Ico (x k) (x (k+1))
  have h1 : O ⊆ S.biUnion F := fun i hi => by
    have h2 := (Finset.mem_filter.mp hi).2
    obtain ⟨k, -, h3, h4⟩ := exists_cell (x := x) (Nat.zero_le M) (z := X i)
      (by rw [c.zero, c.last hM]; exact Ioo_subset_Ioc_self (hr.mem i))
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h3, i, h2, h4⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4.1.le, h4.2.lt_of_ne (hne k h3 i)⟩⟩
  have h2 : (O.card:ℝ) ≤ S.card*(2*(n/M)) := by
    have h3 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
    have h4 : (O.card:ℝ) ≤ ∑ k ∈ S, ((F k).card:ℝ) := by exact_mod_cast h3
    refine h4.trans ((Finset.sum_le_sum fun k hk => ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
    have h5 := (hE k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)).2
    rw [cnt, countIn_eq] at h5
    exact h5
  have h3 : (Set.ncard {i | |gap X B (X i)| ≤ a} : ℝ) = O.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 2; ext i; simp [O]
  let Es : Finset ℕ := S.filter fun k => 2*a < |gap X B (x k)| ∨ 2*a < |gap X B (x (k+1))|
  have h4 : S ⊆ knotCells M x B ∪ A ∪ Es := fun k hk => by
    have hkM := (Finset.mem_filter.mp hk).1
    have hkM' := Finset.mem_range.mp hkM
    simp only [Finset.mem_union]
    by_cases h5 : 2*a < |gap X B (x k)| ∨ 2*a < |gap X B (x (k+1))|
    · exact .inr (Finset.mem_filter.mpr ⟨hk, h5⟩)
    by_cases h6 : NoKnot B (x k) (x (k+1))
    · push Not at h5
      have h7 := (c.length hM hkM').1
      have h8 : 0 < 2/3*(1/(M:ℝ)) := by positivity
      exact .inl (.inr (hA k hkM' (promising_of_near hB hX hs hopt (c.mem k).1 (by linarith)
        (c.mem (k+1)).2 h6 h5.1 h5.2)))
    · exact .inl (.inl (Finset.mem_filter.mpr ⟨hkM, h6⟩))
  have h5 : (Es.card:ℝ) ≤ 6*V+4 := by
    have hg (z : ℝ) : gap X B z = (countLt X z:ℝ) - n*∫ y in (0:ℝ)..z, histogram X B y := by
      rw [gap, mul_sub, mul_leftCDF]
    simp only [Es, hg]
    simp only [hg] at hV
    refine escape_count (N := fun z => (countLt X z:ℝ)) (a := a) c.mono
      (fun y z hyz => Nat.cast_le.mpr (countLt_mono X hyz)) ?_ ha hV
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun k hk => ?_
    · rw [c.zero, c.last hM]
      have hi := hist_int X hB le_rfl zero_le_one le_rfl
      refine continuousOn_const.mul ?_
      have := intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc)
      rwa [uIcc_of_le zero_le_one] at this
    · obtain ⟨hk, h6⟩ := Finset.mem_filter.mp hk
      obtain ⟨i, h7, h8⟩ := (Finset.mem_filter.mp hk).2
      rw [hg] at h7
      exact ⟨X i, h8, h7, h6⟩
  have h6 : (S.card:ℝ) ≤ (knotCells M x B).card + A.card + (6*V+4) := by
    have h7 := (Finset.card_le_card h4).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h8 : (S.card:ℝ) ≤ (knotCells M x B).card + A.card + Es.card := by exact_mod_cast h7
    linarith
  rw [h3] at hm
  calc m ≤ S.card*(2*(n/M)) := hm.trans h2
    _ = 2*(n/M)*S.card := mul_comm _ _
    _ ≤ _ := by gcongr

end OracleCount.Budget
