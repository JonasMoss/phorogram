module

public import AlmostSure.Measurable
import Mathlib.Tactic

/-! # Bins with an up-crossing of a given kind

The gap of a bin [l,r) with N observations at x is N[l,x) - N(x-l)/(r-l). A bin has the kind
(Z,α,β) if some observation of the bin lies in Z and has its gap in (α,β]. The number of bins of one
kind is a count in the sense of `IsCount`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {w : Batch} {a b l r x y α β p σ : ℝ} {e : ℝ × ℝ} {Z : Set ℝ}

/-- The gap inside a bin. -/
def binGap (w : Batch) (e : ℝ × ℝ) (x : ℝ) : ℝ :=
  cnt w e.1 x - cnt w e.1 e.2 * ((x-e.1)/(e.2-e.1))

/-- Some observation of the bin lies in Z and has its gap in (α,β]. -/
def HasKind (Z : Set ℝ) (α β : ℝ) (w : Batch) (e : ℝ × ℝ) : Prop :=
  ∃ i, w.2 i ∈ Z ∩ Ico e.1 e.2 ∧ binGap w e (w.2 i) ∈ Ioc α β

theorem countIn_pos {S : Set ℝ} : 0 < countIn S w ↔ ∃ i, w.2 i ∈ S := by
  classical
  rw [countIn_eq, Finset.card_pos]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨i, by simpa using hi⟩⟩

theorem HasKind.occ (h : HasKind Z α β w e) : 0 < cnt w e.1 e.2 := by
  obtain ⟨i, ⟨-, hi⟩, -⟩ := h
  exact countIn_pos.mpr ⟨i, hi⟩

/-! ### Shifts -/

/-- What holds near a bin, on its left, holds up to some distance δ. -/
theorem shift_bound {P : ℝ × ℝ → Prop} (h : ∀ᶠ d in 𝓝[Iic e] e, P d) : ∃ δ : ℝ, 0 < δ ∧
    ∀ d : ℝ × ℝ, e.1 - δ ≤ d.1 → d.1 ≤ e.1 → e.2 - δ ≤ d.2 → d.2 ≤ e.2 → P d := by
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨ε/2, by positivity, fun d d1 d2 d3 d4 => h1 ⟨?_, d2, d4⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem near_fst (e : ℝ × ℝ) : Tendsto Prod.fst (𝓝[Iic e] e) (𝓝 e.1) :=
  continuous_fst.continuousAt.mono_left nhdsWithin_le_nhds

theorem near_snd (e : ℝ × ℝ) : Tendsto Prod.snd (𝓝[Iic e] e) (𝓝 e.2) :=
  continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds

theorem near_le (e : ℝ × ℝ) : ∀ᶠ d in 𝓝[Iic e] e, d.1 ≤ e.1 ∧ d.2 ≤ e.2 :=
  eventually_mem_nhdsWithin.mono fun _ h => h

theorem cnt_near (w : Batch) (he : e.1 < e.2) :
    ∀ᶠ d in 𝓝[Iic e] e, cnt w d.1 d.2 = cnt w e.1 e.2 :=
  cnt_left w (near_fst e) (near_snd e) ((near_le e).mono fun _ h => h.1)
    ((near_le e).mono fun _ h => h.2)
    (((near_fst e).eventually_lt (near_snd e) he).mono fun _ h => h.le) he.le

/-- The gap at a point of the bin moves down a little or stays. -/
theorem gap_near (w : Batch) (he : e.1 < e.2) (hx : x ∈ Ico e.1 e.2) :
    Tendsto (fun d => binGap w d x) (𝓝[Iic e] e) (𝓝 (binGap w e x)) ∧
      ∀ᶠ d in 𝓝[Iic e] e, binGap w d x ≤ binGap w e x := by
  have h1 : ∀ᶠ d in 𝓝[Iic e] e, cnt w d.1 x = cnt w e.1 x :=
    cnt_left w (near_fst e) tendsto_const_nhds ((near_le e).mono fun _ h => h.1)
      (Eventually.of_forall fun _ => le_rfl)
      ((near_le e).mono fun _ h => h.1.trans hx.1) hx.1
  have h2 := cnt_near w he
  constructor
  · have h3 : Tendsto (fun d : ℝ × ℝ => (cnt w e.1 x:ℝ) - cnt w e.1 e.2 * ((x-d.1)/(d.2-d.1)))
        (𝓝[Iic e] e) (𝓝 (binGap w e x)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul ((tendsto_const_nhds.sub (near_fst e)).div
        ((near_snd e).sub (near_fst e)) (sub_pos.mpr he).ne'))
    refine h3.congr' ?_
    filter_upwards [h1, h2] with d d1 d2
    rw [binGap, d1, d2]
  · filter_upwards [h1, h2, near_le e, (near_snd e).eventually_const_lt hx.2] with d d1 d2 d3 d4
    rw [binGap, binGap, d1, d2]
    have h4 : (x-e.1)/(e.2-e.1) ≤ (x-d.1)/(d.2-d.1) := by
      have h5 := hx.1
      rw [div_le_div_iff₀ (by linarith) (by linarith [d3.1])]
      nlinarith [mul_nonneg (sub_nonneg.mpr d3.1) (show 0 ≤ e.2-x by linarith [hx.2]),
        mul_nonneg (sub_nonneg.mpr d3.2) (sub_nonneg.mpr h5)]
    have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (cnt w e.1 e.2))
    linarith

/-- Small shifts to the left do not change the kind. -/
theorem kind_near (Z : Set ℝ) (α β : ℝ) (w : Batch) (he : e.1 < e.2) :
    ∀ᶠ d in 𝓝[Iic e] e, (HasKind Z α β w d ↔ HasKind Z α β w e) := by
  have key (i : Fin w.1) : ∀ᶠ d in 𝓝[Iic e] e,
      (w.2 i ∈ Z ∩ Ico d.1 d.2 ∧ binGap w d (w.2 i) ∈ Ioc α β ↔
        w.2 i ∈ Z ∩ Ico e.1 e.2 ∧ binGap w e (w.2 i) ∈ Ioc α β) := by
    by_cases hx : w.2 i ∈ Ico e.1 e.2
    · obtain ⟨h1, h2⟩ := gap_near w he hx
      have h3 : ∀ᶠ d in 𝓝[Iic e] e, (binGap w d (w.2 i) ∈ Ioc α β ↔
          binGap w e (w.2 i) ∈ Ioc α β) := by
        by_cases c1 : α < binGap w e (w.2 i)
        · by_cases c2 : binGap w e (w.2 i) ≤ β
          · filter_upwards [h1.eventually_const_lt c1, h2] with d d1 d2
            exact iff_of_true ⟨d1, d2.trans c2⟩ ⟨c1, c2⟩
          · filter_upwards [h1.eventually_const_lt (not_le.mp c2)] with d d1
            exact iff_of_false (fun h => h.2.not_gt d1) fun h => c2 h.2
        · filter_upwards [h2] with d d1
          exact iff_of_false (fun h => c1 (h.1.trans_le d1)) fun h => c1 h.1
      filter_upwards [h3, near_le e, (near_snd e).eventually_const_lt hx.2] with d d1 d2 d3
      have h4 : w.2 i ∈ Ico d.1 d.2 := ⟨d2.1.trans hx.1, d3⟩
      simp only [mem_inter_iff, hx, h4, d1]
    · have h3 : ∀ᶠ d in 𝓝[Iic e] e, w.2 i ∉ Ico d.1 d.2 := by
        rcases not_and_or.mp hx with h | h <;> push Not at h
        · filter_upwards [(near_fst e).eventually_const_lt h] with d d1 h'
          exact h'.1.not_gt d1
        · filter_upwards [near_le e] with d d1 h'
          exact (h'.2.trans_le d1.2).not_ge h
      filter_upwards [h3] with d d1
      simp only [mem_inter_iff, hx, d1, and_false, false_and]
  filter_upwards [eventually_all.mpr key] with d hd
  exact exists_congr hd

/-! ### Measurability -/

theorem count_region {S : Set ℝ} (hS : MeasurableSet S) (h : S ⊆ Ico a b) :
    Measurable[regionField a b] fun w => countIn S w := by
  have h1 : Measurable[regionField a b] (fun w (S : {S : Set ℝ // MeasurableSet S ∧ S ⊆ Ico a b}) =>
      countIn S.1 w) := measurable_iff_comap_le.mpr le_rfl
  exact (measurable_pi_apply (⟨S, hS, h⟩ : {S : Set ℝ // MeasurableSet S ∧ S ⊆ Ico a b})).comp h1

/-- Different observations are separated. -/
theorem exists_sep (w : Batch) : ∀ᶠ M : ℕ in atTop, ∀ i j, w.2 i < w.2 j →
    w.2 i + 1/((M:ℝ)+1) < w.2 j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : w.2 i < w.2 j
  · filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
      (sub_pos.mpr h)] with M hM _
    linarith
  · exact Eventually.of_forall fun _ h' => (h h').elim

theorem cnt_same (hl : l ≤ x) (hxy : x ≤ y) (h : ∀ i, w.2 i ∉ Ico x y) :
    cnt w l y = cnt w l x := by
  have h1 : cnt w x y = 0 := Nat.eq_zero_of_not_pos fun h0 => by
    obtain ⟨i, hi⟩ := countIn_pos.mp h0
    exact h i hi
  rw [cnt_add hl hxy, h1, add_zero]

/-- The left end of a grid cell, cut at r. -/
def cellAt (l r : ℝ) (M k : ℕ) : ℝ := min (l + k*(1/((M:ℝ)+1))) r

/-- The rank of an observation in S can be read from the counts of the cells of a fine grid. -/
theorem rank_iff {S : Set ℝ} (hS : S ⊆ Ico l r) (j : ℕ) : (∃ i, w.2 i ∈ S ∧ cnt w l (w.2 i) = j) ↔
    ∀ᶠ M : ℕ in atTop, ∃ k : ℕ, cnt w l (cellAt l r M k) = j ∧
      0 < countIn (S ∩ Ico (l + k*(1/((M:ℝ)+1))) (l + (k+1)*(1/((M:ℝ)+1)))) w := by
  constructor
  · rintro ⟨i, hi, hj⟩
    filter_upwards [exists_sep w] with M hM
    have hu : 0 < 1/((M:ℝ)+1) := by positivity
    set u := 1/((M:ℝ)+1)
    have hx := hS hi
    have h0 : 0 ≤ (w.2 i - l)/u := div_nonneg (by linarith [hx.1]) hu.le
    refine ⟨⌊(w.2 i - l)/u⌋₊, ?_, ?_⟩
    all_goals
      have h1 := Nat.floor_le h0
      have h2 := Nat.lt_floor_add_one ((w.2 i - l)/u)
      rw [le_div_iff₀ hu] at h1
      rw [div_lt_iff₀ hu] at h2
    · have h3 : cellAt l r M ⌊(w.2 i - l)/u⌋₊ = l + ⌊(w.2 i - l)/u⌋₊*u :=
        min_eq_left (by linarith [hx.2])
      rw [h3, ← hj]
      refine (cnt_same (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ⌊(w.2 i - l)/u⌋₊) hu.le])
        (by linarith) fun m hm => ?_).symm
      linarith [hM m i hm.2, hm.1]
    · exact countIn_pos.mpr ⟨i, hi, by linarith, by linarith⟩
  · intro h
    obtain ⟨M, ⟨k, h1, h2⟩, hM⟩ := (h.and (exists_sep w)).exists
    have hu : 0 < 1/((M:ℝ)+1) := by positivity
    set u := 1/((M:ℝ)+1)
    obtain ⟨i, hi, h3, h4⟩ := countIn_pos.mp h2
    have hx := hS hi
    refine ⟨i, hi, ?_⟩
    have h5 : cellAt l r M k = l + k*u := min_eq_left (by linarith [hx.2])
    rw [← h1, h5]
    refine cnt_same (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hu.le]) h3 fun m hm => ?_
    linarith [hM m i hm.2, hm.1]

theorem rank_measurable {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Ico l r) (hl : a ≤ l)
    (hr : r ≤ b) (j : ℕ) :
    MeasurableSet[regionField a b] {w | ∃ i, w.2 i ∈ S ∧ cnt w l (w.2 i) = j} := by
  have e : {w : Batch | ∃ i, w.2 i ∈ S ∧ cnt w l (w.2 i) = j} =
      ⋃ N : ℕ, ⋂ M : ℕ, ⋂ _ : N ≤ M, ⋃ k : ℕ, ({w | cnt w l (cellAt l r M k) = j} ∩
        {w | 0 < countIn (S ∩ Ico (l + k*(1/((M:ℝ)+1))) (l + (k+1)*(1/((M:ℝ)+1)))) w}) := by
    ext w
    rw [mem_ofPred_eq, rank_iff hS, eventually_atTop]
    simp only [mem_iUnion, mem_iInter, mem_inter_iff, mem_ofPred_eq]
  rw [e]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun M => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
  · exact cnt_region hl ((min_le_right _ _).trans hr) (measurableSet_singleton j)
  · exact count_region (hSm.inter measurableSet_Ico)
      (inter_subset_left.trans (hS.trans (Ico_subset_Ico hl hr))) (measurableSet_Ioi (a := 0))

/-- Whether a bin has the kind is decided by the counts in the block. -/
theorem kind_measurable (hZ : MeasurableSet Z) (α β : ℝ) (hl : a ≤ e.1) (hr : e.2 ≤ b) :
    MeasurableSet[regionField a b] {w | HasKind Z α β w e} := by
  let S (m j : ℕ) : Set ℝ :=
    (Z ∩ Ico e.1 e.2) ∩ {x | (j:ℝ) - m*((x-e.1)/(e.2-e.1)) ∈ Ioc α β}
  have hS (m j : ℕ) : MeasurableSet (S m j) := by
    refine (hZ.inter measurableSet_Ico).inter ?_
    exact (show Measurable fun x : ℝ => (j:ℝ) - m*((x-e.1)/(e.2-e.1)) by fun_prop)
      measurableSet_Ioc
  have h : {w | HasKind Z α β w e} = ⋃ m : ℕ, ⋃ j : ℕ, ({w | cnt w e.1 e.2 = m} ∩
      {w | ∃ i, w.2 i ∈ S m j ∧ cnt w e.1 (w.2 i) = j}) := by
    ext w
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, S, HasKind, binGap]
    constructor
    · rintro ⟨i, h1, h2⟩
      exact ⟨_, _, rfl, i, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨m, j, h1, i, ⟨h2, h3⟩, h4⟩
      exact ⟨i, h2, by rw [h1, h4]; exact h3⟩
  rw [h]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun j => MeasurableSet.inter
    (cnt_region hl hr (measurableSet_singleton m))
    (rank_measurable (hS m j) (fun x hx => hx.1.2) hl hr j)

/-! ### The counts -/

open Classical in
/-- The weight of a bin in the count of one kind. -/
def kindWeight (Z : Set ℝ) (α β : ℝ) (w : Batch) (e : ℝ × ℝ) : ℝ :=
  if HasKind Z α β w e then 1 else 0

theorem kindWeight_mem (Z : Set ℝ) (α β : ℝ) (w : Batch) (e : ℝ × ℝ) :
    kindWeight Z α β w e ∈ Icc (0:ℝ) 1 := by
  unfold kindWeight; split_ifs <;> simp

theorem kindWeight_measurable (hZ : MeasurableSet Z) (α β : ℝ) (hl : a ≤ e.1) (hr : e.2 ≤ b) :
    Measurable[regionField a b] fun w => kindWeight Z α β w e := by
  let _ : MeasurableSpace Batch := regionField a b
  exact Measurable.ite (kind_measurable hZ α β hl hr) measurable_const measurable_const

/-- The number of bins of one kind, times a sign or another factor. -/
theorem isCount_kind (hZ : MeasurableSet Z) (α β : ℝ) (hσ : |σ| ≤ 1) :
    IsCount a b fun w P => ∑ e ∈ P, σ * kindWeight Z α β w e := by
  refine isCount_sum (fun w e => ?_) (fun w e _ he _ _ _ => ?_) fun e hl _ hr => ?_
  · have h := kindWeight_mem Z α β w e
    rw [abs_mul, abs_of_nonneg h.1]
    exact (mul_le_mul hσ h.2 h.1 zero_le_one).trans_eq (one_mul 1)
  · obtain ⟨δ, h1, h2⟩ := shift_bound (kind_near Z α β w he)
    refine ⟨δ, h1, fun d d1 d2 _ d3 d4 => ?_⟩
    simp only [kindWeight]
    rw [propext (h2 d d1 d2 d3 d4)]
  · let _ : MeasurableSpace Batch := regionField a b
    exact (kindWeight_measurable hZ α β hl hr).const_mul σ

/-- The number of bins with k observations, minus p times the number of bins. -/
theorem isCount_size (k : ℕ) (hσ : |σ| ≤ 1) (hp : p ∈ Icc (0:ℝ) 1) :
    IsCount a b fun w P => ∑ e ∈ P, σ * ((if cnt w e.1 e.2 = k then 1 else 0) - p) := by
  refine isCount_sum (fun w e => ?_) (fun w e _ he _ _ _ => ?_) fun e hl _ hr => ?_
  · rw [abs_mul]
    refine (mul_le_mul hσ (abs_le.mpr ?_) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    split_ifs <;> constructor <;> linarith [hp.1, hp.2]
  · obtain ⟨δ, h1, h2⟩ := shift_bound (cnt_near w he)
    refine ⟨δ, h1, fun d d1 d2 _ d3 d4 => ?_⟩
    simp only [h2 d d1 d2 d3 d4]
  · let _ : MeasurableSpace Batch := regionField a b
    exact ((Measurable.ite (cnt_region hl hr (measurableSet_singleton k)) measurable_const
      measurable_const).sub_const p).const_mul σ

end OracleCount.AlmostSure
