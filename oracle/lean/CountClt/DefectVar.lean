module

public import CountClt.Defect
public import CountClt.DefectBlocks
public import CountClt.Class
import CountClt.OnePointDefect
import CountClt.Covariance
import Mathlib.Tactic

/-! # The variance of the defect

Section 6.2 of `oracle/notes/clt-lean.md`. Cut [0,1] into windows. The count of all windows together
minus the sum of the counts of the windows has variance at most C n^{2/3} for each window
(`defect_variance`). The count of one window [u,v) has variance at most C (v-u) n
(`window_variance`). The proof cuts the windows into blocks and uses the inequality of Efron and
Stein. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n : ℕ} {b : ℝ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-! ### Efron and Stein for a row -/

/-- The blocks of a row, and the rest of [0,1). -/
def rowSets (y : ℕ → ℝ) (N : ℕ) : Option (Fin N) → Set ℝ
  | none => Ico 0 1 \ Ico (y 0) (y N)
  | some i => Ico (y i) (y (i+1))

section row
variable {y : ℕ → ℝ} {N : ℕ} (hy : ∀ j < N, IsBlock n b (y j) (y (j+1))) (hb : 0 < b)
include hy hb

theorem rowSets_disjoint : Pairwise fun i j => Disjoint (rowSets y N i) (rowSets y N j) := by
  have h1 (i : Fin N) : Ico (y i) (y (i+1)) ⊆ Ico (y 0) (y N) :=
    Ico_subset_Ico (row_mono hy hb (Nat.zero_le _) i.2.le) (row_mono hy hb i.2 le_rfl)
  have h2 {i j : Fin N} (h : i < j) : Disjoint (Ico (y i) (y (i+1))) (Ico (y j) (y (j+1))) :=
    disjoint_left.mpr fun x hx hx' =>
      (hx.2.trans_le ((row_mono hy hb h j.2.le).trans hx'.1)).false
  intro i j hij
  rcases i with _ | i <;> rcases j with _ | j
  · exact absurd rfl hij
  · exact disjoint_sdiff_left.mono_right (h1 j)
  · exact disjoint_sdiff_right.mono_left (h1 i)
  · rcases lt_or_gt_of_ne fun h : i = j => hij (h ▸ rfl) with h | h
    exacts [h2 h, (h2 h).symm]

theorem rowSets_union (hN : 0 < N) : ⋃ i, rowSets y N i = Ico (0:ℝ) 1 := by
  refine subset_antisymm (iUnion_subset fun i => ?_) fun x hx => ?_
  · rcases i with _ | i
    · exact sdiff_subset
    · exact Ico_subset_Ico (row_unit hy hb hN i.2.le).1 (row_unit hy hb hN i.2).2
  · by_cases h : x ∈ Ico (y 0) (y N)
    · classical
      have hex : ∃ j, x < y j := ⟨N, h.2⟩
      have hf := Nat.find_spec hex
      have hle : Nat.find hex ≤ N := Nat.find_min' hex h.2
      have h0 : Nat.find hex ≠ 0 := fun h0 => by rw [h0] at hf; exact hf.not_ge h.1
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hm] at hf
      have hg : y m ≤ x := not_lt.mp (Nat.find_min hex (m := m) (by omega))
      exact mem_iUnion.mpr ⟨some ⟨m, by omega⟩, hg, hf⟩
    · exact mem_iUnion.mpr ⟨none, hx, h⟩

/-- **Efron and Stein for a row of blocks.** It is enough to bound the change when the data in one
block are drawn again. -/
theorem row_variance [IsProbabilityMeasure (densLaw f)] (hN : 0 < N) {Φ : Batch → ℝ}
    (hΦ : Measurable[countField (Ico (y 0) (y N))] Φ)
    (h2 : MemLp Φ 2 (poissonSample (densLaw f) n)) {V : ℕ → ℝ}
    (hV : ∀ i < N, ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (W W' : Ω → Batch), HasCounts Q W (densLaw f) n → HasCounts Q W' (densLaw f) n →
      (∀ ω S, MeasurableSet S → S ⊆ (Ico (y i) (y (i+1)))ᶜ → countIn S (W' ω) = countIn S (W ω)) →
      ∫ ω, |Φ (W ω) - Φ (W' ω)|^2 ∂Q ≤ V i) :
    Var[Φ; poissonSample (densLaw f) n] ≤ (1/2) * ∑ i ∈ Finset.range N, V i := by
  classical
  let A := rowSets y N
  have hA (i) : MeasurableSet (A i) := by
    rcases i with _ | i
    · exact measurableSet_Ico.diff measurableSet_Ico
    · exact measurableSet_Ico
  have hd := rowSets_disjoint hy hb
  have hU := rowSets_union hy hb hN
  have hsub : Ico (y 0) (y N) ⊆ Ico (0:ℝ) 1 :=
    Ico_subset_Ico (row_unit hy hb hN (Nat.zero_le N)).1 (row_unit hy hb hN le_rfl).2
  have hΦ' : Measurable[countField (⋃ i, A i)] Φ := by
    refine hΦ.mono (countField_mono ?_) le_rfl
    change _ ⊆ ⋃ i, rowSets y N i
    rw [hU]; exact hsub
  refine (efron_stein_blocks (densLaw f) n hA hd hΦ' h2).trans ?_
  rw [Fintype.sum_option, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => (1/2)*V i)]
  let R := Measure.pi fun _ : Option (Fin N) => poissonSample (densLaw f) n
  have g1 : HasCounts R (glue A) (densLaw f) n := by
    have m := measurable_glue hA (Ico (0:ℝ) 1)
    refine ⟨m, fun E hE => ?_⟩
    refine glue_law (densLaw f) n hA hd ?_
    change MeasurableSet[countField (⋃ i, rowSets y N i)] E
    rwa [hU]
  have comp {g : _ → Option (Fin N) → Batch} (hg : MeasurePreserving g (R.prod R) R) :
      HasCounts (R.prod R) (fun p => glue A (g p)) (densLaw f) n := by
    refine ⟨@Measurable.comp _ _ _ _ _ (countField _) _ _ g1.1 hg.measurable, fun E hE => ?_⟩
    rw [← g1.2 E hE, ← hg.measure_preimage (g1.1 hE).nullMeasurableSet]; rfl
  have h0 : (1/2:ℝ) * ∫ p, (Φ (glue A p.1) - Φ (glue A (Function.update p.1 none (p.2 none))))^2
      ∂(R.prod R) = 0 := by
    have (p : (Option (Fin N) → Batch) × (Option (Fin N) → Batch)) :
        Φ (glue A (Function.update p.1 none (p.2 none))) = Φ (glue A p.1) :=
      glue_update_congr hΦ p.1 none _ disjoint_sdiff_right
    simp [this]
  rw [h0, zero_add]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hs : MeasurePreserving (fun p : (Option (Fin N) → Batch) × (Option (Fin N) → Batch) =>
      Function.update p.1 (some i) (p.2 (some i))) (R.prod R) R := by
    have := (measurePreserving_fst (μ := R) (ν := R)).comp
      (swapOn_preserving (fun _ => poissonSample (densLaw f) n) {some i})
    convert this using 1
    ext1 p; funext j
    by_cases hj : j = some i
    · subst hj; simp [swapOn]
    · simp [swapOn, hj]
  have h3 := hV i i.2 (R.prod R) _ _ (comp measurePreserving_fst) (comp hs) fun p S _ hS =>
    countIn_glue_update p.1 (some i) _ (disjoint_left.mpr fun x hx => hS hx)
  simpa only [sq_abs] using h3

end row

/-! ### Sums over the blocks -/

/-- The sum over the blocks of a window. -/
theorem window_sum {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (s t N : ℕ) :
    ∑ i ∈ Finset.Ico s t, ∑ k ∈ Finset.Ico (min (i-s) (t-1-i)) N, g k ≤
      ∑ k ∈ Finset.range N, 2*((k:ℝ)+1)*g k := by
  have h1 (h : ℕ) : ∑ k ∈ Finset.Ico h N, g k =
      ∑ k ∈ Finset.range N, if h ≤ k then g k else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp [and_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg k)
  have h2 : (Finset.Ico s t).filter (fun i => min (i-s) (t-1-i) ≤ k) ⊆
      Finset.Ico s (s+k+1) ∪ Finset.Ico (t-1-k) t := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, min_le_iff] at hi ⊢
    omega
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  simp only [Nat.card_Ico] at h3
  have h4 : ((Finset.Ico s t).filter (fun i => min (i-s) (t-1-i) ≤ k)).card ≤ 2*(k+1) := by omega
  exact_mod_cast h4

theorem sum_windows {g : ℕ → ℝ} {s : ℕ → ℕ} (s0 : s 0 = 0) {K : ℕ} (hs : ∀ a < K, s a < s (a+1)) :
    ∑ i ∈ Finset.range (s K), g i =
      ∑ a ∈ Finset.range K, ∑ i ∈ Finset.Ico (s a) (s (a+1)), g i := by
  induction K with
  | zero => simp [s0]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih fun a ha => hs a (by omega)]
    exact (Finset.sum_range_add_sum_Ico _ (hs K K.lt_succ_self).le).symm

/-! ### The two variances -/

theorem IsWin.memLp (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) {u v : ℝ} (h : u < v)
    [IsProbabilityMeasure (densLaw f)] : MemLp (win f n u v) 2 (poissonSample (densLaw f) n) := by
  refine (size_memLp n).mono' ((hw.measurable hf hn h).mono (countField_le _)
    le_rfl).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  have h1 := hw.range hf hn h w
  rw [Real.norm_of_nonneg h1.1]
  refine h1.2.trans (Nat.cast_le.mpr ?_)
  classical
  rw [cnt, countIn_eq]
  exact (Finset.card_le_univ _).trans (Fintype.card_fin _).le

/-- The constant of the two variance bounds. -/
def defectConst (C c : ℝ) (M : ℕ → ℝ) : ℝ := ∑' k : ℕ, 2*((k:ℝ)+1)*changeBound C c M k

theorem changeBound_summable {C c : ℝ} (hc : 0 < c) (M : ℕ → ℝ) :
    Summable fun k : ℕ => 2*((k:ℝ)+1)*changeBound C c M k := by
  refine ((level_summable (c := c/2) (by positivity) 3).mul_left
    (2*(√(2*C) * √(512*|M 4|) * 9))).congr fun k => ?_
  unfold changeBound; ring

section var
variable [IsProbabilityMeasure (densLaw f)] {C c : ℝ} {M : ℕ → ℝ} (hT : Tools f b C c M n)
  (hf : Continuous f) (hb : 0 < b) (hC : 0 ≤ C) (hc : 0 < c) (hw : IsWin win)
include hT hf hb hC hc hw

/-- **The variance of the defect**, for one n. -/
theorem defect_variance_at {K : ℕ} (z : ℕ → ℝ) (h0 : 0 ≤ z 0) (h1 : z K ≤ 1)
    (hz : ∀ a < K, b ≤ (n:ℝ)^(1/3:ℝ)*(z (a+1) - z a)) :
    Var[fun w => win f n (z 0) (z K) w - ∑ a ∈ Finset.range K, win f n (z a) (z (a+1)) w;
      poissonSample (densLaw f) n] ≤ defectConst C c M * K * ((n:ℝ)^(1/3:ℝ))^2 := by
  have hn := hT.npos
  have hsum := changeBound_summable (C := C) hc M
  have g0 (k : ℕ) : 0 ≤ changeBound C c M k := changeBound_nonneg k
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [hw.empty, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, mul_zero,
      zero_mul]
    exact (variance_zero (poissonSample (densLaw f) n)).le
  obtain ⟨N, y, s, hy, s0, sK, smono, ys⟩ := exists_blocks hn hb K z h0 h1 hz
  have smon {a a' : ℕ} (h : a ≤ a') (h' : a' ≤ K) : s a ≤ s a' := steps_mono smono h h'
  have hN : 0 < N := by
    have h3 := smono 0 hK
    have h4 := smon (a := 0+1) (a' := K) hK le_rfl
    omega
  have e0 : y 0 = z 0 := (congrArg y s0).symm.trans (ys 0 (Nat.zero_le _))
  have eN : y N = z K := by rw [← sK]; exact ys K le_rfl
  set P := poissonSample (densLaw f) n
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set T := (n:ℝ)^(1/3:ℝ)
  let Φ (w : Batch) : ℝ :=
    win f n (z 0) (z K) w - ∑ a ∈ Finset.range K, win f n (z a) (z (a+1)) w
  -- the windows
  have wlt (a) (ha : a < K) : z a < z (a+1) := by
    linarith [pos_of_mul_pos_right (hb.trans_le (hz a ha)) hT0.le]
  have wsub (a) (ha : a < K) : Ico (z a) (z (a+1)) ⊆ Ico (y 0) (y N) := by
    have k1 : s (a+1) ≤ N := sK ▸ smon ha le_rfl
    rw [← ys a ha.le, ← ys (a+1) ha]
    exact Ico_subset_Ico (row_mono hy hb (Nat.zero_le _) ((smono a ha).le.trans k1))
      (row_mono hy hb k1 le_rfl)
  have h0K : z 0 < z K := by
    rw [← e0, ← eN]
    exact ((hy 0 hN).lt hb).trans_le (row_mono hy hb hN le_rfl)
  have hΦ : Measurable[countField (Ico (y 0) (y N))] Φ := by
    have m1 : Measurable[countField (Ico (y 0) (y N))] (win f n (z 0) (z K)) := by
      rw [e0, eN]; exact hw.measurable hf hn h0K
    let _ : MeasurableSpace Batch := countField (Ico (y 0) (y N))
    exact m1.sub (Finset.measurable_fun_sum _ fun a ha =>
        (hw.measurable hf hn (wlt a (Finset.mem_range.mp ha))).mono
          (countField_mono (wsub a (Finset.mem_range.mp ha))) le_rfl)
  have h2 : MemLp Φ 2 P := (hw.memLp hf hn h0K).sub
    (memLp_finsetSum _ fun a ha => hw.memLp hf hn (wlt a (Finset.mem_range.mp ha)))
  -- the change of one block
  classical
  let V (i : ℕ) : ℝ := if h : ∃ a < K, s a ≤ i ∧ i < s (a+1) then
    ∑ k ∈ Finset.Ico (min (i - s h.choose) (s (h.choose+1) - 1 - i)) N,
      changeBound C c M k * T^2 else 0
  have uniq {a a' i : ℕ} (ha : a < K ∧ s a ≤ i ∧ i < s (a+1))
      (ha' : a' < K ∧ s a' ≤ i ∧ i < s (a'+1)) : a = a' := by
    rcases lt_trichotomy a a' with h | h | h
    · have := smon (a := a+1) (a' := a') h ha'.1.le; omega
    · exact h
    · have := smon (a := a'+1) (a' := a) h ha.1.le; omega
  have hVa {a i : ℕ} (ha : a < K) (hi : i ∈ Finset.Ico (s a) (s (a+1))) :
      V i = ∑ k ∈ Finset.Ico (min (i - s a) (s (a+1) - 1 - i)) N, changeBound C c M k * T^2 := by
    have hi' := Finset.mem_Ico.mp hi
    have hex : ∃ a < K, s a ≤ i ∧ i < s (a+1) := ⟨a, ha, hi'⟩
    have e : hex.choose = a := uniq hex.choose_spec ⟨ha, hi'⟩
    simp only [V, dite_eq_left hex, e]
  have hex (i) (hi : i < N) : ∃ a < K, s a ≤ i ∧ i < s (a+1) := by
    have h3 : ∃ a, i < s (a+1) := ⟨K-1, by rw [Nat.sub_add_cancel hK, sK]; exact hi⟩
    have h4 : Nat.find h3 ≤ K-1 := Nat.find_min' h3 (by rw [Nat.sub_add_cancel hK, sK]; exact hi)
    refine ⟨Nat.find h3, by omega, ?_, Nat.find_spec h3⟩
    rcases Nat.eq_zero_or_pos (Nat.find h3) with h5 | h5
    · rw [h5, s0]; exact Nat.zero_le _
    · have := Nat.find_min h3 (m := Nat.find h3 - 1) (by omega)
      rw [Nat.sub_add_cancel h5] at this; omega
  have hvar := row_variance (f := f) hy hb hN hΦ h2 (V := V) (by
    intro i hi Ω _ Q _ W W' hW hW' he
    obtain ⟨a, ha, h3, h4⟩ := hex i hi
    have k1 : s (a+1) ≤ N := sK ▸ smon ha le_rfl
    rw [hVa ha (Finset.mem_Ico.mpr ⟨h3, h4⟩)]
    refine le_trans (le_of_eq ?_) (change_moments hy hb hT hC Q hW hW' hw hf hi he h3 h4 k1).2
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    -- the other windows do not change
    have k2 : ∑ a' ∈ Finset.range K, win f n (z a') (z (a'+1)) (W ω) -
        ∑ a' ∈ Finset.range K, win f n (z a') (z (a'+1)) (W' ω) =
        win f n (z a) (z (a+1)) (W ω) - win f n (z a) (z (a+1)) (W' ω) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr ha) fun a' ha' hne => ?_
      have ha' := Finset.mem_range.mp ha'
      rw [sub_eq_zero]
      refine (hw.congr hf hn (wlt a' ha') fun S hS hs => he ω S hS fun x hx hxi => ?_).symm
      have hx' := hs hx
      rw [← ys a' ha'.le, ← ys (a'+1) ha'] at hx'
      rcases lt_or_gt_of_ne hne with h5 | h5
      · have k3 : s (a'+1) ≤ i := (smon h5 ha.le).trans h3
        exact (hx'.2.trans_le ((row_mono hy hb k3 hi.le).trans hxi.1)).false
      · have k3 : i+1 ≤ s a' := le_trans h4 (smon h5 ha'.le)
        exact (hxi.2.trans_le ((row_mono hy hb k3 (sK ▸ smon ha'.le le_rfl)).trans hx'.1)).false
    simp only [Φ]
    rw [e0, eN, ys a ha.le, ys (a+1) ha, ← k2]
    congr 2; ring)
  refine hvar.trans ?_
  have h3 : ∑ i ∈ Finset.range N, V i ≤ ∑ _a ∈ Finset.range K, defectConst C c M * T^2 := by
    rw [← sK, sum_windows s0 smono]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.sum_congr rfl fun i hi => hVa (Finset.mem_range.mp ha) hi]
    refine (window_sum (fun k => mul_nonneg (g0 k) (sq_nonneg T)) _ _ N).trans ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg T)
    exact hsum.sum_le_tsum _ fun k _ => mul_nonneg (by positivity) (g0 k)
  have h4 : 0 ≤ ∑ i ∈ Finset.range N, V i := Finset.sum_nonneg fun i _ => by
    simp only [V]; split_ifs
    · exact Finset.sum_nonneg fun k _ => mul_nonneg (g0 k) (sq_nonneg T)
    · exact le_rfl
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  linarith

/-- **The variance of the count of an interval**, for one n. -/
theorem window_variance_at {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (huv : b ≤ (n:ℝ)^(1/3:ℝ)*(v - u)) :
    Var[win f n u v; poissonSample (densLaw f) n] ≤ defectConst C c M / b * (v-u) * n := by
  have hn := hT.npos
  have hsum := changeBound_summable (C := C) hc M
  have g0 (k : ℕ) : 0 ≤ changeBound C c M k := changeBound_nonneg k
  obtain ⟨N, y, s, hy, s0, sK, smono, ys⟩ := exists_blocks hn hb 1 (fun a => if a = 0 then u else v)
    (by simpa) (by simpa) (by simpa using huv)
  have hN : 0 < N := by have := smono 0 zero_lt_one; rw [zero_add] at this; omega
  have e0 : y 0 = u := by rw [← s0]; simpa using ys 0 zero_le_one
  have eN : y N = v := by rw [← sK]; simpa using ys 1 le_rfl
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have e3 : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := (cube_scale n).2.1
  have hlt : u < v := by
    rw [← e0, ← eN]
    exact ((hy 0 hN).lt hb).trans_le (row_mono hy hb hN le_rfl)
  have hd0 : 0 ≤ defectConst C c M := tsum_nonneg fun k => mul_nonneg (by positivity) (g0 k)
  have hvar := row_variance (f := f) hy hb hN (by rw [e0, eN]; exact hw.measurable hf hn hlt)
    (hw.memLp hf hn hlt) (V := fun _ => defectConst C c M * ((n:ℝ)^(1/3:ℝ))^2) (by
      intro i hi Ω _ Q _ W W' hW hW' he
      have h1 := (change_moments hy hb hT hC Q hW hW' hw hf hi he (Nat.zero_le _) hi le_rfl).1
      rw [e0, eN] at h1
      refine h1.trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ((Finset.sum_le_sum fun k _ => ?_).trans
        (hsum.sum_le_tsum _ fun k _ => mul_nonneg (by positivity) (g0 k))) (sq_nonneg _)
      exact le_mul_of_one_le_left (g0 k) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  refine hvar.trans ?_
  have hl := (row_length hy (Nat.zero_le N) le_rfl).1
  rw [e0, eN, Nat.cast_zero, sub_zero, ← le_div_iff₀' hb] at hl
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set T := (n:ℝ)^(1/3:ℝ)
  have h2 : (N:ℝ)*(defectConst C c M*T^2) ≤ T*(v-u)/b*(defectConst C c M*T^2) :=
    mul_le_mul_of_nonneg_right hl (by positivity)
  have h3 : T*(v-u)/b*(defectConst C c M*T^2) = defectConst C c M / b * (v-u) * n := by
    rw [e3]; field_simp
  have h4 : 0 ≤ (N:ℝ)*(defectConst C c M*T^2) := by positivity
  linarith

end var

/-! ### All large n -/

theorem Sloped.regular (h : Sloped f) (hf : Continuous f) : Regular f where
  cont := hf
  h1 := h.h1
  pos := h.pos
  lip := by obtain ⟨Λ, -, h1⟩ := h.lip; exact ⟨Λ, h1⟩

/-- Lengths in units of n^{-1/3}. -/
theorem unit_length (hn : 0 < n) {d : ℝ} :
    b*(n:ℝ)^(-(1/3):ℝ) ≤ d ↔ b ≤ (n:ℝ)^(1/3:ℝ)*d := by
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_iff₀' hT0]

/-- **Lemma 8'.** Cut an interval into K windows of length at least b n^{-1/3}. The variance of the
defect is at most C K n^{2/3}. The variance of the count of an interval [u,v) of length at least
b n^{-1/3} is at most C (v-u) n. -/
theorem defect_variance (hr : Regular f) (hK : HasCutter f) : ∃ b C : ℝ, 0 < b ∧
    ∀ᶠ n : ℕ in atTop,
      (∀ (K : ℕ) (z : ℕ → ℝ), 0 ≤ z 0 → z K ≤ 1 →
        (∀ a < K, b*(n:ℝ)^(-(1/3):ℝ) ≤ z (a+1) - z a) → ∀ win, IsWin win →
        Var[fun w => win f n (z 0) (z K) w - ∑ a ∈ Finset.range K, win f n (z a) (z (a+1)) w;
          poissonSample (densLaw f) n] ≤ C * K * (n:ℝ)^(2/3:ℝ)) ∧
      ∀ u v, 0 ≤ u → v ≤ 1 → b*(n:ℝ)^(-(1/3):ℝ) ≤ v - u → ∀ win, IsWin win →
        Var[win f n u v; poissonSample (densLaw f) n] ≤ C * (v-u) * n := by
  have := hr.h1.prob
  obtain ⟨b, C, c, M, hb, hC, hc, h⟩ := exists_tools hr hK
  refine ⟨b, max (defectConst C c M) (defectConst C c M / b), hb, ?_⟩
  filter_upwards [h] with n hT
  have hn := hT.npos
  refine ⟨fun K z h0 h1 hz win hw => ?_, fun u v hu hv huv win hw => ?_⟩
  · refine (defect_variance_at hT hr.cont hb hC.le hc hw z h0 h1
      fun a ha => (unit_length hn).mp (hz a ha)).trans ?_
    rw [(cube_scale n).2.2]
    gcongr
    exact le_max_left _ _
  · have h2 := (unit_length hn).mp huv
    have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have h3 : 0 < v - u := pos_of_mul_pos_right (hb.trans_le h2) hT0.le
    refine (window_variance_at hT hr.cont hb hC.le hc hw hu hv h2).trans ?_
    gcongr
    exact le_max_right _ _

/-- **The defect at a fixed point** has a fourth moment of order n^{4/3}. -/
theorem defect_four (hr : Regular f) (hK : HasCutter f) : ∃ C : ℝ, ∀ q ∈ Ioo (0:ℝ) 1,
    ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
      Integrable (fun w => (win f n 0 1 w - win f n 0 q w - win f n q 1 w)^4)
        (poissonSample (densLaw f) n) ∧
      ∫ w, (win f n 0 1 w - win f n 0 q w - win f n q 1 w)^4 ∂poissonSample (densLaw f) n ≤
        C * (n:ℝ)^(4/3:ℝ) := by
  obtain ⟨b, C, hb, h⟩ := point_defect hr hK
  refine ⟨C, fun q hq => ?_⟩
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h, h1.eventually_ge_atTop (b/q), h1.eventually_ge_atTop (b/(1-q))]
    with n h h2 h3 win hw
  rw [div_le_iff₀ hq.1] at h2
  rw [div_le_iff₀ (sub_pos.mpr hq.2)] at h3
  obtain ⟨i1, i2⟩ := h 0 q 1 le_rfl le_rfl (by simpa using h2) h3 win hw
  have e : (n:ℝ)^(4/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^4 := by
    rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have e4 (x : ℝ) : |x|^4 = x^4 := Even.pow_abs (by decide) x
  simp only [e4] at i1 i2
  rw [e]
  exact ⟨i1, i2⟩

end OracleCount.CLT
