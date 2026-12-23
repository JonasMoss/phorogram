module

public import AlmostSure.FinalUps
public import AlmostSure.FewMoving
public import SharpCount.DeficitEvents
import Mathlib.Tactic

/-! # Windows chosen after the sample

The count for the windows of S12 is the largest value of (number of bins with an up-crossing in the
windows of S) minus λ times the number of windows, over all sets S of grid windows. It satisfies
`IsCount`. This file has the count and the comparison with up-crossings for one sample. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {a b T c lo : ℝ} {q : ℝ × ℝ} {n M : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- A maximum of finitely many counts with nonnegative prices, one of them zero. -/
theorem IsCount.sup {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {A : ι → Batch → Bins → ℝ}
    {c : ι → ℝ} (hA : ∀ i ∈ s, IsCount a b (A i)) (hc : ∀ i ∈ s, 0 ≤ c i) (h0 : ∃ i ∈ s, c i = 0) :
    IsCount a b fun w P => s.sup' hs fun i => A i w P - c i := by
  refine ⟨fun w => ?_, fun w P Q hP hQ => ?_, fun w P hP => ?_, fun P hP => ?_⟩
  · obtain ⟨i, hi, h1⟩ := h0
    refine le_antisymm (Finset.sup'_le hs _ fun j hj => ?_) ?_
    · rw [(hA j hj).empty]; linarith [hc j hj]
    · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ hi)
      rw [(hA i hi).empty, h1, sub_zero]
  · have key {P Q : Bins} (hP : Good w a b P) (hQ : Good w a b Q) :
        (s.sup' hs fun i => A i w P - c i) ≤
          (s.sup' hs fun i => A i w Q - c i) + (symmDiff P Q).card := by
      refine Finset.sup'_le hs _ fun i hi => ?_
      have h1 := (abs_le.mp ((hA i hi).lip w P Q hP hQ)).2
      have h2 := Finset.le_sup' (fun i => A i w Q - c i) hi
      linarith
    have h1 := key hP hQ
    have h2 := key hQ hP
    rw [symmDiff_comm] at h2
    rw [abs_le]
    constructor <;> linarith
  · have h1 (i) (hi : i ∈ s) := (hA i hi).shift w P hP
    choose! δ h2 h3 using h1
    obtain ⟨δ₀, k1, -, k2⟩ := exists_common s δ h2
    refine ⟨δ₀, k1, fun σ hσ => Finset.sup'_congr hs rfl fun i hi => ?_⟩
    rw [h3 i hi σ fun e he => ?_]
    obtain ⟨⟨h4, h5, h6⟩, h7, h8⟩ := hσ e he
    have := k2 i hi
    exact ⟨⟨by linarith, h5, h6⟩, by linarith, h8⟩
  · let _ : MeasurableSpace Batch := regionField a b
    have h1 := Finset.measurable_sup' hs (f := fun i w => A i w P - c i) fun i hi =>
      ((hA i hi).meas P hP).sub_const (c i)
    have h2 : (fun w => s.sup' hs fun i => A i w P - c i) =
        s.sup' hs fun i w => A i w P - c i := funext fun w => by
      rw [Finset.sup'_apply]
    rw [h2]
    exact h1

/-- The points of q with time in one of the grid windows of S. The time is T F. -/
def win (f : ℝ → ℝ) (T : ℝ) (q : ℝ × ℝ) (S : Finset ℕ) : Set ℝ :=
  {x ∈ Icc q.1 q.2 | ∃ j ∈ S, T * prim f x ∈ Icc (j:ℝ) (j+1)}

theorem win_mono {S S' : Finset ℕ} (h : S ⊆ S') : win f T q S ⊆ win f T q S' :=
  fun _ ⟨h1, j, h2, h3⟩ => ⟨h1, j, h h2, h3⟩

theorem win_measurable (hf : Continuous f) (T : ℝ) (q : ℝ × ℝ) (S : Finset ℕ) :
    MeasurableSet (win f T q S) := by
  have h1 : win f T q S = Icc q.1 q.2 ∩ ⋃ j ∈ S, (fun x => T * prim f x) ⁻¹' Icc (j:ℝ) (j+1) := by
    ext x
    simp only [win, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_preimage, exists_prop]
  rw [h1]
  exact measurableSet_Icc.inter (Finset.measurableSet_biUnion _ fun j _ =>
    ((prim_cont hf).const_mul T).measurable measurableSet_Icc)

/-- The largest value of bins in the windows S minus c |S|. -/
def winCount (f : ℝ → ℝ) (T : ℝ) (q : ℝ × ℝ) (c : ℝ) (M : ℕ) (w : Batch) (P : Bins) : ℝ :=
  (Finset.range M).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ fun S =>
    ∑ e ∈ P, 1 * kindWeight (win f T q S) (-1) 0 w e - c * S.card

theorem isCount_win (hf : Continuous f) (T : ℝ) (q : ℝ × ℝ) (hc : 0 ≤ c) (M : ℕ) :
    IsCount a b (winCount f T q c M) :=
  IsCount.sup _ _ (A := fun S w P => ∑ e ∈ P, 1 * kindWeight (win f T q S) (-1) 0 w e)
    (c := fun S => c * S.card)
    (fun S _ => isCount_kind (win_measurable hf T q S) (-1) 0 (by norm_num))
    (fun S _ => by positivity) ⟨∅, Finset.empty_mem_powerset _, by simp⟩

theorem kindWeight_mono {Z Z' : Set ℝ} {α β : ℝ} {w : Batch} {e : ℝ × ℝ}
    (h : HasKind Z α β w e → HasKind Z' α β w e) :
    kindWeight Z α β w e ≤ kindWeight Z' α β w e := by
  unfold kindWeight
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (h2 (h h1)).elim
  · exact zero_le_one
  · exact le_rfl

theorem HasKind.mono {Z Z' : Set ℝ} {α β : ℝ} {w : Batch} {e : ℝ × ℝ} (hZ : Z ⊆ Z')
    (h : HasKind Z α β w e) : HasKind Z' α β w e := by
  obtain ⟨i, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨i, ⟨hZ h1, h2⟩, h3⟩

/-- **From up-crossings to the count.** If few windows contain few up-crossings, then the sum of the
window counts over the blocks is small. -/
theorem total_win_le {r D k : ℝ} (hB : FreePartition B) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hi : Function.Injective X) (hF : ∀ e ∈ B, Full (draw n X) e.1 e.2) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hD : (ups X B univ : ℝ) ≤ D) (hk : D ≤ c * k)
    (hS : ∀ S : Finset ℕ, (S.card:ℝ) ≤ k → (ups X B (win f T q S) : ℝ) ≤ r) :
    total (fun _ => winCount f T q c M) (blockNum n) (ends n) (draw n X) B ≤ r := by
  classical
  have h1 (J : ℕ) := Finset.exists_mem_eq_sup' (⟨∅, Finset.empty_mem_powerset _⟩ :
    (Finset.range M).powerset.Nonempty) fun S =>
      ∑ e ∈ occ (draw n X) (within (ends n J) (ends n (J+1)) B),
        1 * kindWeight (win f T q S) (-1) 0 (draw n X) e - c * S.card
  choose S _ h2 using h1
  let S₀ := (Finset.range (blockNum n)).biUnion S
  have h3 : total (fun _ => winCount f T q c M) (blockNum n) (ends n) (draw n X) B ≤
      ups X B (win f T q S₀) - c * S₀.card := by
    have h4 : (S₀.card:ℝ) ≤ ∑ J ∈ Finset.range (blockNum n), ((S J).card:ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h5 := blocks_le (n := n) hB (S := occ (draw n X) B) (Finset.filter_subset _ _)
      (φ := kindWeight (win f T q S₀) (-1) 0 (draw n X)) fun e => (kindWeight_mem _ _ _ _ _).1
    rw [kind_sum hB hX hi hF le_rfl le_rfl, kindUps_ups] at h5
    refine le_trans ?_ (sub_le_sub h5 (mul_le_mul_of_nonneg_left h4 hc))
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun J hJ => ?_
    change winCount f T q c M (draw n X) (occ (draw n X) (within (ends n J) (ends n (J+1)) B)) ≤ _
    rw [winCount, h2 J, occ_within]
    refine sub_le_sub_right (Finset.sum_le_sum fun e _ => ?_) _
    rw [one_mul]
    exact kindWeight_mono (HasKind.mono (win_mono (Finset.subset_biUnion_of_mem S hJ)))
  refine h3.trans ?_
  by_cases h6 : (S₀.card:ℝ) ≤ k
  · have := hS S₀ h6
    have : 0 ≤ c * S₀.card := by positivity
    linarith
  · have h7 : (ups X B (win f T q S₀) : ℝ) ≤ ups X B univ := by
      exact_mod_cast kindUps_mono (subset_univ _) le_rfl le_rfl
    have := mul_le_mul_of_nonneg_left (not_le.mp h6).le hc
    linarith

theorem card_le_two {s : Finset ℕ} (h : ∀ i ∈ s, ∀ j ∈ s, j ≤ i+1) : s.card ≤ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have h1 : s ⊆ {s.min' hs, s.min' hs + 1} := fun j hj => by
      have h2 := s.min'_le j hj
      have h3 := h _ (s.min'_mem hs) j hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card h1).trans (Finset.card_le_two)

open Classical in
/-- The windows of S that meet the block J. -/
def meet (f : ℝ → ℝ) (T : ℝ) (q : ℝ × ℝ) (n : ℕ) (S : Finset ℕ) (J : ℕ) : Finset ℕ :=
  {j ∈ S | ∃ x ∈ Icc q.1 q.2 ∩ Ico (ends n J) (ends n (J+1)), T * prim f x ∈ Icc (j:ℝ) (j+1)}

/-- Each window meets at most two blocks. -/
theorem sum_meet (hf : Continuous f) (hlo : ∀ x ∈ Icc q.1 q.2, lo ≤ f x) (hT : 0 < T)
    (hn : 0 < n) (hK : (blockNum n : ℝ) < lo * T) (S : Finset ℕ) :
    ∑ J ∈ Finset.range (blockNum n), ((meet f T q n S J).card : ℝ) ≤ 2 * S.card := by
  classical
  have hK0 : (0:ℝ) < blockNum n := by exact_mod_cast blockNum_pos hn
  simp only [meet, Finset.card_filter]
  push_cast
  rw [Finset.sum_comm, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_boole]
  refine le_trans (Nat.cast_le.mpr (card_le_two fun I hI J hJ => ?_)) (by norm_num)
  obtain ⟨-, x, ⟨x1, x2⟩, x3⟩ := Finset.mem_filter.mp hI
  obtain ⟨-, y, ⟨y1, y2⟩, y3⟩ := Finset.mem_filter.mp hJ
  by_contra! hIJ
  have h1 : ends n (I+1) + 1/blockNum n ≤ ends n J := by
    rw [ends, ends, ← add_div, div_le_div_iff_of_pos_right hK0]
    exact_mod_cast hIJ
  have h2 : 1/(blockNum n:ℝ) < y - x := by linarith [x2.2, y2.1]
  have h3 : 0 < 1/(blockNum n:ℝ) := by positivity
  have h4 := prim_lower hf (u := x) (v := y) (m := lo) (by linarith)
    fun t ht => hlo t ⟨x1.1.trans ht.1, ht.2.trans y1.2⟩
  have hlo0 : 0 < lo := pos_of_mul_pos_left (hK0.trans hK) hT.le
  have h5 : 1 < lo*T*(y-x) := by
    refine lt_trans ?_ (mul_lt_mul_of_pos_left h2 (by positivity))
    rw [mul_one_div, one_lt_div hK0]; exact hK
  have h6 := mul_le_mul_of_nonneg_left h4 hT.le
  have := x3.1
  have := y3.2
  linarith

/-- **From the count to up-crossings**, for any set S of grid windows. -/
theorem ups_win_le (hf : Continuous f) (hlo : ∀ x ∈ Icc q.1 q.2, lo ≤ f x) (hT : 0 < T)
    (hn : 0 < n) (hK : (blockNum n : ℝ) < lo * T) (hB : FreePartition B)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X)
    (hF : ∀ e ∈ B, Full (draw n X) e.1 e.2) (hc : 0 ≤ c) {S : Finset ℕ} (hS : S ⊆ Finset.range M) :
    (ups X B (win f T q S) : ℝ) ≤
      total (fun _ => winCount f T q c M) (blockNum n) (ends n) (draw n X) B +
        2 * c * S.card + blockNum n := by
  classical
  have h1 := (abs_le.mp (blocks_sum hn hB (S := occ (draw n X) B) (Finset.filter_subset _ _)
    (φ := kindWeight (win f T q S) (-1) 0 (draw n X)) fun e => by
      have h := kindWeight_mem (win f T q S) (-1) 0 (draw n X) e
      rw [abs_of_nonneg h.1]; exact h.2)).2
  rw [kind_sum hB hX hi hF le_rfl le_rfl, kindUps_ups] at h1
  have h2 := mul_le_mul_of_nonneg_left (sum_meet hf hlo hT hn hK S) hc
  suffices h3 : ∑ J ∈ Finset.range (blockNum n), ∑ e ∈ within (ends n J) (ends n (J+1))
      (occ (draw n X) B), kindWeight (win f T q S) (-1) 0 (draw n X) e ≤
      total (fun _ => winCount f T q c M) (blockNum n) (ends n) (draw n X) B +
        c * ∑ J ∈ Finset.range (blockNum n), ((meet f T q n S J).card : ℝ) by linarith
  rw [total, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [← sub_le_iff_le_add, occ_within]
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_powerset.mpr
    ((Finset.filter_subset _ S).trans hS) : meet f T q n S J ∈ _))
  refine sub_le_sub_right (Finset.sum_le_sum fun e he => ?_) _
  rw [one_mul]
  refine kindWeight_mono fun ⟨i, ⟨⟨h4, j, h5, h6⟩, h7⟩, h8⟩ => ⟨i, ⟨⟨h4, j, ?_, h6⟩, h7⟩, h8⟩
  obtain ⟨-, h9, h10⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨h5, _, ⟨h4, h9.trans h7.1, h7.2.trans_le h10⟩, h6⟩

end OracleCount.AlmostSure
