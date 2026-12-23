module

public import CountClt.Stops
public import CountClt.Levels
import CountClt.Covariance
import Mathlib.Tactic

/-! # Draw one block again

Section 6.2 of `oracle/notes/clt-lean.md`, first part. Two configurations with the same data outside
block i. The counts of a problem change only between the stops next to i (`split_diff`). So the
change has a second moment of order n^{2/3}, and it is the same for the row and for a window of it,
if there are stops in the window (`change_moments`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

/-! ### Transfer to a configuration with the same counts -/

section counts
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {W : Ω → Batch} {μ : Measure ℝ}
  [IsProbabilityMeasure μ] {n : ℕ}

theorem HasCounts.map (h : HasCounts Q W μ n) {Z : Batch → ℝ}
    (hZ : Measurable[countField (Ico 0 1)] Z) :
    Measurable (fun ω => Z (W ω)) ∧ Q.map (fun ω => Z (W ω)) = (poissonSample μ n).map Z := by
  have hm : Measurable fun ω => Z (W ω) := @Measurable.comp _ _ _ _ (countField _) _ _ _ hZ h.1
  refine ⟨hm, ?_⟩
  ext E hE
  rw [Measure.map_apply hm hE, Measure.map_apply (hZ.mono (countField_le _) le_rfl) hE]
  exact h.2 _ (hZ hE)

theorem HasCounts.moments (h : HasCounts Q W μ n) {Z : Batch → ℝ} {M : ℕ → ℝ}
    (hZ : Measurable[countField (Ico 0 1)] Z) (hM : Moments (poissonSample μ n) Z M) :
    Moments Q (fun ω => Z (W ω)) M := by
  obtain ⟨hm, he⟩ := h.map hZ
  have hp (k : ℕ) (R : Measure ℝ) : AEStronglyMeasurable (fun x : ℝ => x^k) R :=
    (measurable_id.pow_const k).aestronglyMeasurable
  have hZ' := hM.meas.aemeasurable (μ := poissonSample μ n)
  refine ⟨hm, fun ω => hM.nonneg _, fun k => ?_, fun k => ?_⟩
  · have h1 := (integrable_map_measure (hp k _) hZ').mpr (hM.int k)
    rw [← he] at h1
    exact (integrable_map_measure (hp k _) hm.aemeasurable).mp h1
  · have h1 := integral_map (μ := Q) hm.aemeasurable (hp k _)
    have h2 := integral_map hZ' (hp k _)
    rw [he, h2] at h1
    exact h1.symm.trans_le (hM.le k)

theorem HasCounts.null (h : HasCounts Q W μ n) {E : Set Batch}
    (hE : MeasurableSet[countField (Ico 0 1)] E) (h0 : poissonSample μ n E = 0) :
    ∀ᵐ ω ∂Q, W ω ∉ E := by
  rw [ae_iff]
  simp only [not_not]
  exact (h.2 E hE).trans h0

end counts

variable {f : ℝ → ℝ} {n : ℕ} {b : ℝ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

theorem IsWin.unit_field (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) : Measurable[countField (Ico 0 1)] (win f n u v) :=
  (hw.measurable hf hn huv).mono (countField_mono (Ico_subset_Ico hu hv)) le_rfl

/-! ### The change between the stops -/

section change
variable {y : ℕ → ℝ} {N : ℕ} (hy : ∀ j < N, IsBlock n b (y j) (y (j+1))) (hb : 0 < b)
  {i k : ℕ}
include hy hb

/-- **The counts of a problem change only between the stops.** -/
theorem split_diff (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) (hi : i < N)
    {w w' : Batch} {κ κ' : ℝ} (hL : LeftStop f n y i k w w' κ) (hR : RightStop f n y N i k w w' κ')
    (he : ∀ S, MeasurableSet S → S ⊆ (Ico (y i) (y (i+1)))ᶜ → countIn S w' = countIn S w)
    {s t : ℕ} (hs : s ≤ i) (ht : i < t) (htN : t ≤ N) :
    win f n (y s) (y t) w - win f n (y s) (y t) w' =
      win f n (max (y s) κ) (min (y t) κ') w - win f n (max (y s) κ) (min (y t) κ') w' := by
  have hN : 0 < N := by omega
  have r1 := hR.range hy hb hi
  have r2 := hL.range hy hb hi.le
  have hii : y i < y (i+1) := (hy i hi).lt hb
  have hsi := row_mono hy hb hs hi.le
  have hit : y (i+1) ≤ y t := row_mono hy hb ht htN
  have h1 : y (i+1) ≤ min (y t) κ' := le_min hit r1.1
  obtain ⟨a1, a2⟩ := right_add hy hb hR hw hf hn htN (row_unit hy hb hN (hs.trans hi.le)).1
    (hsi.trans hii.le)
  obtain ⟨b1, b2⟩ := left_add hy hb hL hw hf hn hs hi.le hN
    ((min_le_left _ _).trans (row_unit hy hb hN htN).2) (hii.le.trans h1)
  have c1 : part win f n κ' (y t) w' = part win f n κ' (y t) w :=
    part_congr hw hf hn fun S hS hs => he S hS fun x hx h =>
      (h.2.trans_le r1.1).not_ge (hs hx).1
  have c2 : part win f n (y s) κ w' = part win f n (y s) κ w :=
    part_congr hw hf hn fun S hS hs => he S hS fun x hx h =>
      (r2.2.trans h.1).not_gt (hs hx).2
  rw [a1, a2, b1, b2, c1, c2]; ring

variable [IsProbabilityMeasure (densLaw f)] {C c : ℝ} {M : ℕ → ℝ} (hT : Tools f b C c M n)
  (hC : 0 ≤ C) {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
  {W W' : Ω → Batch} (hW : HasCounts Q W (densLaw f) n) (hW' : HasCounts Q W' (densLaw f) n)
include hT hW

omit hb [IsProbabilityMeasure Q] in
/-- The envelope for the row of blocks from lo to hi. -/
theorem row_envelope {lo hi m : ℕ} (hlo : lo < hi) (hhi : hi ≤ N) (hm : hi - lo ≤ m) :
    ∃ Z : Batch → ℝ, Measurable[countField (Ico 0 1)] Z ∧
      Moments (poissonSample (densLaw f) n) Z (fun q => |M q| * (m*(n:ℝ)^(1/3:ℝ))^q) ∧
      ∀ᵐ ω ∂Q, ∀ u v, y lo ≤ u → v ≤ y hi → b/4 ≤ (n:ℝ)^(1/3:ℝ)*(v - u) →
        ∀ win, IsWin win → win f n u v (W ω) ≤ Z (W ω) := by
  obtain ⟨Z, z1, z2, E, e1, e2, e3⟩ := hT.env (hi-lo) (fun j => y (lo+j)) (by omega)
    fun j hj => hy (lo+j) (by omega)
  refine ⟨Z, z1, z2.weaken fun q => ?_, ?_⟩
  · have : ((hi-lo:ℕ):ℝ) ≤ m := by exact_mod_cast hm
    calc _ ≤ |M q| * (((hi-lo:ℕ):ℝ)*(n:ℝ)^(1/3:ℝ))^q := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  · filter_upwards [hW.null e1 e2] with ω hω u v hu hv huv win hw
    exact e3 _ hω u v hu (by rwa [Nat.add_sub_cancel' hlo.le]) huv win hw

/-- The bound for the second moment of the change, for level k. -/
def changeBound (C c : ℝ) (M : ℕ → ℝ) (k : ℕ) : ℝ :=
  √(2*C) * √(512*|M 4|) * 9 * (((k:ℝ)+1)^2 * Real.exp (-(c/2*√k)))

omit hy hb hT hW [IsProbabilityMeasure (densLaw f)] in
theorem changeBound_nonneg (k : ℕ) : 0 ≤ changeBound C c M k := by
  unfold changeBound; positivity

include hC hW'

/-- **Draw block i again.** The change of the row has second moment O(n^{2/3}). The difference
between the changes of the row and of the window of the blocks s, …, t-1 is small, if i is far from
the ends of the window. -/
theorem change_moments (hw : IsWin win) (hf : Continuous f) (hi : i < N)
    (he : ∀ ω S, MeasurableSet S → S ⊆ (Ico (y i) (y (i+1)))ᶜ →
      countIn S (W' ω) = countIn S (W ω)) {s t : ℕ} (hs : s ≤ i) (ht : i < t) (htN : t ≤ N) :
    (∫ ω, |win f n (y 0) (y N) (W ω) - win f n (y 0) (y N) (W' ω)|^2 ∂Q ≤
      ∑ k ∈ Finset.Ico 0 N, changeBound C c M k * ((n:ℝ)^(1/3:ℝ))^2) ∧
    ∫ ω, |(win f n (y 0) (y N) (W ω) - win f n (y 0) (y N) (W' ω)) -
        (win f n (y s) (y t) (W ω) - win f n (y s) (y t) (W' ω))|^2 ∂Q ≤
      ∑ k ∈ Finset.Ico (min (i-s) (t-1-i)) N, changeBound C c M k * ((n:ℝ)^(1/3:ℝ))^2 := by
  have hn := hT.npos
  have hN : 0 < N := by omega
  set T := (n:ℝ)^(1/3:ℝ) with hTd
  have hT0 : 0 < T := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  let F (k : ℕ) : Set Ω := {ω | ∀ κ, ¬ RightStop f n y N i k (W ω) (W' ω) κ} ∪
    {ω | ∀ κ, ¬ LeftStop f n y i k (W ω) (W' ω) κ}
  have hFN : F N = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω => ?_
    rcases hω with hω | hω
    · exact hω _ (Or.inl ⟨Nat.le_add_left _ _, rfl⟩)
    · exact hω _ (Or.inl ⟨hi, rfl⟩)
  have hFp (k : ℕ) : Q.real (F k) ≤ 2*C*Real.exp (-(c*√k)) := by
    refine (measureReal_union_le _ _).trans ?_
    have h1 := right_likely hy hb (k := k) hT hC Q hW hW' (i := i) fun ω S hS hs => he ω S hS
      fun x hx h => h.2.not_ge (hs hx).1
    have h2 := left_likely hy hb (k := k) hT hC Q hW hW' hi.le fun ω S hS hs => he ω S hS
      fun x hx h => h.1.not_gt (hs hx).2
    linarith
  -- the envelopes
  have env (k : ℕ) := row_envelope hy hT Q hW (lo := i-k) (hi := min (i+k+1) N) (m := 2*k+1)
    (by omega) (min_le_right _ _) (by omega)
  have env' (k : ℕ) := row_envelope hy hT Q hW' (lo := i-k) (hi := min (i+k+1) N) (m := 2*k+1)
    (by omega) (min_le_right _ _) (by omega)
  choose Z z1 z2 z3 using env
  choose Z' z1' z2' z3' using env'
  let U (k : ℕ) (ω : Ω) : ℝ := 2*(Z k (W ω) + Z' k (W' ω))
  let A (k q : ℕ) : ℝ := 2*4^q*|M q| * (((2*k+1:ℕ):ℝ)*T)^q
  have hU (k : ℕ) : Moments Q (U k) (A k) := by
    refine (((hW.moments (z1 k) (z2 k)).add (hW'.moments (z1' k) (z2' k))).const_mul
      zero_le_two).weaken fun q => ?_
    have h1 : (2:ℝ)^q*2^(q-1) ≤ 4^q := by
      calc (2:ℝ)^q*2^(q-1) ≤ 2^q*2^q := by gcongr <;> norm_num
        _ = 4^q := by rw [← mul_pow]; norm_num
    calc _ = ((2:ℝ)^q*2^(q-1))*(2*(|M q| * (((2*k+1:ℕ):ℝ)*T)^q)) := by ring
      _ ≤ 4^q*(2*(|M q| * (((2*k+1:ℕ):ℝ)*T)^q)) := by gcongr
      _ = _ := by simp only [A]; ring
  -- one difference
  have key (k : ℕ) {ω : Ω} (hω : ω ∉ F k) : ∃ κ κ', y (i-k) ≤ κ ∧ κ ≤ y i ∧ y (i+1) ≤ κ' ∧
      κ' ≤ y (min (i+k+1) N) ∧ ∀ s t, s ≤ i → i < t → t ≤ N →
        win f n (y s) (y t) (W ω) - win f n (y s) (y t) (W' ω) =
          win f n (max (y s) κ) (min (y t) κ') (W ω) -
            win f n (max (y s) κ) (min (y t) κ') (W' ω) := by
    simp only [F, mem_union, mem_ofPred_eq, not_or, not_forall, not_not] at hω
    obtain ⟨⟨κ', hR⟩, κ, hL⟩ := hω
    have r1 := hR.range hy hb hi
    have r2 := hL.range hy hb hi.le
    exact ⟨κ, κ', r2.1, r2.2, r1.1, r1.2, fun s t hs ht htN =>
      split_diff hy hb hw hf hn hi hL hR (he ω) hs ht htN⟩
  have size (k : ℕ) : ∀ᵐ ω ∂Q, ω ∉ F k → ∀ s t, s ≤ i → i < t → t ≤ N →
      |win f n (y s) (y t) (W ω) - win f n (y s) (y t) (W' ω)| ≤ Z k (W ω) + Z' k (W' ω) := by
    filter_upwards [z3 k, z3' k] with ω h1 h2 hω s t hs ht htN
    obtain ⟨κ, κ', k1, k2, k3, k4, k5⟩ := key k hω
    rw [k5 s t hs ht htN]
    have g1 : max (y s) κ ≤ y i := max_le (row_mono hy hb hs hi.le) k2
    have g2 : y (i+1) ≤ min (y t) κ' := le_min (row_mono hy hb ht htN) k3
    have g3 := (hy i hi).2.2.1
    have g4 : b/4 ≤ T*(min (y t) κ' - max (y s) κ) := by
      have : T*(y (i+1) - y i) ≤ T*(min (y t) κ' - max (y s) κ) :=
        mul_le_mul_of_nonneg_left (by linarith) hT0.le
      linarith
    have g5 := g1.trans_lt (((hy i hi).lt hb).trans_le g2)
    have a1 := h1 _ _ (k1.trans (le_max_right _ _)) ((min_le_right _ _).trans k4) g4 win hw
    have a2 := h2 _ _ (k1.trans (le_max_right _ _)) ((min_le_right _ _).trans k4) g4 win hw
    have a3 := (hw.range hf hn g5 (W ω)).1
    have a4 := (hw.range hf hn g5 (W' ω)).1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- the bound
  have bound (h : ℕ) (D : Ω → ℝ) (hD : Measurable D)
      (h1 : ∀ k ≤ N, ∀ᵐ ω ∂Q, ω ∉ F k → |D ω| ≤ U k ω)
      (h0 : ∀ k ≤ N, k ≤ h → ∀ ω ∉ F k, D ω = 0) :
      ∫ ω, |D ω|^2 ∂Q ≤ ∑ k ∈ Finset.Ico h N, changeBound C c M k * T^2 := by
    refine (levels hD two_ne_zero (fun k _ => hU k) hFN (fun k _ => hFp k) h1 h0).2.trans ?_
    refine Finset.sum_le_sum fun k _ => ?_
    have e1 : √(2*C*Real.exp (-(c*√k))) = √(2*C)*Real.exp (-(c/2*√k)) := by
      have : Real.exp (-(c*√k)) = Real.exp (-(c/2*√k))^2 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [Real.sqrt_mul (by positivity), this, Real.sqrt_sq (Real.exp_pos _).le]
    have e2 : √(A (k+1) (2*2)) = √(512*|M 4|)*(((2*(k+1)+1:ℕ):ℝ)*T)^2 := by
      have : A (k+1) (2*2) = (512*|M 4|)*((((2*(k+1)+1:ℕ):ℝ)*T)^2)^2 := by simp only [A]; ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [e1, e2]
    have e3 : ((2*(k+1)+1:ℕ):ℝ) ≤ 3*((k:ℝ)+1) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    calc _ ≤ √(2*C)*Real.exp (-(c/2*√k)) * (√(512*|M 4|)*((3*((k:ℝ)+1))*T)^2) := by gcongr
      _ = _ := by unfold changeBound; ring
  have meas {s t : ℕ} (hs : s ≤ i) (ht : i < t) (htN : t ≤ N) :
      Measurable fun ω => win f n (y s) (y t) (W ω) - win f n (y s) (y t) (W' ω) := by
    have h1 := hw.unit_field hf hn (row_unit hy hb hN (hs.trans hi.le)).1
      (((row_mono hy hb hs hi.le).trans_lt ((hy i hi).lt hb)).trans_le (row_mono hy hb ht htN))
      (row_unit hy hb hN htN).2
    exact (hW.map h1).1.sub (hW'.map h1).1
  have nn (k : ℕ) (ω : Ω) : 0 ≤ Z k (W ω) + Z' k (W' ω) :=
    add_nonneg ((z2 k).nonneg _) ((z2' k).nonneg _)
  constructor
  · refine bound 0 _ (meas (Nat.zero_le _) hi le_rfl) (fun k _ => ?_) fun k _ hk ω hω => ?_
    · filter_upwards [size k] with ω h1 hω
      have := h1 hω 0 N (Nat.zero_le _) hi le_rfl
      simp only [U]; linarith [nn k ω]
    · -- at level zero there are no cuts
      obtain rfl : k = 0 := by omega
      exfalso
      simp only [F, mem_union, mem_ofPred_eq, not_or, not_forall, not_not] at hω
      obtain ⟨⟨κ', hR⟩, -⟩ := hω
      rcases hR with ⟨h1, -⟩ | ⟨j, h1, h2, -⟩ <;> omega
  · refine bound _ _ ((meas (Nat.zero_le _) hi le_rfl).sub (meas hs ht htN)) (fun k _ => ?_)
      fun k _ hk ω hω => ?_
    · filter_upwards [size k] with ω h1 hω
      have h2 := h1 hω 0 N (Nat.zero_le _) hi le_rfl
      have h3 := h1 hω s t hs ht htN
      have h4 := abs_sub (win f n (y 0) (y N) (W ω) - win f n (y 0) (y N) (W' ω))
        (win f n (y s) (y t) (W ω) - win f n (y s) (y t) (W' ω))
      simp only [U]; linarith
    · obtain ⟨κ, κ', k1, k2, k3, k4, k5⟩ := key k hω
      have hk1 : k ≤ i - s := hk.trans (min_le_left _ _)
      have hk2 : k ≤ t-1-i := hk.trans (min_le_right _ _)
      have g1 : y s ≤ κ := (row_mono hy hb (by omega) (by omega)).trans k1
      have g2 : κ' ≤ y t := k4.trans (row_mono hy hb (by omega) htN)
      have g3 : y 0 ≤ κ := (row_mono hy hb (Nat.zero_le _) (by omega)).trans g1
      have g4 : κ' ≤ y N := g2.trans (row_mono hy hb htN le_rfl)
      rw [k5 0 N (Nat.zero_le _) hi le_rfl, k5 s t hs ht htN, max_eq_right g1, max_eq_right g3,
        min_eq_right g2, min_eq_right g4, sub_self]

end change

end OracleCount.CLT
