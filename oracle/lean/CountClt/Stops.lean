module

public import CountClt.RunProb
public import CountClt.Unordered
public import CountClt.Envelope
public import CountClt.IntervalMeas
import Mathlib.Tactic

/-! # Cuts next to a block

The tools for section 6.2 of `oracle/notes/clt-lean.md`. For a row of blocks and one block i of it,
a stop is a cut in one of the k next blocks, or the end of the row if this end is near. A problem
between block ends splits at its stops (`right_add`, `left_add`). `Tools` collects the two
estimates: there is no cut in k blocks with probability at most C exp(-c√k), and the counts between
stops have an envelope. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

/-- The assumptions on the density: Lipschitz and positive on [0,1]. -/
structure Regular (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  h1 : H1Density f
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x
  lip : ∃ Λ : ℝ, ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ Λ*(y - x)

variable {f : ℝ → ℝ} {n : ℕ} {b : ℝ}

/-- κ is a cut of the block [c,d) for both configurations, in the middle half. -/
def Common (f : ℝ → ℝ) (n : ℕ) (c d κ : ℝ) (w w' : Batch) : Prop :=
  Splits f n w c d κ ∧ Splits f n w' c d κ ∧ (3*c + d)/4 ≤ κ ∧ κ ≤ (c + 3*d)/4

/-! ### The two estimates -/

/-- The estimates for one n. -/
structure Tools (f : ℝ → ℝ) (b C c : ℝ) (M : ℕ → ℝ) (n : ℕ) [IsProbabilityMeasure (densLaw f)] :
    Prop where
  npos : 0 < n
  run : ∀ (k : ℕ) (y : ℕ → ℝ), (∀ j < k, IsBlock n b (y j) (y (j+1))) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (W W' : Ω → Batch),
      HasCounts Q W (densLaw f) n → HasCounts Q W' (densLaw f) n →
      (∀ ω S, MeasurableSet S → S ⊆ Ico (y 0) (y k) → countIn S (W' ω) = countIn S (W ω)) →
      Q.real {ω | ∀ j < k, ∀ κ, ¬ Common f n (y j) (y (j+1)) κ (W ω) (W' ω)} ≤
        C * Real.exp (-(c*√k))
  env : ∀ (k : ℕ) (y : ℕ → ℝ), 0 < k → (∀ j < k, IsBlock n b (y j) (y (j+1))) →
    ∃ Z : Batch → ℝ, Measurable[countField (Ico 0 1)] Z ∧
      Moments (poissonSample (densLaw f) n) Z (fun q => M q * (k*(n:ℝ)^(1/3:ℝ))^q) ∧
      ∃ E : Set Batch, MeasurableSet[countField (Ico 0 1)] E ∧
        poissonSample (densLaw f) n E = 0 ∧
        ∀ w ∉ E, ∀ u v, y 0 ≤ u → v ≤ y k → b/4 ≤ (n:ℝ)^(1/3:ℝ)*(v - u) →
          ∀ win, IsWin win → win f n u v w ≤ Z w

/-- The extreme counts depend on the counts in the interval only. -/
theorem IsWin.congr {win} (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) {u v : ℝ} (h : u < v)
    {w w' : Batch} (he : ∀ S, MeasurableSet S → S ⊆ Ico u v → countIn S w' = countIn S w) :
    win f n u v w' = win f n u v w := field_congr (hw.measurable hf hn h) he

theorem densLaw_outside (h : H1Density f) : densLaw f (Ico (0:ℝ) 1)ᶜ = 0 := by
  have := h.prob
  have h1 : (densLaw f).real (Ico 0 1) = 1 := by
    rw [densLaw_mass h le_rfl zero_le_one le_rfl]; exact h.mass
  have h2 := probReal_compl_eq_one_sub (μ := densLaw f) (measurableSet_Ico (a := (0:ℝ)) (b := 1))
  rw [h1, sub_self] at h2
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h2

/-- Both estimates for one n, from the cuts in the blocks and the envelope of a row. -/
theorem tools_at (hf : Continuous f) (hd : H1Density f) [IsProbabilityMeasure (densLaw f)]
    {B p C c : ℝ} {G : ℕ → ℝ → ℝ → Set Batch} {τ : ℕ → ℝ → ℝ → Batch → ℝ} {M : ℕ → ℝ} (hb : 0 < b)
    (hn : 0 < n) (hC : Cutter f b B p G τ n)
    (hrun : ∀ (k : ℕ) (y : ℕ → ℝ), (∀ j < k, IsBlock n b (y j) (y (j+1))) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (W W' : Ω → Batch),
        HasCounts Q W (densLaw f) n → HasCounts Q W' (densLaw f) n →
        (∀ ω S, MeasurableSet S → S ⊆ Ico (y 0) (y k) → countIn S (W' ω) = countIn S (W ω)) →
        Q.real {ω | ∀ j < k, ¬ (W ω ∈ G n (y j) (y (j+1)) ∧ Guard f n B (y j) (y (j+1)) (W ω) ∧
          Guard f n B (y j) (y (j+1)) (W' ω))} ≤ C * Real.exp (-(c*√k)))
    (hM : ∀ (k : ℕ) (y : ℕ → ℝ), 0 ≤ y 0 → y k ≤ 1 →
      (∀ j < k, y (j+1) - y j ≤ 2*b*(n:ℝ)^(-(1/3):ℝ)) → b/4*(n:ℝ)^(-(1/3):ℝ) ≤ y k - y 0 →
      ∃ Y : Batch → ℝ, Moments (poissonSample (densLaw f) n) Y
          (fun q => M q * (k*(n:ℝ)^(1/3:ℝ))^q) ∧
        ∀ᵐ w ∂poissonSample (densLaw f) n, ∀ a c, y 0 ≤ a → c ≤ y k →
          b/4*(n:ℝ)^(-(1/3):ℝ) ≤ c-a → ∀ win, IsWin win → win f n a c w ≤ Y w) :
    Tools f b C c M n := by
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hT : (n:ℝ)^(-(1/3):ℝ) = ((n:ℝ)^(1/3:ℝ))⁻¹ := Real.rpow_neg (by positivity) _
  refine ⟨hn, ?_, ?_⟩
  · intro k y hy Ω _ Q _ W W' hW hW' he
    refine (measureReal_mono ?_).trans (hrun k y hy Q W W' hW hW' he)
    intro ω hω j hj hgood
    obtain ⟨g1, g2, g3⟩ := hgood
    have hbl := hy j hj
    have he' : ∀ S, MeasurableSet S → S ⊆ Ico (y j) (y (j+1)) →
        countIn S (W' ω) = countIn S (W ω) := fun S hS hs => he ω S hS (hs.trans
      (Ico_subset_Ico (row_mono hy hb (Nat.zero_le _) hj.le) (row_mono hy hb hj le_rfl)))
    have h1 : (W' ω ∈ G n (y j) (y (j+1))) = (W ω ∈ G n (y j) (y (j+1))) :=
      field_congr (α := Prop) ((@measurable_mem _ _ (countField _)).mpr (hC.event _ _ hbl)) he'
    have h2 := hC.own _ _ hbl _ _ he'
    have h3 := hC.cut _ _ hbl _ (h1.symm ▸ g1) g3
    rw [h2] at h3
    exact hω j hj _ ⟨hC.cut _ _ hbl _ g1 g2, h3, hC.middle _ _ hbl _ g1⟩
  · intro k y hk hy
    have h0 := row_unit hy hb hk (Nat.zero_le k)
    have h1 := row_unit hy hb hk le_rfl
    have hl := row_length hy (Nat.zero_le k) le_rfl
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨Y, hY, hw⟩ := hM k y h0.1 h1.2 (fun j hj => by
        rw [hT, ← div_eq_mul_inv, le_div_iff₀' hT0]; exact (hy j hj).2.2.2) (by
        rw [hT, ← div_eq_mul_inv, div_le_iff₀' hT0]
        have := hl.1
        push_cast at this
        nlinarith)
    obtain ⟨Z, z1, z2, E, e1, e2, e3⟩ := moments_field (A := Ico (0:ℝ) 1) measurableSet_Ico
      (densLaw_outside hd) (H := fun w Y => ∀ u v, y 0 ≤ u → v ≤ y k →
        b/4 ≤ (n:ℝ)^(1/3:ℝ)*(v - u) → ∀ win, IsWin win → win f n u v w ≤ Y)
      (fun w w' Y he h u v hu hv huv win hwin => by
        have h2 : u < v := by
          have h3 : 0 < (n:ℝ)^(1/3:ℝ)*(v - u) := lt_of_lt_of_le (by positivity) huv
          linarith [pos_of_mul_pos_right h3 hT0.le]
        rw [hwin.congr hf hn h2 fun S hS hs => he S hS
          (hs.trans (Ico_subset_Ico (h0.1.trans hu) (hv.trans h1.2)))]
        exact h u v hu hv huv win hwin) hY (by
        filter_upwards [hw] with w hw u v hu hv huv win hwin
        refine hw u v hu hv ?_ win hwin
        rwa [hT, ← div_eq_mul_inv, div_le_iff₀' hT0])
    exact ⟨Z, z1, z2, E, e1, e2, e3⟩

/-- **Both estimates hold for large n.** -/
theorem exists_tools (hr : Regular f) (hK : HasCutter f) [IsProbabilityMeasure (densLaw f)] :
    ∃ (b C c : ℝ) (M : ℕ → ℝ), 0 < b ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, Tools f b C c M n := by
  obtain ⟨B, hB, hrun⟩ := run_prob hr.h1
  obtain ⟨b, p, G, τ, hb, hp, hC⟩ := hK B hB
  obtain ⟨C, c, hC0, hc0, hrun⟩ := hrun b p G τ hb hp 0
  obtain ⟨M, hM⟩ := envelope_row hr.cont hr.h1 hr.pos hr.lip (b := b/4) (by positivity) (2*b)
  refine ⟨b, C, c, M, hb, hC0, hc0, ?_⟩
  filter_upwards [hC, hM, eventually_gt_atTop 0] with n hC hM hn
  have hself : densLaw f ≤ 2 • densLaw f := by
    rw [two_smul]; exact Measure.le_add_right le_rfl
  exact tools_at hr.cont hr.h1 hb hn hC (fun k y hy _ _ Q _ W W' hW hW' he =>
    hrun n hn hC k y hy (densLaw f) hself (fun x _ => by simp) Q W W' hW hW' he) hM

/-! ### Stops -/

/-- A cut in one of the k blocks on the right of block i, or the end of the row. -/
def RightStop (f : ℝ → ℝ) (n : ℕ) (y : ℕ → ℝ) (N i k : ℕ) (w w' : Batch) (κ : ℝ) : Prop :=
  (N ≤ i + k ∧ κ = y N) ∨ ∃ j, i < j ∧ j ≤ i + k ∧ j < N ∧ Common f n (y j) (y (j+1)) κ w w'

/-- A cut in one of the k blocks on the left of block i, or the start of the row. -/
def LeftStop (f : ℝ → ℝ) (n : ℕ) (y : ℕ → ℝ) (i k : ℕ) (w w' : Batch) (κ : ℝ) : Prop :=
  (i < k ∧ κ = y 0) ∨ ∃ j, i ≤ j + k ∧ j < i ∧ Common f n (y j) (y (j+1)) κ w w'

/-- The count of [u,v), and zero for an empty interval. -/
def part (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (n : ℕ) (u v : ℝ) (w : Batch) : ℝ :=
  if u < v then win f n u v w else 0

theorem part_congr {win} (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) {u v : ℝ}
    {w w' : Batch} (he : ∀ S, MeasurableSet S → S ⊆ Ico u v → countIn S w' = countIn S w) :
    part win f n u v w' = part win f n u v w := by
  unfold part
  split_ifs with h
  · exact hw.congr hf hn h he
  · rfl

section stops
variable {y : ℕ → ℝ} {N : ℕ} (hy : ∀ j < N, IsBlock n b (y j) (y (j+1))) (hb : 0 < b)
  {w w' : Batch} {i k : ℕ} {κ : ℝ}
include hy hb

theorem RightStop.range (h : RightStop f n y N i k w w' κ) (hi : i < N) :
    y (i+1) ≤ κ ∧ κ ≤ y (min (i+k+1) N) := by
  rcases h with ⟨h1, rfl⟩ | ⟨j, h1, h2, h3, h4⟩
  · exact ⟨row_mono hy hb hi le_rfl, by rw [min_eq_right (by omega)]⟩
  · exact ⟨(row_mono hy hb h1 h3.le).trans h4.1.1.1.le,
      h4.1.1.2.le.trans (row_mono hy hb (le_min (by omega) h3) (min_le_right _ _))⟩

theorem LeftStop.range (h : LeftStop f n y i k w w' κ) (hi : i ≤ N) :
    y (i-k) ≤ κ ∧ κ ≤ y i := by
  rcases h with ⟨h1, rfl⟩ | ⟨j, h1, h2, h4⟩
  · exact ⟨by rw [Nat.sub_eq_zero_of_le h1.le], row_mono hy hb (Nat.zero_le _) hi⟩
  · exact ⟨(row_mono hy hb (by omega) (by omega)).trans h4.1.1.1.le,
      h4.1.1.2.le.trans (row_mono hy hb h2 hi)⟩

variable {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- **A problem splits at its right stop.** -/
theorem right_add (h : RightStop f n y N i k w w' κ) (hw : IsWin win) (hf : Continuous f)
    (hn : 0 < n) {t : ℕ} (htN : t ≤ N) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ y (i+1)) :
    win f n u (y t) w = win f n u (min (y t) κ) w + part win f n κ (y t) w ∧
      win f n u (y t) w' = win f n u (min (y t) κ) w' + part win f n κ (y t) w' := by
  have big (hκ : y t ≤ κ) (v : Batch) :
      win f n u (y t) v = win f n u (min (y t) κ) v + part win f n κ (y t) v := by
    rw [min_eq_left hκ, part, ite_eq_right hκ.not_gt, add_zero]
  rcases h with ⟨h1, rfl⟩ | ⟨j, h1, h2, h3, h4⟩
  · exact ⟨big (row_mono hy hb htN le_rfl) w, big (row_mono hy hb htN le_rfl) w'⟩
  · by_cases hj : j < t
    · have h5 : κ < y t := h4.1.1.2.trans_le (row_mono hy hb hj htN)
      have h6 : u ≤ y j := hu'.trans (row_mono hy hb h1 h3.le)
      have h7 := (row_unit hy hb (by omega) htN).2
      rw [min_eq_right h5.le, part, part, ite_eq_left h5, ite_eq_left h5]
      exact ⟨h4.1.add hf hn hu h6 (row_mono hy hb hj htN) h7 hw,
        h4.2.1.add hf hn hu h6 (row_mono hy hb hj htN) h7 hw⟩
    · have h5 : y t ≤ κ := (row_mono hy hb (not_lt.mp hj) h3.le).trans h4.1.1.1.le
      exact ⟨big h5 w, big h5 w'⟩

/-- **A problem splits at its left stop.** -/
theorem left_add (h : LeftStop f n y i k w w' κ) (hw : IsWin win) (hf : Continuous f)
    (hn : 0 < n) {s : ℕ} (hsi : s ≤ i) (hiN : i ≤ N) (hN : 0 < N) {v : ℝ} (hv : v ≤ 1)
    (hv' : y i ≤ v) :
    win f n (y s) v w = part win f n (y s) κ w + win f n (max (y s) κ) v w ∧
      win f n (y s) v w' = part win f n (y s) κ w' + win f n (max (y s) κ) v w' := by
  have big (hκ : κ ≤ y s) (x : Batch) :
      win f n (y s) v x = part win f n (y s) κ x + win f n (max (y s) κ) v x := by
    rw [max_eq_left hκ, part, ite_eq_right hκ.not_gt, zero_add]
  have hsN := hsi.trans hiN
  rcases h with ⟨h1, rfl⟩ | ⟨j, h1, h2, h4⟩
  · exact ⟨big (row_mono hy hb (Nat.zero_le _) hsN) w, big (row_mono hy hb (Nat.zero_le _) hsN) w'⟩
  · by_cases hj : s ≤ j
    · have h5 : y s < κ := (row_mono hy hb hj (by omega)).trans_lt h4.1.1.1
      have h6 : y (j+1) ≤ v := (row_mono hy hb h2 hiN).trans hv'
      have h7 := (row_unit hy hb hN hsN).1
      rw [max_eq_right h5.le, part, part, ite_eq_left h5, ite_eq_left h5]
      exact ⟨h4.1.add hf hn h7 (row_mono hy hb hj (by omega)) h6 hv hw,
        h4.2.1.add hf hn h7 (row_mono hy hb hj (by omega)) h6 hv hw⟩
    · have h5 : κ ≤ y s := h4.1.1.2.le.trans (row_mono hy hb (by omega) hsN)
      exact ⟨big h5 w, big h5 w'⟩

/-! ### Stops are likely -/

variable [IsProbabilityMeasure (densLaw f)] {C c : ℝ} {M : ℕ → ℝ} (hT : Tools f b C c M n)
  (hC : 0 ≤ C) {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
  {W W' : Ω → Batch} (hW : HasCounts Q W (densLaw f) n) (hW' : HasCounts Q W' (densLaw f) n)
include hT hC hW hW'

theorem right_likely (he : ∀ ω S, MeasurableSet S → S ⊆ Ico (y (i+1)) (y N) →
    countIn S (W' ω) = countIn S (W ω)) :
    Q.real {ω | ∀ κ, ¬ RightStop f n y N i k (W ω) (W' ω) κ} ≤ C*Real.exp (-(c*√k)) := by
  by_cases hk : N ≤ i + k
  · have : {ω | ∀ κ, ¬ RightStop f n y N i k (W ω) (W' ω) κ} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => hω _ (Or.inl ⟨hk, rfl⟩)
    rw [this, measureReal_empty]; positivity
  · refine (measureReal_mono ?_).trans (hT.run k (fun m => y (i+1+m)) (fun j hj =>
      hy (i+1+j) (by omega)) Q W W' hW hW' fun ω S hS hs => he ω S hS (hs.trans
        (Ico_subset_Ico_right (row_mono hy hb (by omega) le_rfl))))
    intro ω hω j hj κ hκ
    exact hω κ (Or.inr ⟨i+1+j, by omega, by omega, by omega, hκ⟩)

theorem left_likely (hi : i ≤ N) (he : ∀ ω S, MeasurableSet S → S ⊆ Ico (y 0) (y i) →
    countIn S (W' ω) = countIn S (W ω)) :
    Q.real {ω | ∀ κ, ¬ LeftStop f n y i k (W ω) (W' ω) κ} ≤ C*Real.exp (-(c*√k)) := by
  by_cases hk : i < k
  · have : {ω | ∀ κ, ¬ LeftStop f n y i k (W ω) (W' ω) κ} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => hω _ (Or.inl ⟨hk, rfl⟩)
    rw [this, measureReal_empty]; positivity
  · refine (measureReal_mono ?_).trans (hT.run k (fun m => y (i-k+m)) (fun j hj =>
      hy (i-k+j) (by omega)) Q W W' hW hW' fun ω S hS hs => he ω S hS (hs.trans
        (Ico_subset_Ico (row_mono hy hb (Nat.zero_le _) (by omega)) (by
          rw [Nat.sub_add_cancel (not_lt.mp hk)]))))
    intro ω hω j hj κ hκ
    exact hω κ (Or.inr ⟨i-k+j, by omega, by omega, hκ⟩)

end stops

end OracleCount.CLT
