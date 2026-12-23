module

public import CountClt.SideCuts
public import CountClt.Levels
public import CountClt.IntervalMeas
import Mathlib.Tactic

/-! # The cuts next to a window

A window [l,r) of [x,z), a row of blocks from x to l and a row from r to z. The count of [x,z) minus
the counts of [x,l) and [r,z) is the count between the cuts next to the window, up to the counts
between the window and these cuts (`outer_split`). With high probability there are such cuts within
k blocks (`right_stop_likely`, `left_stop_likely`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n N k : ℕ} {b u v x z κ κ' : ℝ} {w : Batch}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} {y : ℕ → ℝ}

/-! ### The count of an interval that can be empty -/

/-- The count of [u,v), and zero for an empty interval. -/
def seg (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (n : ℕ) (u v : ℝ) (w : Batch) : ℝ :=
  if u < v then win f n u v w else 0

theorem seg_pos (h : u < v) (w : Batch) : seg win f n u v w = win f n u v w := ite_eq_left h

theorem seg_self (h : v ≤ u) (w : Batch) : seg win f n u v w = 0 := ite_eq_right h.not_gt

theorem seg_nonneg (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) (u v : ℝ) (w : Batch) :
    0 ≤ seg win f n u v w := by
  unfold seg
  split_ifs with h
  exacts [(hw.range hf hn h w).1, le_rfl]

theorem seg_le (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) (u v : ℝ) (w : Batch) :
    seg win f n u v w ≤ w.1 := by
  unfold seg
  split_ifs with h
  · refine (hw.range hf hn h w).2.trans (Nat.cast_le.mpr ?_)
    unfold cnt countIn
    calc _ ≤ ∑ _i : Fin w.1, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
      _ = w.1 := by simp
  · positivity

theorem seg_field (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) (u v : ℝ) :
    Measurable[countField (Ico u v)] (seg win f n u v) := by
  by_cases h : u < v
  · have : seg win f n u v = win f n u v := funext fun w => seg_pos h w
    rw [this]; exact hw.measurable hf hn h
  · have : seg win f n u v = fun _ => 0 := funext fun w => seg_self (not_lt.mp h) w
    rw [this]; exact measurable_const

theorem seg_meas (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) (u v : ℝ) :
    Measurable (seg win f n u v) := (seg_field hw hf hn u v).mono (countField_le _) le_rfl

/-! ### Stops -/

/-- A cut in one of the first k blocks, or the end of the row. -/
def RightCut (f : ℝ → ℝ) (n : ℕ) (y : ℕ → ℝ) (N k : ℕ) (w : Batch) (κ : ℝ) : Prop :=
  (N ≤ k ∧ κ = y N) ∨ ∃ j < N, j < k ∧ CutIn f n (y j) (y (j+1)) κ w

/-- A cut in one of the last k blocks, or the start of the row. -/
def LeftCut (f : ℝ → ℝ) (n : ℕ) (y : ℕ → ℝ) (N k : ℕ) (w : Batch) (κ : ℝ) : Prop :=
  (N ≤ k ∧ κ = y 0) ∨ ∃ j < N, N ≤ j + k ∧ CutIn f n (y j) (y (j+1)) κ w

section row
variable (hy : ∀ j < N, IsBlock n b (y j) (y (j+1))) (hb : 0 < b)
include hy hb

theorem row_far (hN : 0 < N) : b ≤ (n:ℝ)^(1/3:ℝ)*(y N - y 0) := by
  have h := (row_length hy (Nat.zero_le N) le_rfl).1
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  push_cast at h
  nlinarith

theorem RightCut.range (h : RightCut f n y N k w κ) :
    y 0 ≤ κ ∧ κ ≤ y (min k N) ∧ (y 0 = κ ∨ b/4 ≤ (n:ℝ)^(1/3:ℝ)*(κ - y 0)) := by
  have hT : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  rcases h with ⟨h1, rfl⟩ | ⟨j, h1, h2, h3⟩
  · refine ⟨row_mono hy hb (Nat.zero_le _) le_rfl, by rw [min_eq_right h1], ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact .inl rfl
    · exact .inr (by linarith [row_far hy hb hN])
  · have h4 := row_mono hy hb (Nat.zero_le j) h1.le
    have h5 : (y (j+1) - y j)/4 ≤ κ - y 0 := by linarith [h3.2.1]
    refine ⟨h4.trans h3.1.1.1.le, h3.1.1.2.le.trans (row_mono hy hb (le_min h2 h1)
      (min_le_right _ _)), .inr ?_⟩
    have := mul_le_mul_of_nonneg_left h5 hT
    linarith [(hy j h1).2.2.1]

theorem LeftCut.range (h : LeftCut f n y N k w κ) :
    y (N-k) ≤ κ ∧ κ ≤ y N ∧ (κ = y N ∨ b/4 ≤ (n:ℝ)^(1/3:ℝ)*(y N - κ)) := by
  have hT : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  rcases h with ⟨h1, rfl⟩ | ⟨j, h1, h2, h3⟩
  · refine ⟨by rw [Nat.sub_eq_zero_of_le h1], row_mono hy hb (Nat.zero_le _) le_rfl, ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact .inl rfl
    · exact .inr (by linarith [row_far hy hb hN])
  · have h4 := row_mono hy hb h1 le_rfl
    have h5 : (y (j+1) - y j)/4 ≤ y N - κ := by linarith [h3.2.2]
    refine ⟨(row_mono hy hb (by omega) h1.le).trans h3.1.1.1.le, h3.1.1.2.le.trans h4, .inr ?_⟩
    have := mul_le_mul_of_nonneg_left h5 hT
    linarith [(hy j h1).2.2.1]

/-- A problem that ends with the row splits at the cut. -/
theorem RightCut.add (h : RightCut f n y N k w κ) (hw : IsWin win) (hf : Continuous f)
    (hn : 0 < n) (hu : 0 ≤ u) (hu' : u ≤ y 0) :
    seg win f n u (y N) w = seg win f n u κ w + seg win f n κ (y N) w := by
  rcases h with ⟨-, rfl⟩ | ⟨j, h1, -, h3⟩
  · rw [seg_self le_rfl, add_zero]
  · have h4 := hu'.trans (row_mono hy hb (Nat.zero_le j) h1.le)
    have h5 := row_mono hy hb h1 le_rfl
    have h6 := h4.trans_lt h3.1.1.1
    have h7 := h3.1.1.2.trans_le h5
    rw [seg_pos (h6.trans h7), seg_pos h6, seg_pos h7]
    exact h3.1.add hf hn hu h4 h5 (row_unit hy hb (by omega) le_rfl).2 hw

/-- A problem that starts with the row splits at the cut. -/
theorem LeftCut.add (h : LeftCut f n y N k w κ) (hw : IsWin win) (hf : Continuous f)
    (hn : 0 < n) (hv : v ≤ 1) (hv' : y N ≤ v) :
    seg win f n (y 0) v w = seg win f n (y 0) κ w + seg win f n κ v w := by
  rcases h with ⟨-, rfl⟩ | ⟨j, h1, -, h3⟩
  · rw [seg_self le_rfl, zero_add]
  · have h4 := (row_mono hy hb h1 le_rfl).trans hv'
    have h5 := row_mono hy hb (Nat.zero_le j) h1.le
    have h6 := h5.trans_lt h3.1.1.1
    have h7 := h3.1.1.2.trans_le h4
    rw [seg_pos (h6.trans h7), seg_pos h6, seg_pos h7]
    exact h3.1.add hf hn (row_unit hy hb (by omega) (Nat.zero_le _)).1 h5 h4 hv hw

end row

/-- **The part between the cuts.** The left row ends at the window, and the right row starts
there. -/
theorem outer_split {yL yR : ℕ → ℝ} {NL NR : ℕ}
    (hL : ∀ j < NL, IsBlock n b (yL j) (yL (j+1))) (hR : ∀ j < NR, IsBlock n b (yR j) (yR (j+1)))
    (hb : 0 < b) (h0 : 0 ≤ yL 0) (h1 : yR NR ≤ 1) (hLR : yL NL ≤ yR 0)
    (hκ : LeftCut f n yL NL k w κ) (hκ' : RightCut f n yR NR k w κ') (hw : IsWin win)
    (hf : Continuous f) (hn : 0 < n) :
    seg win f n (yL 0) (yR NR) w - seg win f n (yL 0) (yL NL) w - seg win f n (yR 0) (yR NR) w =
      seg win f n κ κ' w - seg win f n κ (yL NL) w - seg win f n (yR 0) κ' w := by
  have r1 := hκ.range hL hb
  have l0 : yL 0 ≤ κ := by
    rcases hκ with ⟨-, rfl⟩ | ⟨j, j1, -, j3⟩
    exacts [le_rfl, (row_mono hL hb (Nat.zero_le j) j1.le).trans j3.1.1.1.le]
  have a1 := hκ.add (v := yR NR) hL hb hw hf hn h1
    (hLR.trans (row_mono hR hb (Nat.zero_le _) le_rfl))
  have a2 := hκ.add (v := yL NL) hL hb hw hf hn
    ((hLR.trans (row_mono hR hb (Nat.zero_le _) le_rfl)).trans h1) le_rfl
  have a3 := hκ'.add (u := κ) hR hb hw hf hn (h0.trans l0) (r1.2.1.trans hLR)
  have a4 := hκ'.add (u := yR 0) hR hb hw hf hn
    ((h0.trans (row_mono hL hb (Nat.zero_le _) le_rfl)).trans hLR) le_rfl
  linarith

/-! ### Stops are likely -/

section likely
variable (hy : ∀ j < N, IsBlock n b (y j) (y (j+1))) (hb : 0 < b) {C c : ℝ} (hC : 0 ≤ C)
  {ν μ : Measure ℝ} (hs : SameOn (Ico (y 0) (y N)) ν μ)
  (hp : ∀ (k : ℕ) (y : ℕ → ℝ), (∀ j < k, IsBlock n b (y j) (y (j+1))) →
    SameOn (Ico (y 0) (y k)) ν μ →
    (poissonSample ν n).real {w | ∀ j < k, ∀ κ, ¬ CutIn f n (y j) (y (j+1)) κ w} ≤
      C * Real.exp (-(c*√k)))
include hy hb hC hs hp

theorem right_cut_likely [IsProbabilityMeasure ν] (k : ℕ) :
    (poissonSample ν n).real {w | ∀ κ, ¬ RightCut f n y N k w κ} ≤ C*Real.exp (-(c*√k)) := by
  by_cases hk : N ≤ k
  · have : {w | ∀ κ, ¬ RightCut f n y N k w κ} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => hω _ (.inl ⟨hk, rfl⟩)
    rw [this, measureReal_empty]; positivity
  · refine (measureReal_mono ?_).trans (hp k y (fun j hj => hy j (by omega))
      (hs.mono (Ico_subset_Ico_right (row_mono hy hb (by omega) le_rfl))))
    exact fun w hw j hj κ hκ => hw κ (.inr ⟨j, by omega, hj, hκ⟩)

theorem left_cut_likely [IsProbabilityMeasure ν] (k : ℕ) :
    (poissonSample ν n).real {w | ∀ κ, ¬ LeftCut f n y N k w κ} ≤ C*Real.exp (-(c*√k)) := by
  by_cases hk : N ≤ k
  · have : {w | ∀ κ, ¬ LeftCut f n y N k w κ} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => hω _ (.inl ⟨hk, rfl⟩)
    rw [this, measureReal_empty]; positivity
  · refine (measureReal_mono ?_).trans (hp k (fun j => y (N-k+j))
      (fun j hj => hy (N-k+j) (by omega))
      (hs.mono (Ico_subset_Ico (row_mono hy hb (Nat.zero_le _) (by omega)) (by
        rw [Nat.sub_add_cancel (by omega)]))))
    exact fun w hw j hj κ hκ => hw κ (.inr ⟨N-k+j, by omega, by omega, hκ⟩)

end likely

/-- An interval that is empty or not too short is a row of blocks. -/
theorem exists_row (hb : 0 < b) (hn : 0 < n) (hx : 0 ≤ x) (hz : z ≤ 1)
    (h : x = z ∨ b ≤ (n:ℝ)^(1/3:ℝ)*(z-x)) : ∃ (N : ℕ) (y : ℕ → ℝ), y 0 = x ∧ y N = z ∧
      ∀ j < N, IsBlock n b (y j) (y (j+1)) := by
  rcases h with rfl | h
  · exact ⟨0, fun _ => x, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  set T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set N := ⌊T*(z-x)/b⌋₊
  have h1 : 1 ≤ T*(z-x)/b := by rwa [le_div_iff₀ hb, one_mul]
  have hN : 1 ≤ N := Nat.le_floor (by simpa using h1)
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (N:ℝ)*b ≤ T*(z-x) := by
    rw [← le_div_iff₀ hb]; exact Nat.floor_le (by linarith)
  have h3 : T*(z-x) ≤ (N+1)*b := by
    rw [← div_le_iff₀ hb]; exact (Nat.lt_floor_add_one _).le
  have h4 : 0 < z - x := by
    by_contra h5
    have := mul_nonpos_of_nonneg_of_nonpos hT.le (not_lt.mp h5)
    linarith
  have hN0 : (N:ℝ) ≠ 0 := by positivity
  refine ⟨N, fun j => x + j/N*(z-x), by simp, by simp [hN0], fun j hj => ?_⟩
  have h5 : ((j+1:ℕ):ℝ) ≤ N := by exact_mod_cast hj
  have h6 : ((j+1:ℕ):ℝ)/N ≤ 1 := div_le_one_of_le₀ h5 (by positivity)
  have e : T*((x + ((j+1:ℕ):ℝ)/N*(z-x)) - (x + j/N*(z-x))) = T*(z-x)/N := by
    push_cast; field_simp; ring
  refine ⟨by positivity, by nlinarith, ?_, ?_⟩
  · change b ≤ T*_
    rw [e, le_div_iff₀ (by positivity)]; linarith
  · change T*_ ≤ 2*b
    rw [e, div_le_iff₀ (by positivity)]; nlinarith

/-! ### The sum over the levels -/

/-- The sum over the levels has the order of the r-th power of T. -/
theorem level_sum {C c M : ℝ} (hc : 0 < c) (r : ℕ) : ∃ G : ℝ, 0 ≤ G ∧
    ∀ (N : ℕ) (T : ℝ), 0 ≤ T → ∑ k ∈ Finset.Ico 0 N,
      √(C*Real.exp (-(c*√k))) * √(M*((((k+1:ℕ):ℝ)+1)*T)^(2*r)) ≤ G*T^r := by
  have hs := level_summable (half_pos hc) r
  refine ⟨√C*√M*2^r*∑' k : ℕ, ((k:ℝ)+1)^r * Real.exp (-(c/2*√k)), by positivity,
    fun N T hT => ?_⟩
  have h1 (k : ℕ) : √(C*Real.exp (-(c*√k))) * √(M*((((k+1:ℕ):ℝ)+1)*T)^(2*r)) ≤
      √C*√M*2^r*(((k:ℝ)+1)^r * Real.exp (-(c/2*√k)))*T^r := by
    have e1 : √(C*Real.exp (-(c*√k))) = √C*Real.exp (-(c/2*√k)) := by
      have : Real.exp (-(c*√k)) = Real.exp (-(c/2*√k))^2 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [Real.sqrt_mul' _ (Real.exp_pos _).le, this, Real.sqrt_sq (Real.exp_pos _).le]
    have e2 : √(M*((((k+1:ℕ):ℝ)+1)*T)^(2*r)) = √M*((((k+1:ℕ):ℝ)+1)*T)^r := by
      rw [Real.sqrt_mul' _ (by positivity), mul_comm 2 r, pow_mul, Real.sqrt_sq (by positivity)]
    have e3 : ((k+1:ℕ):ℝ)+1 ≤ 2*((k:ℝ)+1) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [e1, e2]
    calc _ ≤ √C*Real.exp (-(c/2*√k)) * (√M*((2*((k:ℝ)+1))*T)^r) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow]; ring
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  gcongr
  exact hs.sum_le_tsum _ fun k _ => by positivity

end OracleCount.CLT
