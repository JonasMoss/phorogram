module

public import CountClt.PiecesLocal
public import CountClt.OuterCuts
import CountClt.Levels
import Mathlib.Tactic

/-! # The count next to an interval

`outer_defect`: the count of [x,z) minus the counts of [x,y₁) and [y₂,z). If there is room for log⁴n
units with cuts on both sides, then the fourth moment is that of the count of [y₁,y₂) and of the
units with the cuts. For y₁ = y₂ this is the defect at one point. All constants serve all densities
with the same bounds. The cuts come from `exists_local_cuts`, and the sizes from `envelope_at`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open AlmostSure GeneralPilot

variable {f : ℝ → ℝ} {n N k : ℕ} {b C c p T ℓ : ℝ} {y : ℕ → ℝ} {U : Set ℝ}

/-- The last k blocks of one row have a cut, or the row ends. -/
theorem left_cut_local [IsProbabilityMeasure (densLaw f)] (hC : 0 ≤ C)
    (hy : ∀ j < N, IsBlock n b (y j) (y (j+1))) (hU : ∀ j < N, N ≤ j+k → Icc (y j) (y (j+1)) ⊆ U)
    (hp : ∀ (k : ℕ) (y : ℕ → ℝ), (∀ j < k, IsBlock n b (y j) (y (j+1))) →
      (∀ j < k, Icc (y j) (y (j+1)) ⊆ U) →
      (poissonSample (densLaw f) n).real {w | ∀ j < k, ∀ κ, ¬ CutIn f n (y j) (y (j+1)) κ w} ≤
        C * Real.exp (-(c*√k))) :
    (poissonSample (densLaw f) n).real {w | ∀ κ, ¬ LeftCut f n y N k w κ} ≤
      C*Real.exp (-(c*√k)) := by
  by_cases hk : N ≤ k
  · have : {w | ∀ κ, ¬ LeftCut f n y N k w κ} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => hω _ (.inl ⟨hk, rfl⟩)
    rw [this, measureReal_empty]; positivity
  · refine (measureReal_mono ?_).trans (hp k (fun j => y (N-k+j))
      (fun j hj => hy (N-k+j) (by omega)) fun j hj => hU (N-k+j) (by omega) (by omega))
    exact fun w hw j hj κ hκ => hw κ (.inr ⟨N-k+j, by omega, by omega, hκ⟩)

/-- The first k blocks of one row have a cut, or the row ends. -/
theorem right_cut_local [IsProbabilityMeasure (densLaw f)] (hC : 0 ≤ C)
    (hy : ∀ j < N, IsBlock n b (y j) (y (j+1))) (hU : ∀ j < N, j < k → Icc (y j) (y (j+1)) ⊆ U)
    (hp : ∀ (k : ℕ) (y : ℕ → ℝ), (∀ j < k, IsBlock n b (y j) (y (j+1))) →
      (∀ j < k, Icc (y j) (y (j+1)) ⊆ U) →
      (poissonSample (densLaw f) n).real {w | ∀ j < k, ∀ κ, ¬ CutIn f n (y j) (y (j+1)) κ w} ≤
        C * Real.exp (-(c*√k))) :
    (poissonSample (densLaw f) n).real {w | ∀ κ, ¬ RightCut f n y N k w κ} ≤
      C*Real.exp (-(c*√k)) := by
  by_cases hk : N ≤ k
  · have : {w | ∀ κ, ¬ RightCut f n y N k w κ} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => hω _ (.inl ⟨hk, rfl⟩)
    rw [this, measureReal_empty]; positivity
  · refine (measureReal_mono ?_).trans (hp k y (fun j hj => hy j (by omega))
      fun j hj => hU j (by omega) hj)
    exact fun w hw j hj κ hκ => hw κ (.inr ⟨j, by omega, hj, hκ⟩)

/-- A stretched exponential of log⁴n is smaller than every power of n^{1/3}. -/
theorem log_small {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop,
    A*((n:ℝ)^(1/3:ℝ))^8*Real.exp (-(c*Real.log n ^ 2)) ≤ 1 := by
  have h1 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop ((3 + A)/c), h1.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n h2 h3 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set t := Real.log n
  have e1 : ((n:ℝ)^(1/3:ℝ))^8 = Real.exp (8/3*t) := by
    rw [← Real.rpow_mul_natCast hn'.le, Real.rpow_def_of_pos hn']; congr 1; push_cast; ring
  have h4 : A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  rw [div_le_iff₀' hc] at h2
  calc _ ≤ Real.exp A*Real.exp (8/3*t)*Real.exp (-(c*t^2)) := by rw [e1]; gcongr
    _ = Real.exp (A + 8/3*t - c*t^2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1
    _ ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ t), mul_nonneg hA
        (by linarith : 0 ≤ t - 1)]

/-- A cut on the left is the end of an empty row, or it is not close to the end. -/
theorem LeftCut.far (hy : ∀ j < N, IsBlock n b (y j) (y (j+1))) (hb : 0 < b) {w : Batch} {a : ℝ}
    (h : LeftCut f n y N k w a) : y (N-k) ≤ a ∧ a ≤ y N ∧
      (N = 0 ∧ a = y N ∨ b/4 ≤ (n:ℝ)^(1/3:ℝ)*(y N - a)) := by
  obtain ⟨h1, h2, h3⟩ := h.range hy hb
  refine ⟨h1, h2, h3.imp (fun h3 => ⟨?_, h3⟩) id⟩
  by_contra h4
  have h4 : 0 < N := Nat.pos_of_ne_zero h4
  rcases h with ⟨-, h⟩ | ⟨j, j1, -, j3⟩
  · have := (hy 0 h4).lt hb
    have := row_mono hy hb (show 0+1 ≤ N from h4) le_rfl
    linarith
  · have := row_mono hy hb (show j+1 ≤ N from j1) le_rfl
    linarith [j3.1.1.2]

/-- A cut on the right is the start of an empty row, or it is not close to the start. -/
theorem RightCut.far (hy : ∀ j < N, IsBlock n b (y j) (y (j+1))) (hb : 0 < b) {w : Batch} {a : ℝ}
    (h : RightCut f n y N k w a) : a ≤ y (min k N) ∧ y 0 ≤ a ∧
      (N = 0 ∧ a = y 0 ∨ b/4 ≤ (n:ℝ)^(1/3:ℝ)*(a - y 0)) := by
  obtain ⟨h1, h2, h3⟩ := h.range hy hb
  refine ⟨h2, h1, h3.imp (fun h3 => ⟨?_, h3.symm⟩) id⟩
  by_contra h4
  have h4 : 0 < N := Nat.pos_of_ne_zero h4
  rcases h with ⟨-, h⟩ | ⟨j, j1, -, j3⟩
  · have := (hy 0 h4).lt hb
    have := row_mono hy hb (show 0+1 ≤ N from h4) le_rfl
    linarith
  · have := row_mono hy hb (Nat.zero_le j) j1.le
    linarith [j3.1.1.1]

/-- A count is at most the envelope. -/
theorem seg_le_env {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} (hw : IsWin win) (hf : Continuous f)
    (hn : 0 < n) {β p q a a' M : ℝ} {w : Batch} (hT0 : 0 < T) (hβ : 0 < β) (hM : 0 ≤ M)
    (h : ∀ a c, p ≤ a → c ≤ q → β/T ≤ c-a → ∀ m ∈ winCounts f n a c w, (m:ℝ) ≤ M)
    (h1 : p ≤ a) (h2 : a' ≤ q) (h3 : a' ≤ a ∨ β ≤ T*(a'-a)) :
    0 ≤ seg win f n a a' w ∧ seg win f n a a' w ≤ M := by
  refine ⟨seg_nonneg hw hf hn _ _ _, ?_⟩
  rcases h3 with h3 | h3
  · rw [seg_self h3]; exact hM
  · have h4 : β/T ≤ a' - a := by rwa [div_le_iff₀' hT0]
    have h5 : a < a' := by linarith [show 0 < β/T by positivity]
    rw [seg_pos h5]
    have h6 := h a a' h1 h2 h4
    have h7 := winCounts_nonempty hf hn h5 w
    rcases hw with rfl | rfl
    · exact h6 _ (Nat.sInf_mem h7)
    · exact h6 _ (Nat.sSup_mem h7 ⟨_, fun m hm => winCounts_le hf hn h5 hm⟩)

/-- The square root of the bound for the eighth moment. -/
theorem root_env {R G : ℝ} : √(2^(2*4)*(R^(2*4) * G)) ≤ 16*R^4*√|G| := by
  have h1 : 2^(2*4)*(R^(2*4) * G) ≤ (16*R^4)^2*|G| := by
    calc _ = (16*R^4)^2*G := by ring
      _ ≤ _ := by gcongr; exact le_abs_self _
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- `outer_defect` for one density, one n and rows of blocks. The cuts are in the last k blocks on
the left and in the first k blocks on the right. -/
theorem outer_defect_row {lo hi S β r u v : ℝ} {NL NR : ℕ} {yL yR : ℕ → ℝ} (hbd : Bounds f lo hi S)
    (hf : Continuous f) (hd : H1Density f) (hb : 0 < b) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hβ2 : β ≤ b/4) (hn : 0 < n) (hTe : T = (n:ℝ)^(1/3:ℝ)) (hT : 1 ≤ T) (hn' : (n:ℝ) = T^3)
    (hlarge : 1 ≤ lo*β*T^2) (hk0 : 0 < k)
    (hyL : ∀ j < NL, IsBlock n b (yL j) (yL (j+1))) (hyR : ∀ j < NR, IsBlock n b (yR j) (yR (j+1)))
    (h0 : 0 ≤ yL 0) (h1 : yR NR ≤ 1) (hy : yL NL ≤ yR 0) (hxz : 1 ≤ T*(yR NR - yL 0))
    (hu : yL (NL-k) = u) (hv : yR (min k NR) = v)
    (pL : (poissonSample (densLaw f) n).real {w | ∀ κ, ¬ LeftCut f n yL NL k w κ} ≤ r)
    (pR : (poissonSample (densLaw f) n).real {w | ∀ κ, ¬ RightCut f n yR NR k w κ} ≤ r)
    {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} (hw : IsWin win) :
    Integrable (fun w => |seg win f n (yL 0) (yR NR) w - seg win f n (yL 0) (yL NL) w -
        seg win f n (yR 0) (yR NR) w|^4) (poissonSample (densLaw f) n) ∧
      ∫ w, |seg win f n (yL 0) (yR NR) w - seg win f n (yL 0) (yL NL) w -
        seg win f n (yR 0) (yR NR) w|^4 ∂poissonSample (densLaw f) n ≤
      16*(T^2*(v-u)/β)^4*√|envCell lo hi S β 8| +
        √(2*r)*(16*(T^2/β)^4*√|envCell lo hi S β 8|) := by
  have := hd.prob
  have hT0 : 0 < T := by linarith
  have hr : 0 ≤ r := measureReal_nonneg.trans pL
  have mL {i j : ℕ} (h : i ≤ j) (h' : j ≤ NL) : yL i ≤ yL j := row_mono hyL hb h h'
  have mR {i j : ℕ} (h : i ≤ j) (h' : j ≤ NR) : yR i ≤ yR j := row_mono hyR hb h h'
  have hu1 : u ≤ yL NL := hu.symm.trans_le (mL (Nat.sub_le _ _) le_rfl)
  have hv1 : yR 0 ≤ v := (mR (Nat.zero_le _) (min_le_right _ _)).trans_eq hv
  have hu0 : yL 0 ≤ u := (mL (Nat.zero_le _) (Nat.sub_le _ _)).trans_eq hu
  have hv0 : v ≤ yR NR := hv.symm.trans_le (mR (min_le_right _ _) le_rfl)
  have hxy := mL (Nat.zero_le NL) le_rfl
  have hyz := mR (Nat.zero_le NR) le_rfl
  have empty {a a' : ℝ} (ha : NL = 0 ∧ a = yL NL ∨ b/4 ≤ T*(yL NL - a))
      (ha' : NR = 0 ∧ a' = yR 0 ∨ b/4 ≤ T*(a' - yR 0)) (h1 : a ≤ yL NL) (h2 : yR 0 ≤ a') :
      β ≤ T*(a'-a) := by
    have m1 : 0 ≤ T*(yR 0-yL NL) := mul_nonneg hT0.le (by linarith)
    have m2 : 0 ≤ T*(yL NL-a) := mul_nonneg hT0.le (by linarith)
    have m3 : 0 ≤ T*(a'-yR 0) := mul_nonneg hT0.le (by linarith)
    have e : T*(a'-a) = T*(yL NL-a) + T*(yR 0-yL NL) + T*(a'-yR 0) := by ring
    rcases ha with ⟨n1, rfl⟩ | ha
    · rcases ha' with ⟨n2, rfl⟩ | ha'
      · rw [n2] at hxz; rw [n1]; linarith
      · linarith
    · linarith
  have far1 : NL = 0 ∧ u = yL NL ∨ b/4 ≤ T*(yL NL - u) := by
    rcases Nat.eq_zero_or_pos NL with h4 | h4
    · left; refine ⟨h4, ?_⟩; rw [← hu, h4, Nat.zero_sub]
    · right
      have h1 := (row_length hyL (Nat.sub_le NL k) le_rfl).1
      rw [hu, ← hTe] at h1
      have h2 : (1:ℝ) ≤ NL - (NL-k:ℕ) := by
        have : (NL-k:ℕ) + 1 ≤ NL := by omega
        have : ((NL-k:ℕ):ℝ) + 1 ≤ NL := by exact_mod_cast this
        linarith
      nlinarith
  have far2 : NR = 0 ∧ v = yR 0 ∨ b/4 ≤ T*(v - yR 0) := by
    rcases Nat.eq_zero_or_pos NR with h4 | h4
    · left; refine ⟨h4, ?_⟩; rw [← hv, h4, Nat.min_zero]
    · right
      have h1 := (row_length hyR (Nat.zero_le (min k NR)) (min_le_right _ _)).1
      rw [hv, ← hTe, Nat.cast_zero, sub_zero] at h1
      have h2 : (1:ℝ) ≤ (min k NR:ℕ) := by exact_mod_cast le_min hk0 h4
      nlinarith
  have huv : β/T ≤ v - u := by
    rw [div_le_iff₀' hT0]
    exact empty far1 far2 hu1 hv1
  have edgeL : yL NL ≤ yL 0 ∨ β ≤ T*(yL NL - yL 0) := by
    rcases Nat.eq_zero_or_pos NL with h4 | h4
    · left; rw [h4]
    · right; have := row_far hyL hb h4; rw [← hTe] at this; linarith
  have edgeR : yR NR ≤ yR 0 ∨ β ≤ T*(yR NR - yR 0) := by
    rcases Nat.eq_zero_or_pos NR with h4 | h4
    · left; rw [h4]
    · right; have := row_far hyR hb h4; rw [← hTe] at this; linarith
  obtain ⟨Y, hY, hYw⟩ := envelope_at hbd hf hd hβ hT hn' hlarge (h0.trans hu0) (hv0.trans h1) huv
  obtain ⟨Y', hY', hYw'⟩ := envelope_at hbd hf hd hβ hT hn' hlarge le_rfl le_rfl (by
    rw [div_le_iff₀ hT0]; linarith)
  let D (w : Batch) : ℝ := seg win f n (yL 0) (yR NR) w - seg win f n (yL 0) (yL NL) w -
    seg win f n (yR 0) (yR NR) w
  have mD : Measurable D := ((seg_meas hw hf hn _ _).sub (seg_meas hw hf hn _ _)).sub
    (seg_meas hw hf hn _ _)
  let B : Set Batch := {w | ∀ κ, ¬ LeftCut f n yL NL k w κ} ∪ {w | ∀ κ, ¬ RightCut f n yR NR k w κ}
  have good : ∀ᵐ w ∂poissonSample (densLaw f) n, w ∉ B → |D w| ≤ 2*Y w := by
    filter_upwards [hYw] with w w1 hω
    simp only [B, mem_union, mem_ofPred_eq, not_or, not_forall, not_not] at hω
    obtain ⟨⟨a, ha⟩, a', ha'⟩ := hω
    have s := outer_split hyL hyR hb h0 h1 hy ha ha' hw hf hn
    obtain ⟨a1, a2, a3⟩ := ha.far hyL hb
    obtain ⟨b1, b2, b3⟩ := ha'.far hyR hb
    rw [hu] at a1
    rw [hv] at b1
    rw [← hTe] at a3 b3
    have c1 := seg_le_env hw hf hn hT0 hβ (hY.nonneg w) w1 a1 b1 (.inr (empty a3 b3 a2 b2))
    have c2 := seg_le_env hw hf hn hT0 hβ (hY.nonneg w) w1 a1 (hy.trans hv1)
      (a3.imp (fun h => h.2.ge) fun h => hβ2.trans h)
    have c3 := seg_le_env hw hf hn hT0 hβ (hY.nonneg w) w1 (hu1.trans hy) b1
      (b3.imp (fun h => h.2.le) fun h => hβ2.trans h)
    simp only [D]; rw [s]
    exact abs_le.mpr ⟨by linarith [c1.1, c2.2, c3.2], by linarith [c1.2, c2.1, c3.1, c1.1]⟩
  have all : ∀ᵐ w ∂poissonSample (densLaw f) n, |D w| ≤ 2*Y' w := by
    filter_upwards [hYw'] with w w2
    have c1 := seg_le_env hw hf hn hT0 hβ (hY'.nonneg w) w2 h0 h1 (.inr (hβ1.trans hxz))
    have c2 := seg_le_env hw hf hn hT0 hβ (hY'.nonneg w) w2 h0 ((hy.trans hyz).trans h1) edgeL
    have c3 := seg_le_env hw hf hn hT0 hβ (hY'.nonneg w) w2 ((h0.trans hxy).trans hy) h1 edgeR
    simp only [D]
    exact abs_le.mpr ⟨by linarith [c1.1, c2.2, c3.2], by linarith [c1.2, c2.1, c3.1, c1.1]⟩
  have hB : (poissonSample (densLaw f) n).real B ≤ 2*r :=
    (measureReal_union_le _ _).trans (by linarith)
  let F (j : ℕ) : Set Batch := if j = 0 then univ else if j = 1 then B else ∅
  let V (j : ℕ) (w : Batch) : ℝ := if j = 2 then 2*Y' w else 2*Y w
  let A (j q : ℕ) : ℝ := if j = 2 then 2^q*((T^2*(1-0)/β)^q * envCell lo hi S β q) else
    2^q*((T^2*(v-u)/β)^q * envCell lo hi S β q)
  let P (j : ℕ) : ℝ := if j = 0 then 1 else 2*r
  obtain ⟨i1, i2⟩ := levels (Q := poissonSample (densLaw f) n) mD (F := F) (U := V) (A := A) (p := P)
    (N := 2) (h := 0) four_ne_zero (fun j _ => by
      by_cases hj : j = 2
      · simp only [V, A, hj, ite_true]; exact hY'.const_mul zero_le_two
      · simp only [V, A, hj, ite_false]; exact hY.const_mul zero_le_two) (by simp [F])
    (fun j _ => by
      by_cases hj : j = 0
      · simp [F, P, hj]
      by_cases hj1 : j = 1
      · simp only [F, P, hj1, one_ne_zero, ite_false, ite_true]; exact hB
      · simp only [F, P, hj, hj1, ite_false, measureReal_empty]; positivity)
    (fun j hj => by
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · exact ae_of_all _ fun w hω => by simp [F] at hω
      · filter_upwards [good] with w h hω using h (by simpa [F] using hω)
      · filter_upwards [all] with w h _ using h)
    fun j _ hj ω hω => by
      obtain rfl : j = 0 := by omega
      simp [F] at hω
  refine ⟨i1, i2.trans ?_⟩
  have hvu : 0 ≤ v - u := by linarith
  have g1 : √(P 0)*√(A 1 (2*4)) ≤ 16*(T^2*(v-u)/β)^4*√|envCell lo hi S β 8| := by
    simp only [P, A, ite_true, OfNat.one_ne_ofNat, ite_false, Real.sqrt_one, one_mul]
    exact root_env
  have g2 : √(P 1)*√(A 2 (2*4)) ≤ √(2*r)*(16*(T^2/β)^4*√|envCell lo hi S β 8|) := by
    simp only [P, A, ite_true, one_ne_zero, ite_false, sub_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (root_env) (Real.sqrt_nonneg _)
  rw [Finset.sum_Ico_succ_top (by norm_num), Finset.sum_Ico_succ_top (by norm_num),
    Finset.Ico_self, Finset.sum_empty, zero_add]
  exact add_le_add g1 g2

/-- **The count next to an interval.** On both sides of [y₁,y₂) there are log⁴n units inside of U,
or the interval ends. -/
theorem outer_defect {lo hi S κ Λ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hκ : 0 < κ) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (f : ℝ → ℝ) (U : Set ℝ), Bounds f lo hi S → Continuous f →
      H1Density f → KinkedAt f κ Λ U → ∀ x y₁ y₂ z ℓ T : ℝ, T = (n:ℝ)^(1/3:ℝ) →
      ℓ = Real.log n ^ 4 → 0 ≤ x → y₁ ≤ y₂ → z ≤ 1 → 1 ≤ T*(z-x) →
      (x = y₁ ∨ x ≤ y₁ - ℓ/T ∧ Icc (y₁ - ℓ/T) y₁ ⊆ U) →
      (y₂ = z ∨ y₂ + ℓ/T ≤ z ∧ Icc y₂ (y₂ + ℓ/T) ⊆ U) → ∀ win, IsWin win →
      Integrable (fun w => (seg win f n x z w - seg win f n x y₁ w - seg win f n y₂ z w)^4)
        (poissonSample (densLaw f) n) ∧
      ∫ w, (seg win f n x z w - seg win f n x y₁ w - seg win f n y₂ z w)^4
        ∂poissonSample (densLaw f) n ≤ C*(T^2*(y₂-y₁) + ℓ*T)^4 := by
  obtain ⟨b, C, c, hb, hC, hc, hcut⟩ := exists_local_cuts (S := S) hlo hhi hκ hΛ
  set β := min 1 (b/4)
  have hβ : 0 < β := by positivity
  have hβ1 : β ≤ 1 := min_le_left _ _
  have hβ2 : β ≤ b/4 := min_le_right _ _
  set E := |envCell lo hi S β 8|
  have hT' : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc' : 0 < c/(4*√b) := by positivity
  refine ⟨16*(2/β)^4*√E + 1, ?_⟩
  filter_upwards [hcut, hT'.eventually_ge_atTop (max 1 (1/(lo*β))),
    hlog.eventually_ge_atTop (max 1 (4*b)), eventually_gt_atTop 0,
    log_small (A := √(2*C)*(16*(1/β)^4*√E)) (by positivity) hc']
    with n hcut hT1 hlog hn hsmall f U hbd hf hd hU x y₁ y₂ z ℓ T hTe hℓe hx hy hz hxz hL hR win hw
  have := hd.prob
  rw [← hTe] at hT1 hsmall
  have hT2 : 1 ≤ T := (le_max_left _ _).trans hT1
  have hT3 : 1/(lo*β) ≤ T := (le_max_right _ _).trans hT1
  have hT0 : 0 < T := by linarith
  have hn' : (n:ℝ) = T^3 := by
    rw [hTe, ← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hlarge : 1 ≤ lo*β*T^2 := by
    rw [div_le_iff₀ (by positivity)] at hT3
    nlinarith [mul_pos hlo hβ]
  set t := Real.log n
  have ht1 : 1 ≤ t := (le_max_left _ _).trans hlog
  have ht2 : 4*b ≤ t := (le_max_right _ _).trans hlog
  have htℓ : t ≤ ℓ := by rw [hℓe]; exact le_self_pow₀ ht1 (by norm_num)
  have hℓ1 : 1 ≤ ℓ := ht1.trans htℓ
  -- the number of blocks
  set k := ⌊ℓ/(2*b)⌋₊
  have k1 : 2*b*k ≤ ℓ := by
    have := Nat.floor_le (show 0 ≤ ℓ/(2*b) by positivity)
    rwa [le_div_iff₀' (by positivity)] at this
  have k2 : ℓ/(4*b) ≤ k := by
    have h1 := (Nat.lt_floor_add_one (ℓ/(2*b))).le
    have h2 : 1 ≤ ℓ/(4*b) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : ℓ/(2*b) = 2*(ℓ/(4*b)) := by field_simp; norm_num
    change ℓ/(2*b) ≤ (k:ℝ) + 1 at h1
    linarith
  have hk0 : 0 < k := by
    have : (0:ℝ) < k := lt_of_lt_of_le (by positivity) k2
    exact_mod_cast this
  have k3 : t^2/(2*√b) ≤ √k := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) k2)
    rw [div_pow, mul_pow, Real.sq_sqrt hb.le, hℓe]; ring
  have hsmall' : √(2*C*Real.exp (-(c*√k)))*(16*(T^2/β)^4*√E) ≤ 1 := by
    have h1 : √(2*C*Real.exp (-(c*√k))) ≤ √(2*C)*Real.exp (-(c/(4*√b)*t^2)) := by
      rw [Real.sqrt_mul (by positivity)]
      gcongr
      rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
      gcongr
      push_cast
      have h2 := mul_le_mul_of_nonneg_left k3 hc.le
      have h3 : 2*-(c/(4*√b)*t^2) = -(c*(t^2/(2*√b))) := by field_simp; norm_num
      rw [h3]; linarith
    calc _ ≤ √(2*C)*Real.exp (-(c/(4*√b)*t^2))*(16*(T^2/β)^4*√E) := by gcongr
      _ = √(2*C)*(16*(1/β)^4*√E)*T^8*Real.exp (-(c/(4*√b)*t^2)) := by field_simp
      _ ≤ 1 := hsmall
  -- lengths
  have cancel : T*(ℓ/T) = ℓ := by field_simp
  have hbℓ : b ≤ ℓ := by linarith
  have rowL : x = y₁ ∨ b ≤ (n:ℝ)^(1/3:ℝ)*(y₁-x) := hL.imp id fun h => by
    rw [← hTe]
    have := mul_le_mul_of_nonneg_left (by linarith [h.1] : ℓ/T ≤ y₁ - x) hT0.le
    linarith
  have rowR : y₂ = z ∨ b ≤ (n:ℝ)^(1/3:ℝ)*(z-y₂) := hR.imp id fun h => by
    rw [← hTe]
    have := mul_le_mul_of_nonneg_left (by linarith [h.1] : ℓ/T ≤ z - y₂) hT0.le
    linarith
  have hxy : x ≤ y₁ := by
    rcases hL with h | h
    exacts [h.le, h.1.trans (sub_le_self _ (by positivity))]
  have hyz : y₂ ≤ z := by
    rcases hR with h | h
    exacts [h.le, (le_add_of_nonneg_right (by positivity)).trans h.1]
  obtain ⟨NL, yL, l0, l1, hyL⟩ := exists_row hb hn hx ((hy.trans hyz).trans hz) rowL
  obtain ⟨NR, yR, r0, r1, hyR⟩ := exists_row hb hn ((hx.trans hxy).trans hy) hz rowR
  have mL {i j : ℕ} (h : i ≤ j) (h' : j ≤ NL) : yL i ≤ yL j := row_mono hyL hb h h'
  have mR {i j : ℕ} (h : i ≤ j) (h' : j ≤ NR) : yR i ≤ yR j := row_mono hyR hb h h'
  -- the blocks in use are close to the interval
  have nearL (j : ℕ) (hj : j ≤ NL) (hk : NL ≤ j+k) : y₁ - ℓ/T ≤ yL j := by
    have h1 := (row_length hyL hj le_rfl).2
    rw [l1, ← hTe] at h1
    have h2 : (NL:ℝ) - j ≤ k := by
      have : (NL:ℝ) ≤ j + k := by exact_mod_cast hk
      linarith
    have h3 : T*(y₁ - yL j) ≤ T*(ℓ/T) := by rw [cancel]; nlinarith
    linarith [le_of_mul_le_mul_left h3 hT0]
  have nearR (j : ℕ) (hj : j ≤ NR) (hk : j ≤ k) : yR j ≤ y₂ + ℓ/T := by
    have h1 := (row_length hyR (Nat.zero_le j) hj).2
    rw [r0, ← hTe, Nat.cast_zero, sub_zero] at h1
    have h2 : (j:ℝ) ≤ k := by exact_mod_cast hk
    have h3 : T*(yR j - y₂) ≤ T*(ℓ/T) := by rw [cancel]; nlinarith
    linarith [le_of_mul_le_mul_left h3 hT0]
  have UL (j : ℕ) (hj : j < NL) (hk : NL ≤ j+k) : Icc (yL j) (yL (j+1)) ⊆ U := by
    rcases hL with h | h
    · have h1 := (hyL j hj).lt hb
      have h2 := mL (Nat.zero_le j) hj.le
      have h3 := mL (show j+1 ≤ NL from hj) le_rfl
      rw [l0] at h2; rw [l1] at h3
      linarith
    · exact (Icc_subset_Icc (nearL j hj.le hk) ((mL (show j+1 ≤ NL from hj) le_rfl).trans_eq l1)).trans
        h.2
  have UR (j : ℕ) (hj : j < NR) (hk : j < k) : Icc (yR j) (yR (j+1)) ⊆ U := by
    rcases hR with h | h
    · have h1 := (hyR j hj).lt hb
      have h2 := mR (Nat.zero_le j) hj.le
      have h3 := mR (show j+1 ≤ NR from hj) le_rfl
      rw [r0] at h2; rw [r1] at h3
      linarith
    · exact (Icc_subset_Icc (r0.symm.trans_le (mR (Nat.zero_le j) hj.le))
        (nearR (j+1) hj hk)).trans h.2
  have cuts := hcut f U hbd hf hd hU
  have pL := left_cut_local hC.le hyL UL cuts
  have pR := right_cut_local hC.le hyR UR cuts
  subst l0 l1 r0 r1
  have hv2 := nearR (min k NR) (min_le_right _ _) (min_le_left _ _)
  have hu2 := nearL (NL-k) (Nat.sub_le _ _) (by omega)
  obtain ⟨i1, i2⟩ := outer_defect_row hbd hf hd hb hβ hβ1 hβ2 hn hTe hT2 hn' hlarge hk0 hyL hyR hx hz
    hy hxz rfl rfl pL pR hw
  have e4 (x : ℝ) : |x|^4 = x^4 := Even.pow_abs (by decide) x
  simp only [e4] at i1 i2
  refine ⟨i1, i2.trans ?_⟩
  set y₁ := yL NL
  set y₂ := yR 0
  set u := yL (NL-k)
  set v := yR (min k NR)
  have hu1 : u ≤ y₁ := mL (Nat.sub_le _ _) le_rfl
  have hv1 : y₂ ≤ v := mR (Nat.zero_le _) (min_le_right _ _)
  have hvu : 0 ≤ v - u := by linarith
  have h3 : 0 ≤ T^2*(y₂-y₁) := mul_nonneg (by positivity) (by linarith)
  have hsum : T^2*(v-u) ≤ 2*(T^2*(y₂-y₁) + ℓ*T) := by
    have h1 : T^2*(v-u) ≤ T^2*((y₂-y₁) + 2*(ℓ/T)) := by gcongr; linarith
    have h2 : T^2*((y₂-y₁) + 2*(ℓ/T)) = T^2*(y₂-y₁) + 2*(ℓ*T) := by field_simp
    linarith
  have hone : 1 ≤ (T^2*(y₂-y₁) + ℓ*T)^4 := one_le_pow₀ (by nlinarith)
  set M := T^2*(y₂-y₁) + ℓ*T
  have g1 : 16*(T^2*(v-u)/β)^4*√E ≤ 16*(2/β)^4*√E*M^4 := by
    calc _ ≤ 16*(2*M/β)^4*√E := by gcongr
      _ = _ := by ring
  calc _ ≤ 16*(2/β)^4*√E*M^4 + 1 := add_le_add g1 (by rwa [← mul_assoc 2 C])
    _ ≤ _ := by linarith

end OracleCount.CLT
