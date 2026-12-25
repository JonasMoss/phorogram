module

public import TameBins.EdgeRowCut
public import TameBins.EdgeSmall
public import TameBins.EdgeEfron
public import TameBins.ZoneCompEvent
public import CountClt.Levels
public import CountClt.DefectBlocks
import Mathlib.Tactic

/-!
# The variance of the count of a row

`rowVar`: by `EfronCuts` the variance is at most the sum of the variances of the cells and of the
squares of the changes by cuts at the ends of the cells. By `rowCut` the change by a cut at `y i` is a
sum over the cells `j`, and the cell `j` occurs only if all cells between it and `y i` are bad. If
there are `d = dist i j` of these, this has a probability of the order of `exp (-c √d)`. So the mean
square of the term of the cell `j` is at most of the order of `exp (-c √d / 3)` times the mass of the
cell (`term_sq`), and the sum over `i` and `j` is of the order of the total mass (`double_sum`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge.Cells
open OracleCount (Batch draw poissonSample countIn)
open OracleCount.CLT (winCounts winLo winHi IsWin countField countField_le countField_mono)

variable {f : ℝ → ℝ} {I : Set ℝ} {n N : ℕ} {y : ℕ → ℝ} {S : ℕ → Set Batch} {M : ℕ → Batch → ℝ}
  {C c : ℝ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} {i j : ℕ}

/-! ### Sums over cells -/

/-- The number of cells between the place `y i` and the cell `j`. -/
def dist (i j : ℕ) : ℕ := (j - i) + (i - j - 1)

/-- A sum along an injective map is at most the sum of the series. -/
theorem sum_inj {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (hq : Summable q) (F : Finset ℕ) (g : ℕ → ℕ)
    (hg : ∀ a ∈ F, ∀ b ∈ F, g a = g b → a = b) : ∑ k ∈ F, q (g k) ≤ ∑' k, q k := by
  rw [← Finset.sum_image (f := q) (g := g) hg]
  exact hq.sum_le_tsum _ fun k _ => h0 k

/-- `dist` takes each value at most twice, in both arguments. -/
theorem sum_dist {q : ℕ → ℝ} (h0 : ∀ k, 0 ≤ q k) (hq : Summable q) (F : Finset ℕ) (i : ℕ) :
    ∑ j ∈ F, q (dist i j) ≤ 2 * ∑' k, q k ∧ ∑ j ∈ F, q (dist j i) ≤ 2 * ∑' k, q k := by
  constructor
  · rw [← Finset.sum_filter_add_sum_filter_not F (fun j => i ≤ j), two_mul]
    refine add_le_add (sum_inj h0 hq _ _ ?_) (sum_inj h0 hq _ _ ?_) <;>
    · intro a ha b hb h
      simp only [Finset.mem_filter, dist] at ha hb h
      omega
  · rw [← Finset.sum_filter_add_sum_filter_not F (fun j => j ≤ i), two_mul]
    refine add_le_add (sum_inj h0 hq _ _ ?_) (sum_inj h0 hq _ _ ?_) <;>
    · intro a ha b hb h
      simp only [Finset.mem_filter, dist] at ha hb h
      omega

/-- **The double sum.** The terms `Z i j` have a second moment of at most `a j * q (dist i j) ^ 2`. -/
theorem double_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ℕ → ℝ} (h0 : ∀ k, 0 < q k)
    (hq : Summable q) {a : ℕ → ℝ} (ha : ∀ j < N, 0 ≤ a j) {Z : ℕ → ℕ → Ω → ℝ} (F : Finset ℕ)
    (hZ : ∀ i ∈ F, ∀ j < N, MemLp (Z i j) 2 P)
    (h : ∀ i ∈ F, ∀ j < N, ∫ w, Z i j w ^ 2 ∂P ≤ a j * q (dist i j) ^ 2) :
    ∑ i ∈ F, ∫ w, (∑ j ∈ Finset.range N, Z i j w) ^ 2 ∂P ≤
      4 * (∑' k, q k) ^ 2 * ∑ j ∈ Finset.range N, a j := by
  set Q := ∑' k, q k
  have hQ : 0 ≤ Q := tsum_nonneg fun k => (h0 k).le
  have key (i) (hi : i ∈ F) : ∫ w, (∑ j ∈ Finset.range N, Z i j w) ^ 2 ∂P ≤
      2 * Q * ∑ j ∈ Finset.range N, a j * q (dist i j) := by
    have iZ (j) (hj : j ∈ Finset.range N) : Integrable (fun w => Z i j w ^ 2 / q (dist i j)) P :=
      (hZ i hi j (Finset.mem_range.1 hj)).integrable_sq.div_const _
    calc _ ≤ ∫ w, 2 * Q * ∑ j ∈ Finset.range N, Z i j w ^ 2 / q (dist i j) ∂P := by
          refine integral_mono_of_nonneg (.of_forall fun w => sq_nonneg _)
            ((integrable_finsetSum _ iZ).const_mul _) (.of_forall fun w => ?_)
          refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => (h0 (dist i j)).le)
            (fun j _ => div_nonneg (sq_nonneg (Z i j w)) (h0 (dist i j)).le) fun j _ => ?_).trans ?_
          · exact (mul_div_cancel₀ _ (h0 _).ne').ge
          · exact mul_le_mul_of_nonneg_right (sum_dist (fun k => (h0 k).le) hq _ i).1
              (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (h0 _).le)
      _ = 2 * Q * ∑ j ∈ Finset.range N, (∫ w, Z i j w ^ 2 ∂P) / q (dist i j) := by
          rw [integral_const_mul, integral_finsetSum _ iZ]
          simp only [integral_div]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
          rw [div_le_iff₀ (h0 _), mul_assoc, ← sq]
          exact h i hi j (Finset.mem_range.1 hj)
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, show 4 * Q ^ 2 * ∑ j ∈ Finset.range N, a j =
    2 * Q * ∑ j ∈ Finset.range N, a j * (2 * Q) by rw [← Finset.sum_mul]; ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_dist (fun k => (h0 k).le) hq _ j).2
    (ha j (Finset.mem_range.1 hj))

/-! ### One term -/

/-- All cells between `y i` and the cell `j` are bad. -/
def clear (S : ℕ → Set Batch) (i j : ℕ) : Set Batch := {w | Clear {k | w ∈ S k} i j}

theorem clear_eq (S : ℕ → Set Batch) (i j : ℕ) : clear S i j =
    {w | ∀ k ∈ Finset.Ico i j, w ∉ S k} ∩ {w | ∀ k ∈ Finset.Ico (j + 1) i, w ∉ S k} := by
  ext w
  simp only [clear, Clear, mem_ofPred_eq, mem_inter_iff, Finset.mem_Ico, and_imp, Nat.succ_le_iff]

theorem bad_meas (hS : ∀ k < N, MeasurableSet (S k)) (a : ℕ) {b : ℕ} (hb : b ≤ N) :
    MeasurableSet {w | ∀ k ∈ Finset.Ico a b, w ∉ S k} := by
  have : {w | ∀ k ∈ Finset.Ico a b, w ∉ S k} = ⋂ k ∈ Finset.Ico a b, (S k)ᶜ := by
    ext w; simp
  rw [this]
  exact Finset.measurableSet_biInter _ fun k hk =>
    (hS k (by have := (Finset.mem_Ico.1 hk).2; omega)).compl

/-- The rate of decay. -/
def rate (c : ℝ) (k : ℕ) : ℝ := Real.exp (-(c / 6 * √k))

theorem rate_summable (hc : 0 < c) : Summable (rate c) := by
  have := OracleCount.CLT.level_summable (c := c / 6) (by positivity) 0
  simp only [pow_zero, one_mul] at this
  exact this

/-- **The term of the cell `j`** in the bound for a cut at `y i`. -/
theorem term_sq {P : Measure Batch} [IsProbabilityMeasure P] (hC : 0 < C)
    (hS : ∀ k < N, MeasurableSet (S k))
    (hrun : ∀ i j : ℕ, i ≤ j → j ≤ N → P.real {w | ∀ k ∈ Finset.Ico i j, w ∉ S k} ≤
      C * Real.exp (-(c * √(j - i : ℕ)))) {Y : Batch → ℝ} (h0 : ∀ w, 0 ≤ Y w) (hY : MemLp Y 3 P)
    {a : ℝ} (ha : 1 ≤ a) (h3 : ∫ w, Y w ^ 3 ∂P ≤ C * a ^ (3 / 2 : ℝ)) (hi : i ≤ N) (hj : j < N) :
    MemLp ((clear S i j).indicator fun w => Y w + 1) 2 P ∧
      ∫ w, (clear S i j).indicator (fun w => Y w + 1) w ^ 2 ∂P ≤
        (4 * (C + 1)) ^ (2 / 3 : ℝ) * C ^ (1 / 3 : ℝ) * a * rate c (dist i j) ^ 2 := by
  have m1 := bad_meas hS i hj.le
  have m2 := bad_meas hS (j + 1) hi
  have hB : MeasurableSet (clear S i j) := by rw [clear_eq]; exact m1.inter m2
  have hY1 : MemLp (fun w => Y w + 1) 3 P := hY.add (memLp_const 1)
  have a0 : 0 < a := by linarith
  have hP : P.real (clear S i j) ≤ C * Real.exp (-(c * √(dist i j))) := by
    rw [clear_eq]
    rcases le_or_gt i j with h | h
    · rw [show dist i j = j - i by unfold dist; omega]
      exact (measureReal_mono inter_subset_left).trans (hrun i j h hj.le)
    · rw [show dist i j = i - (j + 1) by unfold dist; omega]
      exact (measureReal_mono inter_subset_right).trans (hrun (j + 1) i h hi)
  have hc : ∫ w, (Y w + 1) ^ 3 ∂P ≤ 4 * (C + 1) * a ^ (3 / 2 : ℝ) := by
    have i3 : Integrable (fun w => Y w ^ 3) P := by
      have := hY.integrable_norm_pow (by norm_num)
      refine this.congr (.of_forall fun w => ?_)
      simp [abs_of_nonneg (h0 w)]
    calc _ ≤ ∫ w, 4 * (Y w ^ 3 + 1) ∂P := by
          refine integral_mono_of_nonneg (.of_forall fun w => pow_nonneg (by linarith [h0 w]) 3)
            ((i3.add (integrable_const 1)).const_mul 4) (.of_forall fun w => ?_)
          have := h0 w
          nlinarith [mul_nonneg (by linarith : 0 ≤ Y w + 1) (sq_nonneg (Y w - 1))]
      _ = 4 * (∫ w, Y w ^ 3 ∂P + 1) := by
          rw [integral_const_mul, integral_add i3 (integrable_const 1)]; simp
      _ ≤ _ := by
          have : 1 ≤ a ^ (3 / 2 : ℝ) := Real.one_le_rpow ha (by norm_num)
          nlinarith
  refine ⟨(hY1.mono_exponent (by norm_num)).indicator hB.nullMeasurableSet, ?_⟩
  refine (Zone.hoelder (fun w => by linarith [h0 w]) hY1 hB).trans ?_
  have e1 : (4 * (C + 1) * a ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = (4 * (C + 1)) ^ (2 / 3 : ℝ) * a := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul a0.le]; norm_num
  have e2 : (C * Real.exp (-(c * √(dist i j)))) ^ (1 / 3 : ℝ) =
      C ^ (1 / 3 : ℝ) * rate c (dist i j) ^ 2 := by
    rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul, rate, ← Real.exp_natCast_mul]
    congr 2; push_cast; ring
  calc _ ≤ (4 * (C + 1) * a ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
        (C * Real.exp (-(c * √(dist i j)))) ^ (1 / 3 : ℝ) := by
        refine mul_le_mul (Real.rpow_le_rpow (integral_nonneg fun w =>
          pow_nonneg (by linarith [h0 w]) 3) hc (by norm_num))
          (Real.rpow_le_rpow measureReal_nonneg hP (by norm_num)) (by positivity) (by positivity)
    _ = _ := by rw [e1, e2]; ring

/-! ### The count of the problem -/

/-- What `EfronCuts` needs. -/
theorem win_basic (hw : IsWin win) (hf : Density f) (hsl : Slow f I) (hn : 0 < n) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (h0 : 0 < a) (hab : a ≤ b) :
    Measurable[countField (Ico a b)] (win f n a b) ∧ MemLp (win f n a b) 2 (poissonSample (law f) n) := by
  have := hf.prob
  rcases hab.eq_or_lt with rfl | hab
  · have e : win f n a a = fun _ => 0 := funext fun w => hw.empty a w
    rw [e]
    exact ⟨@measurable_const _ _ _ (_) _, memLp_const 0⟩
  · obtain ⟨F, hF, e⟩ := Zone.exists_ext hab (hsl.continuousOn (hsl.interval.out ha hb) h0)
    rw [win_congr hw (g := F) (.of_forall fun x hx => e x (Ioo_subset_Icc_self hx))]
    exact ⟨hw.measurable hF hn hab, (hw.four hF hn hab).mono_exponent (by norm_num)⟩

/-- The count of the problem is an extreme count of best lists. -/
theorem win_extreme (hw : IsWin win) (hf : Density f) (hsl : Slow f I) (hn : 0 < n) :
    ∃ ext : Set ℕ → ℕ, (ext = sInf ∨ ext = sSup) ∧ ∀ w : Batch, Function.Injective w.2 →
      ∀ a ∈ I, ∀ b ∈ I, 0 < a → a ≤ b → win f n a b w = extreme ext (mass f n) I w.2 a b := by
  have key (w : Batch) (hX : Function.Injective w.2) (a) (ha : a ∈ I) (b) (hb : b ∈ I) (h0 : 0 < a)
      (hab : a < b) := partsWin f I n w.1 w.2 a b hf hn hX hab (hsl.interval.out ha hb)
        (hsl.continuousOn (hsl.interval.out ha hb) h0)
  have self (w : Batch) (a) (ha : a ∈ I) :=
    counts_self (V := mass f n) (X := w.2) (p := (a, FreeCuts.below w.2 a))
      ⟨ha, le_rfl, FreeCuts.below_le_upto w.2 _⟩
  rcases id hw with h | h
  · refine ⟨sInf, .inl rfl, fun w hX a ha b hb h0 hab => ?_⟩
    rcases hab.eq_or_lt with rfl | hab
    · rw [hw.empty, extreme, self w a ha]; simp
    · rw [h, extreme, ← key w hX a ha b hb h0 hab]; rfl
  · refine ⟨sSup, .inr rfl, fun w hX a ha b hb h0 hab => ?_⟩
    rcases hab.eq_or_lt with rfl | hab
    · rw [hw.empty, extreme, self w a ha]; simp
    · rw [h, extreme, ← key w hX a ha b hb h0 hab]; rfl

/-- **The variance of the count of a row**, from the inequality of Efron and Stein with cuts. -/
theorem _root_.TameBins.Edge.rowVar_of (hE : EfronCuts) : RowVar := by
  classical
  intro C c hC hc
  set A : ℝ := (4 * (C + 1)) ^ (2 / 3 : ℝ) * C ^ (1 / 3 : ℝ)
  set Q : ℝ := ∑' k, rate c k
  have hA : 0 < A := by positivity
  set K : ℝ := 6 * (C + 32 * (4 * Q ^ 2 * A))
  have hK : 0 < K := by positivity
  refine ⟨K * (C + 1), by positivity, fun f I n N y S M hf hsl hI hn hR win hw => ?_⟩
  have := hf.prob
  have : NullSingletonClass (law f) := by unfold law; infer_instance
  set P := poissonSample (law f) n
  have hpos : ∀ j ≤ N, 0 < y j := by
    intro j
    induction j with
    | zero => exact fun _ => hR.pos
    | succ j ih => intro hj; linarith [ih (by omega), hR.step j hj]
  have hy (j) (hj : j < N) : y j < y (j + 1) := by linarith [hpos j hj.le, hR.step j hj]
  have hle {i j} (hij : i ≤ j) (hj : j ≤ N) : y i ≤ y j := row_mono hy hij hj
  have basic {i j} (hij : i ≤ j) (hj : j ≤ N) := win_basic hw hf hsl hn (hR.mem i (hij.trans hj))
    (hR.mem j hj) (hpos i (hij.trans hj)) (hle hij hj)
  have h0N := basic (Nat.zero_le N) le_rfl
  refine ⟨h0N.1.mono (countField_mono (Ico_subset_Icc_self.trans
    (hsl.interval.out (hR.mem 0 (Nat.zero_le N)) (hR.mem N le_rfl)))) le_rfl, h0N.2, ?_⟩
  set a : ℕ → ℝ := fun j => 1 + (mass f n (y (j + 1)) - mass f n (y j))
  have ha (j) (hj : j < N) : 1 ≤ a j := by
    have := mass_mono hf n (hy j hj).le
    simp only [a]; linarith
  let Z (i j : ℕ) : Batch → ℝ := (clear S i j).indicator fun w => M j w + 1
  have hZ (i) (hi : i ≤ N) (j) (hj : j < N) := term_sq (i := i) hC
    (fun k hk => countField_le _ _ (hR.event k hk)) hR.run (hR.size j hj).nonneg (hR.size j hj).memLp
    (ha j hj) (hR.size j hj).cube hi hj
  have hZ0 (i j) (hj : j < N) (w) : 0 ≤ Z i j w :=
    indicator_nonneg (fun w _ => by linarith [(hR.size j hj).nonneg w]) w
  -- the cuts
  obtain ⟨ext, he, hext⟩ := win_extreme hw hf hsl hn
  have hsite : ∀ᵐ w ∂P, ∀ j < N, Site (mass f n) I w.2 (y j) (y (j + 1)) (w ∈ S j) (M j w) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun hj => (hR.size j hj).site
  have hcut {s i t : ℕ} (hsi : s ≤ i) (hit : i ≤ t) (ht : t ≤ N) :
      ∫ w, (win f n (y s) (y t) w - win f n (y s) (y i) w - win f n (y i) (y t) w) ^ 2 ∂P ≤
        16 * ∫ w, (∑ j ∈ Finset.range N, Z i j w) ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun w => sq_nonneg _)
      ((memLp_finsetSum _ fun j hj =>
        (hZ i (hit.trans ht) j (Finset.mem_range.1 hj)).1).integrable_sq.const_mul _) ?_
    filter_upwards [hsite, OracleCount.poissonSample_injective (μ := law f) n] with w h1 h2
    have hs := hsi.trans (hit.trans ht)
    have hi := hit.trans ht
    have h3 := rowCut f I n w.1 w.2 N y {k | w ∈ S k} (fun j => M j w) ext hf hn h2 hI hsl.interval he
      hR.mem hy (fun j hj => (hR.size j hj).nonneg w) h1 s i t hsi hit ht
    rw [← hext w h2 _ (hR.mem s hs) _ (hR.mem t ht) (hpos s hs) (hle (hsi.trans hit) ht),
      ← hext w h2 _ (hR.mem s hs) _ (hR.mem i hi) (hpos s hs) (hle hsi hi),
      ← hext w h2 _ (hR.mem i hi) _ (hR.mem t ht) (hpos i hi) (hle hit ht)] at h3
    have h4 : (∑ j ∈ Finset.Ico s t, if Clear {k | w ∈ S k} i j then M j w + 1 else 0) ≤
        ∑ j ∈ Finset.range N, Z i j w := by
      have e (j) : (if Clear {k | w ∈ S k} i j then M j w + 1 else 0) = Z i j w := by
        simp only [Z, indicator_apply]; rfl
      simp only [e]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ =>
        hZ0 i j (Finset.mem_range.1 hj) w
      have := (Finset.mem_Ico.1 hj).2
      exact Finset.mem_range.2 (by omega)
    have h5 := h3.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq (Finset.sum_congr rfl
      fun j _ => by congr)) h4) (by norm_num : (0 : ℝ) ≤ 4))
    calc _ ≤ (4 * ∑ j ∈ Finset.range N, Z i j w) ^ 2 := sq_le_sq' (abs_le.1 h5).1 (abs_le.1 h5).2
      _ = _ := by ring
  have hsum := double_sum (P := P) (q := rate c) (fun k => Real.exp_pos _) (rate_summable hc)
    (a := fun j => A * a j) (fun j hj => by have := ha j hj; positivity) (Z := Z)
    (Finset.range (N + 1)) (fun i hi j hj => (hZ i (by simpa [Nat.lt_succ_iff] using hi) j hj).1)
    fun i hi j hj => (hZ i (by simpa [Nat.lt_succ_iff] using hi) j hj).2
  set D : ℕ → ℝ := fun i => ∫ w, (∑ j ∈ Finset.range N, Z i j w) ^ 2 ∂P
  have hD (i) : 0 ≤ D i := integral_nonneg fun w => sq_nonneg _
  have d1 : ∑ i ∈ Finset.range N, D i ≤ ∑ i ∈ Finset.range (N + 1), D i := by
    rw [Finset.sum_range_succ]; linarith [hD N]
  have d2 : ∑ i ∈ Finset.range N, D (i + 1) ≤ ∑ i ∈ Finset.range (N + 1), D i := by
    rw [Finset.sum_range_succ']; linarith [hD 0]
  have h1 := hE (law f) n N y (fun i j => win f n (y i) (y j)) hy
    (fun i => funext fun w => hw.empty _ w) fun i j hij hj => basic hij hj
  have h2 : ∑ i ∈ Finset.range N, (Var[win f n (y i) (y (i + 1)); P] +
      ∫ w, (win f n (y 0) (y N) w - win f n (y 0) (y i) w - win f n (y i) (y N) w) ^ 2 ∂P +
      ∫ w, (win f n (y i) (y N) w - win f n (y i) (y (i + 1)) w - win f n (y (i + 1)) (y N) w) ^ 2
        ∂P) ≤ ∑ i ∈ Finset.range N, (C * a i + 16 * D i + 16 * D (i + 1)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    exact add_le_add (add_le_add ((hR.size i hi).var win hw) (hcut (Nat.zero_le i) hi.le le_rfl))
      (hcut (Nat.le_succ i) hi le_rfl)
  have h3 : ∑ i ∈ Finset.range N, a i = N + (mass f n (y N) - mass f n (y 0)) := by
    simp only [a, Finset.sum_add_distrib, Finset.sum_range_sub (fun j => mass f n (y j))]
    simp
  have h4 : ∑ i ∈ Finset.range N, a i ≤ (C + 1) * (1 + (mass f n (y N) - mass f n (y 0))) := by
    rw [h3]; linarith [hR.few]
  have h5 := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h5 hsum
  change _ ≤ 4 * Q ^ 2 * _ at hsum
  calc _ ≤ 6 * (C * ∑ i ∈ Finset.range N, a i + 32 * (4 * Q ^ 2 * (A * ∑ i ∈ Finset.range N, a i))) := by
        linarith
    _ = K * ∑ i ∈ Finset.range N, a i := by simp only [K]; ring
    _ ≤ K * ((C + 1) * (1 + (mass f n (y N) - mass f n (y 0)))) := by gcongr
    _ = _ := by ring

theorem _root_.TameBins.Edge.rowVar : RowVar := rowVar_of efronCuts

end TameBins.Edge.Cells
