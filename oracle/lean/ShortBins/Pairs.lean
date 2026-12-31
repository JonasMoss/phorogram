import ShortBins.Swap
import ClosePair.Mean
import Mathlib.Tactic

/-! # A window with n² w |J| large holds a close pair

Cut the window J in cells of width w and count the ordered pairs in the same cell. The mean is at
least of order n² w |J| and the variance is at most of this order (`pair_var`). So the chance of no
pair is at most of order 1/(n² w |J|) (`no_pair`). -/

open MeasureTheory ProbabilityTheory Set Finset
noncomputable section
namespace OracleCount.ShortBins
open GeneralPilot SharpRisk ClosePair

variable {n m : ℕ} {f g : ℝ → ℝ} {α w F c₀ : ℝ}

/-- The cell c of the window that starts at α. -/
def cell (α w : ℝ) (c : ℕ) : Set ℝ := Set.Ico (α + c*w) (α + (c+1)*w)

theorem cell_meas (α w : ℝ) (c : ℕ) : MeasurableSet (cell α w c) := measurableSet_Ico

/-- 1 if x and y are in the same cell. -/
def same (α w : ℝ) (m : ℕ) (x y : ℝ) : ℝ :=
  ∑ c ∈ range m, (cell α w c).indicator 1 x * (cell α w c).indicator 1 y

theorem ind_cases (s : Set ℝ) (x : ℝ) : s.indicator (1 : ℝ → ℝ) x = 0 ∨ s.indicator (1 : ℝ → ℝ) x = 1 := by
  by_cases h : x ∈ s <;> simp [h]

theorem ind_nonneg (s : Set ℝ) (x : ℝ) : 0 ≤ s.indicator (1 : ℝ → ℝ) x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

@[fun_prop] theorem ind_meas (α w : ℝ) (c : ℕ) : Measurable ((cell α w c).indicator (1 : ℝ → ℝ)) :=
  measurable_one.indicator (cell_meas α w c)

theorem same_nonneg (x y : ℝ) : 0 ≤ same α w m x y :=
  sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)

theorem same_comm (x y : ℝ) : same α w m x y = same α w m y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

/-- The window. -/
def window (α w : ℝ) (m : ℕ) : Set ℝ := Set.Ico α (α + m*w)

theorem same_pos (hw : 0 < w) {x y : ℝ} (h : same α w m x y ≠ 0) :
    x ∈ window α w m ∧ y ∈ window α w m ∧ |x-y| < w := by
  obtain ⟨c, hc, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  have hx := mem_of_indicator_ne_zero (left_ne_zero_of_mul h1)
  have hy := mem_of_indicator_ne_zero (right_ne_zero_of_mul h1)
  have hc : (c:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hc
  have h2 : ((c:ℝ)+1)*w ≤ m*w := by gcongr
  have h3 : 0 ≤ (c:ℝ)*w := by positivity
  have e : α + ((c:ℝ)+1)*w = α + c*w + w := by ring
  obtain ⟨a1, a2⟩ := hx
  obtain ⟨b1, b2⟩ := hy
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by rw [abs_lt]; constructor <;> linarith⟩

theorem same_le_one (hw : 0 < w) (x y : ℝ) : same α w m x y ≤ 1 := by
  by_cases h : ∃ c ∈ range m, x ∈ cell α w c
  · obtain ⟨c, hc, hx⟩ := h
    rw [same, sum_eq_single_of_mem c hc]
    · rcases ind_cases (cell α w c) x with h1 | h1 <;> rcases ind_cases (cell α w c) y with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    · intro d _ hd
      rw [indicator_of_notMem, zero_mul]
      intro hx'
      refine hd ?_
      have h1 : (d:ℝ) < c+1 := by
        have := hx'.1.trans_lt hx.2
        exact lt_of_mul_lt_mul_right (by linarith) hw.le
      have h2 : (c:ℝ) < d+1 := by
        have := hx.1.trans_lt hx'.2
        exact lt_of_mul_lt_mul_right (by linarith) hw.le
      have h1 : d < c+1 := by exact_mod_cast h1
      have h2 : c < d+1 := by exact_mod_cast h2
      omega
  · push Not at h
    rw [same, sum_eq_zero fun c hc => by rw [indicator_of_notMem (h c hc), zero_mul]]
    norm_num

theorem same_le (hw : 0 < w) (x y : ℝ) :
    same α w m x y ≤ (window α w m).indicator 1 x * near w (x-y) := by
  by_cases h : same α w m x y = 0
  · rw [h]; exact mul_nonneg (ind_nonneg _ _) (near_nonneg _ _)
  · obtain ⟨h1, -, h2⟩ := same_pos hw h
    rw [indicator_of_mem h1, near, ite_eq_left h2]
    simpa using same_le_one hw x y

@[fun_prop] theorem same_meas : Measurable fun z : ℝ × ℝ => same α w m z.1 z.2 := by
  unfold same; fun_prop

/-- Ordered pairs in the same cell. -/
def count (α w : ℝ) (m : ℕ) (X : Fin n → ℝ) : ℝ := ∑ i, ∑ j ∈ univ.erase i, same α w m (X i) (X j)

/-- The pairs with the observation k. -/
def with_ (α w : ℝ) (m : ℕ) (k : Fin n) (X : Fin n → ℝ) : ℝ := ∑ j ∈ univ.erase k, same α w m (X k) (X j)

theorem same_meas' (i j : Fin n) : Measurable fun X : Fin n → ℝ => same α w m (X i) (X j) := by
  unfold same; fun_prop

theorem with_meas (k : Fin n) : Measurable (with_ (n := n) α w m k) :=
  Finset.measurable_sum _ fun _ _ => same_meas' _ _

theorem count_meas : Measurable (count (n := n) α w m) :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ => same_meas' _ _

theorem count_step (k : Fin n) (X : Fin n → ℝ) : count α w m X = 2*with_ α w m k X +
    ∑ i ∈ univ.erase k, ∑ j ∈ (univ.erase i).erase k, same α w m (X i) (X j) := by
  have h (i) (hi : i ∈ univ.erase k) : ∑ j ∈ univ.erase i, same α w m (X i) (X j) =
      same α w m (X k) (X i) + ∑ j ∈ (univ.erase i).erase k, same α w m (X i) (X j) := by
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨(ne_of_mem_erase hi).symm, mem_univ k⟩), same_comm]
  rw [count, ← add_sum_erase _ _ (mem_univ k), sum_congr rfl h, sum_add_distrib]
  unfold with_; ring

theorem count_change (k : Fin n) (X : Fin n → ℝ) (y : ℝ) :
    count α w m (Function.update X k y) - count α w m X ≤ 2*with_ α w m k (Function.update X k y) := by
  rw [count_step k, count_step k X]
  have h : ∑ i ∈ univ.erase k, ∑ j ∈ (univ.erase i).erase k,
      same α w m (Function.update X k y i) (Function.update X k y j) =
      ∑ i ∈ univ.erase k, ∑ j ∈ (univ.erase i).erase k, same α w m (X i) (X j) :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_erase hi), Function.update_of_ne (ne_of_mem_erase hj)]
  have : 0 ≤ with_ α w m k X := sum_nonneg fun _ _ => same_nonneg _ _
  linarith

/-! ### Moments -/

theorem window_law (hF0 : 0 ≤ F) (hF : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ F) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal ((window α w m).indicator 1 (-(x-y))) ∂densLaw f ≤
      ENNReal.ofReal (F*(m*w)) := by
  refine (law_le hF _).trans ?_
  rw [ENNReal.ofReal_mul hF0]
  gcongr
  have e : (fun y => ENNReal.ofReal ((window α w m).indicator 1 (-(x-y)))) =
      (Set.Ico (α+x) (α+m*w+x)).indicator 1 := by
    funext y
    by_cases h : y ∈ Set.Ico (α+x) (α+m*w+x)
    · rw [indicator_of_mem h, indicator_of_mem (show -(x-y) ∈ window α w m from
        ⟨by linarith [h.1], by linarith [h.2]⟩)]; simp
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ⟨by linarith [h'.1],
        by linarith [h'.2]⟩)]; simp
  rw [e, lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- One observation in the window and one near it. -/
def pre (α w : ℝ) (m : ℕ) (k j : Fin n) (X : Fin n → ℝ) : ℝ :=
  (window α w m).indicator 1 (X k) * near w (X k - X j)

theorem window_ind_meas : Measurable ((window α w m).indicator (1 : ℝ → ℝ)) :=
  measurable_one.indicator measurableSet_Ico

theorem pre_meas (k j : Fin n) : Measurable (pre α w m k j) :=
  (window_ind_meas.comp (measurable_pi_apply k)).mul
    ((near_meas w).comp ((measurable_pi_apply k).sub (measurable_pi_apply j)))

theorem pre_nonneg (k j : Fin n) (X : Fin n → ℝ) : 0 ≤ pre α w m k j X :=
  mul_nonneg (ind_nonneg _ _) (near_nonneg _ _)

section
variable [IsProbabilityMeasure (densLaw f)] (hF0 : 0 ≤ F) (hF : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ F)
  (hw : 0 < w)
include hF0 hF hw

theorem pre_one {k j : Fin n} (h : j ≠ k) : Integrable (pre α w m k j) (sampleLaw f n) ∧
    ∫ X, pre α w m k j X ∂sampleLaw f n ≤ F*(m*w)*(F*(2*w)) := by
  have h1 := single (n := n) (f := f) (K := fun d => (window α w m).indicator (1 : ℝ → ℝ) (-d))
    (window_ind_meas.comp measurable_neg) (fun _ => ind_nonneg _ _) (by positivity)
    (window_law hF0 hF) 0 k
  simp only [zero_sub, neg_neg] at h1
  exact more (near_meas w) (near_nonneg w) (by positivity) (by positivity) (near_law hF0 hF)
    (window_ind_meas.comp (measurable_pi_apply k)) (fun _ => ind_nonneg _ _)
    (φ := fun X => X k) (measurable_pi_apply k) (m := j)
    (fun X y => Function.update_of_ne h.symm _ _)
    (fun X y => by simp only [Function.comp, Function.update_of_ne h.symm]) h1.1 h1.2

theorem pre_two {k j l : Fin n} (h : j ≠ k) (hl : l ≠ k) (hjl : l ≠ j) :
    Integrable (fun X => pre α w m k j X * near w (X k - X l)) (sampleLaw f n) ∧
    ∫ X, pre α w m k j X * near w (X k - X l) ∂sampleLaw f n ≤ F*(m*w)*(F*(2*w))*(F*(2*w)) := by
  have h1 := pre_one (α := α) (m := m) (n := n) hF0 hF hw h
  exact more (near_meas w) (near_nonneg w) (by positivity) (by positivity) (near_law hF0 hF)
    (pre_meas k j) (pre_nonneg k j) (φ := fun X => X k) (measurable_pi_apply k) (m := l)
    (fun X y => Function.update_of_ne hl.symm _ _)
    (fun X y => by simp only [pre, Function.update_of_ne hl.symm, Function.update_of_ne hjl.symm])
    h1.1 h1.2

/-- The second moment of the number of partners of one observation. -/
theorem with_sq (k : Fin n) : Integrable (fun X => with_ α w m k X^2) (sampleLaw f n) ∧
    ∫ X, with_ α w m k X^2 ∂sampleLaw f n ≤
      n*(F*(m*w)*(F*(2*w))) + n*(n*(F*(m*w)*(F*(2*w))*(F*(2*w)))) := by
  let G (X : Fin n → ℝ) : ℝ := (∑ j ∈ univ.erase k, pre α w m k j X) +
    ∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, pre α w m k j X * near w (X k - X l)
  have h1 := sum_int' (μ := sampleLaw f n) (univ.erase k) (g := fun j X => pre α w m k j X)
    (by positivity) fun j hj => pre_one (α := α) (m := m) hF0 hF hw (ne_of_mem_erase hj)
  have h2 := sum_int' (μ := sampleLaw f n) (univ.erase k)
    (g := fun j X => ∑ l ∈ (univ.erase k).erase j, pre α w m k j X * near w (X k - X l))
    (by positivity) fun j hj => sum_int' (μ := sampleLaw f n) ((univ.erase k).erase j)
      (g := fun l X => pre α w m k j X * near w (X k - X l)) (by positivity)
      fun l hl => pre_two (α := α) (m := m) hF0 hF hw (ne_of_mem_erase hj)
        (ne_of_mem_erase (mem_of_mem_erase hl)) (ne_of_mem_erase hl)
  have hle (X : Fin n → ℝ) : with_ α w m k X^2 ≤ G X := by
    change _ ≤ (∑ j ∈ _, _) + ∑ j ∈ _, _
    rw [sq, with_, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [← add_sum_erase _ _ hj, mul_add, mul_sum]
    have s0 := same_nonneg (α := α) (w := w) (m := m) (X k) (X j)
    have s1 := same_le (α := α) (m := m) hw (X k) (X j)
    refine add_le_add ?_ (sum_le_sum fun l hl => ?_)
    · exact (mul_le_of_le_one_right s0 (same_le_one hw _ _)).trans s1
    · refine mul_le_mul s1 ((same_le hw _ _).trans ?_) (same_nonneg _ _) (pre_nonneg k j X)
      refine mul_le_of_le_one_left (near_nonneg _ _) ?_
      rcases ind_cases (window α w m) (X k) with h | h <;> rw [h] <;> norm_num
  have hi := h1.1.add h2.1
  refine ⟨hi.mono' ((with_meas k).pow_const 2).aestronglyMeasurable (ae_of_all _ fun X => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle X
  · refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi (ae_of_all _ hle)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add h1.1 h2.1]; exact add_le_add h1.2 h2.2
end

theorem count_nonneg (X : Fin n → ℝ) : 0 ≤ count α w m X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => same_nonneg _ _

theorem count_le (hw : 0 < w) (X : Fin n → ℝ) : count α w m X ≤ n*n := by
  have h (i : Fin n) : ∑ j ∈ univ.erase i, same α w m (X i) (X j) ≤ n := by
    refine (sum_le_card_nsmul _ _ 1 fun j _ => same_le_one hw _ _).trans ?_
    rw [nsmul_eq_mul, mul_one]; exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
  refine (sum_le_card_nsmul _ _ _ fun i _ => h i).trans ?_
  simp

theorem pair_var (hD : Dens f g) (hF0 : 0 ≤ F) (hF : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ F) (hw : 0 < w) :
    variance (count (n := n) α w m) (sampleLaw f n) ≤
      8*F^2*(1 + 2*F*(n*w))*(n^2*w*(m*w)) := by
  have := hD.prob
  refine (stein_sum (densLaw f) count_meas (M := n*n) (fun X => ?_)
    (H := fun k X => 2*with_ α w m k X) (fun k => (with_meas k).const_mul 2)
    (fun k => ?_) (fun k X => ?_) count_change).trans ?_
  · rw [abs_of_nonneg (count_nonneg X)]; exact count_le hw X
  · simp only [mul_pow]; exact (with_sq hF0 hF hw k).1.const_mul (2^2)
  · exact mul_nonneg zero_le_two (sum_nonneg fun _ _ => same_nonneg _ _)
  · refine (sum_le_card_nsmul _ _ (4*(n*(F*(m*w)*(F*(2*w))) + n*(n*(F*(m*w)*(F*(2*w))*(F*(2*w)))))) 
      fun k _ => ?_).trans_eq ?_
    · simp only [mul_pow]
      rw [integral_const_mul]
      have := (with_sq (α := α) (m := m) hF0 hF hw k).2
      norm_num
      exact this
    · rw [nsmul_eq_mul, card_univ, Fintype.card_fin]; ring

theorem count_mean (hD : Dens f g) (hw : 0 < w) (hα : 0 ≤ α) (hα' : α + m*w ≤ 1) (hc : 0 ≤ c₀)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, c₀ ≤ f x) (hn : 2 ≤ n) :
    c₀^2/2*(n^2*w*(m*w)) ≤ ∫ X, count α w m X ∂sampleLaw f n := by
  have := hD.prob
  have hi (c : ℕ) (i j : Fin n) : Integrable (fun X : Fin n → ℝ => (cell α w c).indicator (1 : ℝ → ℝ) (X i) *
      (cell α w c).indicator (1 : ℝ → ℝ) (X j)) (sampleLaw f n) := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun X => ?_)
    rcases ind_cases (cell α w c) (X i) with h1 | h1 <;>
      rcases ind_cases (cell α w c) (X j) with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have h1 (i j : Fin n) (h : j ∈ univ.erase i) :
      m*(c₀*w)^2 ≤ ∫ X, same α w m (X i) (X j) ∂sampleLaw f n := by
    unfold same
    rw [integral_finsetSum _ fun c _ => hi c i j]
    refine le_of_eq_of_le ?_ (card_nsmul_le_sum _ _ ((c₀*w)^2) fun c hc => ?_)
    · rw [card_range, nsmul_eq_mul]
    · rw [sampleLaw, iidLaw, two_in (densLaw f) (cell_meas α w c) (ne_of_mem_erase h).symm]
      have hc : (c:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hc
      have h2 : ((c:ℝ)+1)*w ≤ m*w := by gcongr
      have h3 := law_bin_ge hD (a := α+c*w) (b := α+(c+1)*w) (by positivity) (by nlinarith)
        (by linarith) hf
      rw [show α+(c+1)*w-(α+c*w) = w by ring] at h3
      exact pow_le_pow_left₀ (by positivity) h3 2
  have hs (i j : Fin n) : Integrable (fun X => same α w m (X i) (X j)) (sampleLaw f n) :=
    integrable_finsetSum _ fun c _ => hi c i j
  unfold count
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hs i j]
  have h2 (i : Fin n) (_ : i ∈ Finset.univ) : (n-1)*(m*(c₀*w)^2) ≤
      ∫ X, ∑ j ∈ univ.erase i, same α w m (X i) (X j) ∂sampleLaw f n := by
    rw [integral_finsetSum _ fun j _ => hs i j]
    refine le_of_eq_of_le ?_ (card_nsmul_le_sum _ _ _ fun j hj => h1 i j hj)
    rw [nsmul_eq_mul, cast_card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  refine le_trans ?_ (card_nsmul_le_sum _ _ _ h2)
  rw [nsmul_eq_mul, card_univ, Fintype.card_fin]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (n:ℝ)^2/2 ≤ n*(n-1) := by nlinarith
  calc _ = (n:ℝ)^2/2*(m*(c₀*w)^2) := by ring
    _ ≤ n*(n-1)*(m*(c₀*w)^2) := by gcongr
    _ = _ := by ring

/-- **The chance that a window has no close pair.** -/
theorem no_pair (hD : Dens f g) (hF : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ F) (hw : 0 < w)
    (hm : 0 < m) (hα : 0 ≤ α) (hα' : α + m*w ≤ 1) (hc : 0 < c₀)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, c₀ ≤ f x) (hn : 2 ≤ n) (hnw : n*w ≤ 1) :
    (sampleLaw f n).real {X | count α w m X = 0} ≤ 32*F^2*(1+2*F)/c₀^4/(n^2*w*(m*w)) := by
  have := hD.prob
  have hF0 : 0 ≤ F := (hD.nonneg 0).trans (hF 0 (by simp))
  have hn' : (0:ℝ) < n := by positivity
  have hm' : (0:ℝ) < m := by positivity
  set S := (n:ℝ)^2*w*(m*w) with hS
  have hS0 : 0 < S := by positivity
  have h1 := count_mean (n := n) hD hw hα hα' hc.le hf hn
  have h2 := pair_var (n := n) (α := α) (m := m) hD hF0 hF hw
  rw [← hS] at h1 h2
  set μ := ∫ X, count α w m X ∂sampleLaw f n
  have hμ : 0 < μ := (show 0 < c₀^2/2*S by positivity).trans_le h1
  have hL : MemLp (count (n := n) α w m) 2 (sampleLaw f n) :=
    MemLp.of_bound count_meas.aestronglyMeasurable (n*n) (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (count_nonneg X)]; exact count_le hw X)
  have h3 := meas_ge_le_variance_div_sq hL hμ
  have h4 : (sampleLaw f n).real {X | count α w m X = 0} ≤ variance (count α w m) (sampleLaw f n)/μ^2 := by
    refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      (le_trans (measure_mono fun X hX => ?_) h3)
    have hX : count α w m X = 0 := hX
    change μ ≤ |count α w m X - μ|
    rw [hX, zero_sub, abs_neg, abs_of_pos hμ]
  refine h4.trans ?_
  have h5 : variance (count α w m) (sampleLaw f n) ≤ 8*F^2*(1+2*F)*S := h2.trans (by
    have : 2*F*(n*w) ≤ 2*F := mul_le_of_le_one_right (by positivity) hnw
    gcongr)
  calc _ ≤ 8*F^2*(1+2*F)*S/(c₀^2/2*S)^2 := by gcongr
    _ = _ := by field_simp; ring

/-- Two observations in one cell. -/
theorem exists_pair (hw : 0 < w) {X : Fin n → ℝ} (h : count α w m X ≠ 0) : ∃ i j, i ≠ j ∧
    X i ≤ X j ∧ X j < X i + w ∧ α ≤ X i ∧ X j < α + m*w := by
  obtain ⟨i, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j, hj, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨a, b, c⟩ := same_pos hw h2
  have c := abs_lt.mp c
  rcases le_total (X i) (X j) with h3 | h3
  · exact ⟨i, j, (ne_of_mem_erase hj).symm, h3, by linarith, a.1, b.2⟩
  · exact ⟨j, i, ne_of_mem_erase hj, h3, by linarith, b.1, a.2⟩

end OracleCount.ShortBins
