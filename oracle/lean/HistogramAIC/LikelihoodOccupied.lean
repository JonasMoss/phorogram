module
public import HistogramAIC.LikelihoodLinear
import Mathlib.Tactic

/-! Occupied observation-cut fits in oracle/notes/likelihood-count.md,
"A finite-sample comparison in Lean". Right-closed bins contain their cut. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot

/-- Counts may be chosen after seeing the data. Only occupancy, their sum
and the geometry enter the deterministic comparison. -/
structure Occupied (n k : ℕ) where
  left : Fin k → ℝ
  right : Fin k → ℝ
  count : Fin k → ℕ
  pos : 0 < n
  nonempty : ∀ i, 0 < count i
  total : ∑ i, count i = n
  lo : ∀ i, 0 ≤ left i
  hi : ∀ i, right i ≤ 1
  width : ∀ i, 1 / (n : ℝ) ≤ right i - left i
  cover : ∀ x ∈ Ioc (0:ℝ) 1, ∃! i, x ∈ Ioc (left i) (right i)

variable {n k : ℕ}

namespace Occupied
variable (a : Occupied n k)

def height (i : Fin k) := (a.count i : ℝ) / n / (a.right i - a.left i)
def hist (x : ℝ) := ∑ i, (Ioc (a.left i) (a.right i)).indicator (fun _ => a.height i) x

theorem bounds {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    1 / (n:ℝ) ≤ a.hist x ∧ a.hist x ≤ n := by
  obtain ⟨i, hi, hu⟩ := a.cover x hx
  have hn : 0 < (n:ℝ) := by exact_mod_cast a.pos
  have hw := a.width i
  have hp : 0 < a.right i - a.left i := lt_of_lt_of_le (by positivity) hw
  have hc : (1:ℝ) ≤ a.count i := by exact_mod_cast a.nonempty i
  have hc' : (a.count i:ℝ) ≤ n := by
    exact_mod_cast (Finset.single_le_sum (f := a.count) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq a.total
  unfold hist
  rw [Finset.sum_eq_single i, indicator_of_mem hi]
  · unfold height
    constructor
    · rw [le_div_iff₀ hp, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith [a.lo i, a.hi i]) hn.le
    · rw [div_le_iff₀ hp]
      exact (div_le_one_of_le₀ hc' hn.le).trans (by
        simpa [hn.ne'] using mul_le_mul_of_nonneg_left hw hn.le)
  · exact fun j _ hji => indicator_of_notMem (fun h => hji (hu j h)) _
  · simp

theorem mass : (∫ x in Ioc (0:ℝ) 1, a.hist x) = 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast a.pos
  unfold hist
  rw [integral_finsetSum _ fun i _ =>
    (integrable_const (a.height i)).indicator measurableSet_Ioc]
  have hm (i : Fin k) :
      (∫ x in Ioc (0:ℝ) 1, (Ioc (a.left i) (a.right i)).indicator
        (fun _ => a.height i) x) = (a.count i:ℝ) / n := by
    have hs : Ioc (a.left i) (a.right i) ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc (a.lo i) (a.hi i)
    have hp : 0 < a.right i - a.left i := lt_of_lt_of_le (by positivity) (a.width i)
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hs, setIntegral_const, Real.volume_real_Ioc_of_le (sub_nonneg.mp hp.le),
      smul_eq_mul, height, mul_div_cancel₀ _ hp.ne']
  simp_rw [hm]
  rw [← Finset.sum_div, ← Nat.cast_sum, a.total, div_self hn.ne']

def ratio (x : ℝ) := a.hist x / density x

theorem normalized : (∫ x, a.ratio x ∂linearLaw) = 1 := by
  rw [integrate_linear]
  refine Eq.trans ?_ a.mass
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  exact mul_div_cancel₀ _ (show 0 < density x by unfold density; linarith [hx.1]).ne'

theorem measurable_ratio : Measurable a.ratio := by
  unfold ratio hist density
  exact (Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.indicator measurableSet_Ioc).div (by fun_prop)

theorem ratio_bounds {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    1 / (2*(n:ℝ)) ≤ a.ratio x ∧ a.ratio x ≤ 2*n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast a.pos
  have hd : 0 < density x := by unfold density; linarith [hx.1]
  obtain ⟨hl,hu⟩ := a.bounds hx
  unfold ratio
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · refine le_trans ?_ hl
    field_simp
    unfold density
    linarith [hx.2]
  · unfold density
    nlinarith [hx.1]

theorem log_bounds {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    0 < a.ratio x ∧ |Real.log (a.ratio x)| ≤ 2 + Real.log n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast a.pos
  obtain ⟨hl,hu⟩ := a.ratio_bounds hx
  have hv : 0 < a.ratio x := lt_of_lt_of_le (by positivity) hl
  have h : Real.log (2*n) ≤ 2 + Real.log n := by
    rw [Real.log_mul (by norm_num) hn.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨hv, abs_le.mpr ⟨?_, (Real.log_le_log hv hu).trans h⟩⟩
  have hh := Real.log_le_log (by positivity) hl
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at hh
  linarith

end Occupied

def pilotRatio (s x : ℝ) := (1 + s * (x - 1/2)) / density x

theorem pilot_bound (s : ℝ) : ∀ᵐ x ∂linearLaw, |1 - pilotRatio s x| ≤ |s - 1| := by
  filter_upwards [support] with x hx
  exact linear_pilot ⟨hx.1.le,hx.2⟩ s

/-- An occupied histogram supplies every hypothesis of the KL comparison. -/
def Occupied.fit (a : Occupied n k) (s : ℝ) :
    Fit linearLaw (pilotRatio s) (2 + Real.log n) where
  v := a.ratio
  lower := by
    filter_upwards [support] with x hx
    exact ⟨(a.log_bounds hx).1, (abs_le.mp (a.log_bounds hx).2).1⟩
  normalized := a.normalized
  integrable := by
    apply (integrable_const (2*(n:ℝ))).mono' a.measurable_ratio.aestronglyMeasurable
    filter_upwards [support] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (a.log_bounds hx).1]
    exact (a.ratio_bounds hx).2
  logInt := by
    apply (integrable_const (2 + Real.log n)).mono'
      a.measurable_ratio.log.aestronglyMeasurable
    filter_upwards [support] with x hx
    exact (Real.norm_eq_abs _).trans_le (a.log_bounds hx).2
  pilotInt := by
    have hm : Measurable (pilotRatio s) := by unfold pilotRatio density; fun_prop
    apply (integrable_const ((1 + |s - 1|)*(2 + Real.log n))).mono'
      (hm.mul a.measurable_ratio.log).aestronglyMeasurable
    filter_upwards [support, pilot_bound s] with x hx hr
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    refine mul_le_mul ?_ (a.log_bounds hx).2 (abs_nonneg _) (by positivity)
    rw [abs_le] at hr ⊢
    constructor <;> linarith

theorem occupied_oracle {m : ℕ} (a : Occupied n k) (b : Occupied n m)
    (s : ℝ) {ε : ℝ} (he : 0 < ε) {p q : ℝ} (hp : 0 ≤ p)
    (win : -(a.fit s).pilotLog + p ≤ -(b.fit s).pilotLog + q) :
    (1 - ε)*(a.fit s).kl ≤ (1 + ε)*(b.fit s).kl + q +
      4*(2 + Real.log n)*(s-1)^2/ε := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast a.pos
  have hB : 2 ≤ 2 + Real.log n := by linarith [Real.log_nonneg hn]
  have h := oracle_bound (a.fit s) (b.fit s) hB he (pilot_bound s) hp
    ((score_iff 0 0 0 _ _ 0 p q).mpr win)
  rwa [sq_abs] at h

/-- The count and the price per observation can depend on the sample. -/
structure Candidate (n : ℕ) where
  k : ℕ
  bins : Occupied n k
  price : ℝ

abbrev Rule (n : ℕ) := (Fin n → ℝ) → Candidate n

def loss (a : Rule n) (X : Fin n → ℝ) := ((a X).bins.fit (slope (sampleMean X))).kl

def score (a : Rule n) (X : Fin n → ℝ) :=
  -((a X).bins.fit (slope (sampleMean X))).pilotLog + (a X).price

/-- Mean forward KL for any sample-dependent occupied winner and comparator.
The pilot uses the same observations as both fits. -/
theorem iid_oracle (hn : 0 < n) (a b : Rule n) {ε : ℝ} (he : 0 < ε)
    (ha : Integrable (loss a) (iid n)) (hb : Integrable (loss b) (iid n))
    (hq : Integrable (fun X => (b X).price) (iid n))
    (hp : ∀ᵐ X ∂iid n, 0 ≤ (a X).price) (win : ∀ᵐ X ∂iid n, score a X ≤ score b X) :
    (1 - ε)*(∫ X, loss a X ∂iid n) ≤
      (1 + ε)*(∫ X, loss b X ∂iid n) + (∫ X, (b X).price ∂iid n)
      + 44*(2 + Real.log n)/(ε*n) := by
  let C := 4*(2 + Real.log n)/ε
  let U := fun X : Fin n → ℝ => (slope (sampleMean X) - 1)^2
  have hU : Integrable U (iid n) := by
    apply ((mean_square hn).1.const_mul 144).mono' (by unfold U slope sampleMean; fun_prop)
    filter_upwards with X
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact slope_sq _
  have hr : Integrable (fun X => (b X).price + C * U X) (iid n) :=
    hq.add (hU.const_mul C)
  have h : ∀ᵐ X ∂iid n, (1-ε)*loss a X ≤ (1+ε)*loss b X + ((b X).price + C*U X) := by
    filter_upwards [hp, win] with X hx hw
    have ht := occupied_oracle (a X).bins (b X).bins (slope (sampleMean X))
      (q := (b X).price) he hx hw
    unfold loss C U
    linarith [div_mul_eq_mul_div (4 * (2 + Real.log n)) ε ((slope (sampleMean X) - 1)^2)]
  have bound := mean_bound ha hb hr h
  rw [integral_add hq (hU.const_mul C), integral_const_mul, ← add_assoc] at bound
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hC : 0 ≤ C := by
    have := Real.log_nonneg h1
    unfold C
    positivity
  refine bound.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (iid_slope_mse hn) hC).trans ?_
  unfold C
  exact le_of_eq (by ring)

/-- Right-closed empirical bin count. -/
def binCount (X : Fin n → ℝ) (l r : ℝ) : ℕ :=
  ∑ t, if X t ∈ Ioc l r then 1 else 0

/-- Each observation is counted exactly once, including observations on cuts. -/
theorem count_total (X : Fin n → ℝ) (inside : ∀ t, X t ∈ Ioc (0:ℝ) 1)
    (l r : Fin k → ℝ) (cover : ∀ x ∈ Ioc (0:ℝ) 1, ∃! i, x ∈ Ioc (l i) (r i)) :
    ∑ i, binCount X (l i) (r i) = n := by
  unfold binCount
  rw [Finset.sum_comm]
  have one (t : Fin n) : (∑ i, if X t ∈ Ioc (l i) (r i) then 1 else 0 : ℕ) = 1 := by
    obtain ⟨i, hi, hu⟩ := cover _ (inside t)
    rw [Finset.sum_eq_single i, ite_eq_left hi]
    · exact fun j _ hji => ite_eq_right (fun h => hji (hu j h))
    · simp
  simp_rw [one]
  simp

/-- The right endpoint observation witnesses occupancy of each nonfinal
bin. For the last bin use the largest observation. -/
def fromSample (hn : 0 < n) (X : Fin n → ℝ) (inside : ∀ t, X t ∈ Ioc (0:ℝ) 1)
    (l r : Fin k → ℝ) (lo : ∀ i, 0 ≤ l i) (hi : ∀ i, r i ≤ 1)
    (hw : ∀ i, 1 / (n : ℝ) ≤ r i - l i)
    (cover : ∀ x ∈ Ioc (0:ℝ) 1, ∃! i, x ∈ Ioc (l i) (r i))
    (witness : ∀ i, ∃ t, X t ∈ Ioc (l i) (r i)) : Occupied n k where
  left := l
  right := r
  count := fun i => binCount X (l i) (r i)
  pos := hn
  nonempty := by
    intro i
    obtain ⟨t, ht⟩ := witness i
    unfold binCount
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨t, Finset.mem_univ _, by simp [ht]⟩
  total := count_total X inside l r cover
  lo := lo
  hi := hi
  width := hw
  cover := cover

end OracleCount.HistogramAIC.LikelihoodPilot
