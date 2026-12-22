module

public import Count.Realize

/-! Positive-part identity for a shifted sign rule on a finite configuration.
The derivative used at a jump is the left derivative, including at zero. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

def jumpRem (ε b x : ℝ) : ℝ :=
  max (x+ε-b) 0 - max (x-b) 0 - ε * (if b < x then 1 else 0)

variable {τ : Finset ℝ} {v : ℝ → ℝ} {t : ℕ → ℝ} {n : ℕ} {ε : ℝ}

/-- Measure the time that a line with slope -1/ε spends above b. -/
private theorem sign_drift {s r x b : ℝ} {H : ℝ → ℝ} (he : 0 < ε) (hs : s < r)
    (h : ∀ y ∈ Ioo s r, H y = if b < x - (y-s)/ε then 1 else 0) :
    IntervalIntegrable H volume s r ∧
    max (x - (r-s)/ε - b) 0 - max (x-b) 0 =
      (-(1/ε)) * (∫ y in s..r, H y) := by
  let c := s + ε * (x-b)
  let f := (Iio c).indicator (fun _ => (1:ℝ))
  have heq : EqOn H f (Ioo s r) := by
    intro y hy
    have iff' : b < x - (y-s)/ε ↔ y < c := by
      rw [lt_sub_comm, div_lt_iff₀ he]
      unfold c
      constructor <;> intro h' <;> linarith
    rw [h y hy]
    simp [f,indicator,iff']
  have hf : IntervalIntegrable f volume s r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le]
    exact (integrableOn_const (by finiteness)).indicator measurableSet_Iio
  have hu : EqOn H f (uIoo s r) := by rwa [uIoo_of_le hs.le]
  refine ⟨hf.congr_uIoo hu.symm, ?_⟩
  rw [intervalIntegral.integral_congr_uIoo hu, intervalIntegral.integral_of_le hs.le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  unfold f
  rw [setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, setIntegral_const,
    smul_eq_mul, mul_one, Real.volume_real_Ioo]
  by_cases hc : r ≤ c
  · have h₁ : (r-s)/ε ≤ x-b := by
      rw [div_le_iff₀ he]
      unfold c at hc
      linarith
    have h₂ : 0 ≤ x-b := le_trans (div_nonneg (sub_nonneg.mpr hs.le) he.le) h₁
    rw [min_eq_left hc, max_eq_left (sub_nonneg.mpr hs.le), max_eq_left h₂,
        max_eq_left (show 0 ≤ x - (r-s)/ε - b by linarith)]
    ring
  · have h₁ : x-b ≤ (r-s)/ε := by
      rw [le_div_iff₀ he]
      unfold c at hc
      linarith
    rw [min_eq_right (le_of_not_ge hc), max_eq_right (show x - (r-s)/ε - b ≤ 0 by linarith)]
    unfold c
    rw [add_sub_cancel_left]
    by_cases h₂ : 0 ≤ x-b
    · rw [max_eq_left h₂, max_eq_left (mul_nonneg he.le h₂)]
      field_simp
      ring
    · have h₃ := le_of_not_ge h₂
      rw [max_eq_right h₃, max_eq_right (mul_nonpos_of_nonneg_of_nonpos he.le h₃)]
      ring

/-- The only signed correction is the change in positive part due to
updating the step approximation after the drift. -/
theorem jumpRem_identity (b : ℝ) (he : 0 < ε) (h : Cuts τ v n t) :
    max (preState ε τ 1 - v 1 - b) 0 - max (preState ε τ 0 - v 0 - b) 0 =
      realization ε τ (fun x => if b < preState ε τ x - v x then 1 else 0) +
      (∑ x ∈ τ, jumpRem ε b (preState ε τ x - v x)) +
      ∑ i ∈ Finset.range n, (max (preState ε τ (t (i+1)) - v (t (i+1)) - b) 0 -
        max (preState ε τ (t (i+1)) - v (t i) - b) 0) := by
  let Z := preState ε τ
  let x (s : ℝ) := Z s - v s
  let H (s : ℝ) := if b < x s then (1:ℝ) else 0
  let R (s : ℝ) := jumpRem ε b (x s)
  let P (i : ℕ) := max (x (t i) - b) 0
  let Q (i : ℕ) := max (Z (t (i+1)) - v (t i) - b) 0
  let y (i : ℕ) := x (t i) + (if t i ∈ τ then ε else 0)
  have line (i : ℕ) (hi : i < n) :
      IntervalIntegrable H volume (t i) (t (i+1)) ∧
      Q i - max (y i - b) 0 = (-(1/ε)) * (∫ s in t i..t (i+1), H s) := by
    have eq (s : ℝ) (hs : s ∈ Ioc (t i) (t (i+1))) :
        Z s - v (t i) = y i - (s - t i)/ε := by
      unfold Z y x
      rw [h.pre ε hi hs]
      unfold Z
      ring
    unfold Q
    rw [eq _ ⟨h.inc hi,le_rfl⟩]
    apply sign_drift he (h.inc hi)
    intro s hs
    unfold H x
    rw [h.flat i hi s (Ioo_subset_Ico_self hs), eq _ (Ioo_subset_Ioc_self hs)]
  have hI : IntervalIntegrable H volume 0 1 := by
    have p (i : ℕ) (hi : i ≤ n) : IntervalIntegrable H volume (t 0) (t i) := by
      induction i with
      | zero => simp
      | succ i ih => exact (ih (by omega)).trans (line i hi).1
    simpa [h.start,h.finish] using p n le_rfl
  let A (i : ℕ) := P (i+1) - P i - (P (i+1) - Q i) - (if t i ∈ τ then R (t i) else 0)
  have hA (i : ℕ) (hi : i < n) :
      A i = (if t i ∈ τ then ε * H (t i) else 0) +
        (-(1/ε)) * (∫ s in t i..t (i+1), H s) := by
    rw [← (line i hi).2]
    by_cases hτ : t i ∈ τ <;> simp only [A, P, R, H, jumpRem, y, hτ, ite_true, ite_false, add_zero] <;> ring
  have hsum := h.mixed_sum (fun s => ε * H s) H (-(1/ε)) hI hA
  unfold A at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_sub,
    h.jump_sum, ← Finset.mul_sum] at hsum
  have ep : P n = max (x 1 - b) 0 := by simp [P,h.finish]
  have es : P 0 = max (x 0 - b) 0 := by simp [P,h.start]
  rw [ep,es] at hsum
  change max (x 1 - b) 0 - max (x 0 - b) 0 = realization ε τ H + (∑ s ∈ τ, R s) +
    ∑ i ∈ Finset.range n, (P (i+1) - Q i)
  rw [realization]
  simp only [div_eq_mul_inv] at hsum ⊢
  linarith only [hsum]

private theorem max_displace (x y : ℝ) :
    max (x - y) 0 ≤ max x 0 + |y| := by
  apply max_le
  · linarith only [le_max_left x (0:ℝ), neg_le_abs y]
  · exact add_nonneg (le_max_right _ _) (abs_nonneg _)

/-- The sum of jump remainders pays for the terminal positive part
after deducting the compensated sum, endpoint errors and variation. -/
theorem jumpRem_lower (b : ℝ) (he : 0 < ε) (hτ : ∀ x ∈ τ, x ∈ Ico (0:ℝ) 1)
    (h : Cuts τ v n t) :
    max (preState ε τ 1) 0 -
      realization ε τ (fun x => if b < preState ε τ x - v x then 1 else 0) -
      |v 0| - |v 1| - 2 * |b| - (∑ i ∈ Finset.range n, |v (t i) - v (t (i+1))|) ≤
      ∑ x ∈ τ, jumpRem ε b (preState ε τ x - v x) := by
  have hstart : max (preState ε τ 0 - v 0 - b) 0 ≤ |v 0| + |b| := by
    rw [preState_zero hτ]
    exact max_le (by linarith [neg_le_abs (v 0), neg_le_abs b]) (by positivity)
  have hend : max (preState ε τ 1) 0 ≤
      max (preState ε τ 1 - v 1 - b) 0 + (|v 1| + |b|) := by
    have h1 := max_displace (preState ε τ 1 - v 1 - b) (-(v 1 + b))
    rw [abs_neg, show preState ε τ 1 - v 1 - b - -(v 1 + b) = preState ε τ 1 by ring] at h1
    exact h1.trans (add_le_add_right (abs_add_le (v 1) b) _)
  have hv : (∑ i ∈ Finset.range n, (max (preState ε τ (t (i+1)) - v (t (i+1)) - b) 0 -
        max (preState ε τ (t (i+1)) - v (t i) - b) 0)) ≤
      ∑ i ∈ Finset.range n, |v (t i) - v (t (i+1))| := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := max_displace (preState ε τ (t (i+1)) - v (t i) - b)
      (v (t (i+1)) - v (t i))
    rw [abs_sub_comm, show preState ε τ (t (i+1)) - v (t i) - b - (v (t (i+1)) - v (t i)) =
        preState ε τ (t (i+1)) - v (t (i+1)) - b by ring] at h1
    linarith only [h1]
  linarith only [jumpRem_identity b he h, hstart, hend, hv]

/-- Outside a strict crossing of the two margins, a jump remainder is at
most 2θε and can only occur near the target. -/
theorem jumpRem_upper {ε θ β z u v : ℝ} (he : 0 < ε) (ht : 0 < θ)
    (ht' : θ ≤ 1/4) (hb : β ≤ θ/4) (hv : |u-v| ≤ θ*ε/4) :
    jumpRem ε (-θ*ε) (z-v) ≤ (if |z-u| ≤ 2*ε then 2*θ*ε else 0) +
      (if z-u < -β*ε ∧ β*ε < z+ε-u then ε else 0) := by
  have hβε := mul_le_mul_of_nonneg_right hb he.le
  have hθε := mul_le_mul_of_nonneg_right ht' he.le
  have hpos := mul_pos ht he
  obtain ⟨hlo,hhi⟩ := abs_le.mp hv
  have hn : 0 ≤ (if |z-u| ≤ 2*ε then 2*θ*ε else 0) := by split <;> positivity
  have hp : 0 ≤ (if z-u < -β*ε ∧ β*ε < z+ε-u then ε else 0) := by split <;> positivity
  unfold jumpRem
  by_cases ha : -θ*ε < z-v
  · rw [ite_eq_left ha, max_eq_left (show 0 ≤ z-v+ε - -θ*ε by linarith),
      max_eq_left (sub_nonneg.mpr ha.le)]
    linarith only [hn,hp]
  rw [ite_eq_right ha, max_eq_right (sub_nonpos.mpr (le_of_not_gt ha))]
  by_cases h0 : z-v+ε - -θ*ε ≤ 0
  · rw [max_eq_right h0]
    linarith only [hn,hp]
  rw [max_eq_left (le_of_not_ge h0)]
  have hs : |z-u| ≤ 2*ε := abs_le.mpr (by constructor <;> linarith)
  rw [ite_eq_left hs]
  have hpre : z-u < -β*ε := by linarith
  by_cases hpost : β*ε < z+ε-u
  · rw [ite_eq_left (And.intro hpre hpost)]
    linarith
  linarith only [hpost,hβε,hhi,hlo,hpos,hp]

end OracleCount
