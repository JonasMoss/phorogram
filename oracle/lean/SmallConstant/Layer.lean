module

public import SmallConstant.Walk
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic

/-! # All levels of a step function

A step function s earns Σ s_(k+1) √δ g_k and pays q for its square and l for its variation. It is
cut into its levels. On the level v the sequence 1{v < s_k} earns the steps √δ g_k - 2qvδ, so
`earn_le` applies with the drift μ = 2qv. The integral over v is ∫ v/(exp(av)-1) dv = π²/(6a²). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.SmallConstant
open SharpRisk SharpCount.Mesh

/-! ### Integrals over the level -/

/-- 1 if v < a. -/
def ind (a v : ℝ) : ℝ := if v < a then 1 else 0

theorem ind_int (a u B : ℝ) (F : ℝ → ℝ) (hF : Continuous F) :
    IntervalIntegrable (fun v => F v * ind a v) volume u B := by
  have h : (fun v => F v * ind a v) = (Iio a).indicator F := by
    ext v; simp only [ind, indicator, mem_Iio]; split_ifs <;> simp
  rw [h, intervalIntegrable_iff]
  exact ((hF.intervalIntegrable u B).def').indicator measurableSet_Iio

theorem ind_eval {a B : ℝ} (hB : 0 ≤ B) (ha : a ≤ B) (F : ℝ → ℝ) (hF : Continuous F) :
    ∫ v in (0:ℝ)..B, F v * ind a v = ∫ v in (0:ℝ)..max a 0, F v := by
  have h0 : 0 ≤ max a 0 := le_max_right _ _
  have hm : max a 0 ≤ B := max_le ha hB
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := max a 0)
    (ind_int a _ _ F hF) (ind_int a _ _ F hF)]
  have e1 : ∫ v in (0:ℝ)..max a 0, F v * ind a v = ∫ v in (0:ℝ)..max a 0, F v := by
    refine intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ v : ℝ, v ≠ max a 0 := by simp [ae_iff]
    filter_upwards [this] with v hv hm
    rw [uIoc_of_le h0] at hm
    have h1 : v < max a 0 := lt_of_le_of_ne hm.2 hv
    have h2 : v < a := (lt_max_iff.1 h1).resolve_right (not_lt.2 hm.1.le)
    rw [ind, ite_eq_left h2, mul_one]
  have e2 : ∫ v in (max a 0)..B, F v * ind a v = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun v hv => ?_]
    · simp
    · rw [uIcc_of_le hm] at hv
      have h2 : ¬ v < a := not_lt.2 ((le_max_left _ _).trans hv.1)
      simp only [ind, ite_eq_right h2, mul_zero]
  rw [e1, e2, add_zero]

theorem ind_abs_eq (a b v : ℝ) : |ind a v - ind b v| = ind (max a b) v - ind (min a b) v := by
  unfold ind
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
    split_ifs <;> first | (exfalso; linarith) | norm_num
  · rw [max_eq_left h, min_eq_right h]
    split_ifs <;> first | (exfalso; linarith) | norm_num

theorem pos_part (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem pos_sq (a : ℝ) : (max a 0)^2 + (max (-a) 0)^2 = a^2 := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem pos_abs (a b : ℝ) :
    (max (max a b) 0 - max (min a b) 0) + (max (max (-a) (-b)) 0 - max (min (-a) (-b)) 0) =
      |a - b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, max_eq_left (neg_le_neg h), min_eq_right (neg_le_neg h),
      abs_of_nonpos (by linarith)]
    linarith [pos_part a, pos_part b]
  · rw [max_eq_left h, min_eq_right h, max_eq_right (neg_le_neg h), min_eq_left (neg_le_neg h),
      abs_of_nonneg (by linarith)]
    linarith [pos_part a, pos_part b]

/-- What one side of s earns on the level v. -/
def side (δ q l : ℝ) (g s : ℕ → ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, ind (s (k+1)) v * drop δ (2*q*v) g k -
    l * (∑ k ∈ Finset.range m, |ind (s (k+1)) v - ind (s k) v| + ind (s m) v)

/-- The integral of one side over the levels. -/
theorem side_integral (δ q l : ℝ) (g s : ℕ → ℝ) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ k ≤ m, s k ≤ B) :
    IntervalIntegrable (side δ q l g s m) volume 0 B ∧
    ∫ v in (0:ℝ)..B, side δ q l g s m v =
      ∑ k ∈ Finset.range m, (√δ * g k * max (s (k+1)) 0 - q*δ * (max (s (k+1)) 0)^2) -
        l * (∑ k ∈ Finset.range m, (max (max (s (k+1)) (s k)) 0 - max (min (s (k+1)) (s k)) 0) +
          max (s m) 0) := by
  have c1 : Continuous fun _ : ℝ => (1:ℝ) := continuous_const
  have one (a : ℝ) : (fun v => ind a v) = fun v => (fun _ => (1:ℝ)) v * ind a v := by ext; simp
  have i1 (a : ℝ) : IntervalIntegrable (fun v => ind a v) volume 0 B := by
    rw [one]; exact ind_int a 0 B _ c1
  have v1 {a : ℝ} (ha : a ≤ B) : ∫ v in (0:ℝ)..B, ind a v = max a 0 := by
    have := ind_eval hB ha _ c1
    simpa using this
  have iA (k : ℕ) : IntervalIntegrable (fun v => ind (s (k+1)) v * drop δ (2*q*v) g k) volume 0 B
      := by
    have := ind_int (s (k+1)) 0 B (fun v => √δ * g k - 2*q*v*δ) (by fun_prop)
    simpa only [drop, mul_comm] using this
  have vA (k : ℕ) (hk : k < m) : ∫ v in (0:ℝ)..B, ind (s (k+1)) v * drop δ (2*q*v) g k =
      √δ * g k * max (s (k+1)) 0 - q*δ * (max (s (k+1)) 0)^2 := by
    have h := ind_eval hB (hs (k+1) hk) (fun v => √δ * g k - 2*q*δ*v) (by fun_prop)
    have h2 : ∫ v in (0:ℝ)..max (s (k+1)) 0, (√δ * g k - 2*q*δ*v) =
        √δ * g k * max (s (k+1)) 0 - q*δ * (max (s (k+1)) 0)^2 := by
      rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul (2*q*δ) fun v : ℝ => v, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← h2, ← h]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [drop]; ring
  have iV (k : ℕ) : IntervalIntegrable (fun v => |ind (s (k+1)) v - ind (s k) v|) volume 0 B := by
    simp only [ind_abs_eq]; exact (i1 _).sub (i1 _)
  have vV (k : ℕ) (hk : k < m) : ∫ v in (0:ℝ)..B, |ind (s (k+1)) v - ind (s k) v| =
      max (max (s (k+1)) (s k)) 0 - max (min (s (k+1)) (s k)) 0 := by
    simp only [ind_abs_eq]
    rw [intervalIntegral.integral_sub (i1 _) (i1 _), v1 (max_le (hs _ hk) (hs _ hk.le)),
      v1 ((min_le_left _ _).trans (hs _ hk))]
  have sA := IntervalIntegrable.sum (Finset.range m) fun k _ => iA k
  have sV := IntervalIntegrable.sum (Finset.range m) fun k _ => iV k
  have eA : (∑ k ∈ Finset.range m, fun v => ind (s (k+1)) v * drop δ (2*q*v) g k) =
      fun v => ∑ k ∈ Finset.range m, ind (s (k+1)) v * drop δ (2*q*v) g k := by ext; simp
  have eV : (∑ k ∈ Finset.range m, fun v => |ind (s (k+1)) v - ind (s k) v|) =
      fun v => ∑ k ∈ Finset.range m, |ind (s (k+1)) v - ind (s k) v| := by ext; simp
  rw [eA] at sA
  rw [eV] at sV
  refine ⟨sA.sub ((sV.add (i1 _)).const_mul l), ?_⟩
  unfold side
  rw [intervalIntegral.integral_sub sA ((sV.add (i1 _)).const_mul l),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add sV (i1 _),
    intervalIntegral.integral_finsetSum fun k _ => iA k,
    intervalIntegral.integral_finsetSum fun k _ => iV k, v1 (hs m le_rfl),
    Finset.sum_congr rfl fun k hk => vA k (Finset.mem_range.1 hk),
    Finset.sum_congr rfl fun k hk => vV k (Finset.mem_range.1 hk)]

end OracleCount.SmallConstant
