module

public import Count.BufferTubes

/-! Concatenating short increments to approximate a linear path. -/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount

private lemma step_index {K : ℕ} (hk : 0 < K) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ i < K, (i:ℝ)/K ≤ s ∧ s ≤ ((i:ℝ)+1)/K := by
  have hk' : 0 < (K:ℝ) := by positivity
  let i := min ⌊s*K⌋₊ (K-1)
  refine ⟨i, by unfold i; omega, (div_le_iff₀ hk').mpr ?_, (le_div_iff₀ hk').mpr ?_⟩
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg hs.1 hk'.le))
  · unfold i
    rcases le_total ⌊s*K⌋₊ (K-1) with h|h
    · rw [min_eq_left h]
      exact (Nat.lt_floor_add_one (s*K)).le
    · rw [min_eq_right h, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
      exact mul_le_of_le_one_left hk'.le hs.2

/-- Endpoints keep the accumulated error small, and the oscillation on
each closed step controls the path between them. -/
theorem linearTube_steps {Z : ℝ → ℝ} {a b y δ : ℝ} {K : ℕ}
    (hk : 0 < K) (hb : 0 < b) (hδ : 0 < δ) (hy : |y|/(K:ℝ) ≤ δ/4)
    (h : ∀ i : Fin K, let t := a + (b/K)*i.val
      |Z (t+b/K) - Z t - y/K| ≤ δ/(4*K) ∧ ∀ u ∈ Icc t (t+b/K), |Z u - Z t| ≤ δ/4) :
    LinearTube Z a b y δ := by
  let t (i : ℕ) := a + (b/K)*i
  have hk' : 0 < (K:ℝ) := by positivity
  have hp (i : ℕ) (hi : i ≤ K) :
      |Z (t i) - Z a - (i:ℝ)/K*y| ≤ i * (δ/(4*K)) := by
    induction i with
    | zero => simp [t]
    | succ i ih =>
      have he : t (i+1) = t i + b/K := by simp [t, mul_add, add_assoc]
      have hf : Z (t (i+1)) - Z a - ((i+1:ℕ):ℝ)/K*y =
          (Z (t i) - Z a - (i:ℝ)/K*y) + (Z (t i + b/K) - Z (t i) - y/K) := by
        rw [he, Nat.cast_succ]
        ring
      rw [hf, Nat.cast_succ, add_mul, one_mul]
      exact (abs_add_le _ _).trans (add_le_add (ih (by omega)) (h ⟨i,hi⟩).1)
  intro s hs
  obtain ⟨i,hi,hlo,hup⟩ := step_index hk hs
  have hu : a+b*s ∈ Icc (t i) (t i+b/K) := by
    unfold t
    constructor
    · rw [show b/K*i = b*((i:ℝ)/K) by ring]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hlo hb.le) a
    · rw [show a+b/K*i+b/K = a + b*(((i:ℝ)+1)/K) by ring]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hup hb.le) a
  have hz : |Z (a+b*s) - Z (t i)| ≤ δ/4 := (h ⟨i,hi⟩).2 _ hu
  have hstart : |Z (t i) - Z a - (i:ℝ)/K*y| ≤ δ/4 := by
    refine (hp i hi.le).trans ?_
    calc
      _ ≤ (K:ℝ) * (δ/(4*K)) := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hi.le) (by positivity)
      _ = _ := by field_simp
  have hlinear : |(s - (i:ℝ)/K)*y| ≤ δ/4 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hlo)]
    rw [add_div] at hup
    apply le_trans _ hy
    rw [div_eq_inv_mul (|y|)]
    rw [one_div, add_comm] at hup
    exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hup) (abs_nonneg _)
  rw [abs_le] at hz hstart hlinear ⊢
  constructor <;> linarith only [hz, hstart, hlinear, hδ]

/-- Take K = k² steps and confidence parameter x = k. The allowed
standardized endpoint error then scales as 1/k. -/
theorem tube_steps_params {b δ M c : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hM : 0 < M) (hc : 0 < c) :
    ∃ (K : ℕ) (u x : ℝ), 0 < K ∧ 0 < u ∧ u ≤ 1 ∧ 1 ≤ x ∧
      M/(K:ℝ) ≤ δ/4 ∧ u*√(b/K) ≤ δ/(4*K) ∧
      2*exp (-x) ≤ c*u/2 ∧ √(2*(b/K)*x) ≤ δ/8 := by
  let z := δ / (4 * √b)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (max z (max (4*M/δ)
    (max (16/(c*z)) (128*b/δ^2)))))
  simp only [max_lt_iff] at hk
  obtain ⟨h1, h2, h3, h4, h5⟩ := hk
  have hk0 : 0 < (k:ℝ) := lt_trans (by positivity) h3
  have hk' : 0 < k := by exact_mod_cast hk0
  refine ⟨k^2, z/k, k, by positivity, by positivity, (div_le_one hk0).mpr h2.le,
    h1.le, ?_, ?_, ?_, ?_⟩
  · rw [Nat.cast_pow, div_le_div_iff₀ (by positivity : 0 < (k:ℝ)^2) (by norm_num : (0:ℝ) < 4)]
    have h3' := (div_lt_iff₀ hδ).mp h3
    have hk2 : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith only [h1]
    linarith only [h3', mul_le_mul_of_nonneg_left hk2 hδ.le]
  · rw [Nat.cast_pow, sqrt_div hb.le, sqrt_sq hk0.le]
    unfold z
    exact le_of_eq (by field_simp)
  · have hexp : ((k:ℝ)/2)^2 ≤ exp (k:ℝ) := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)/2)
        (show (k:ℝ)/2 ≤ exp ((k:ℝ)/2) by linarith only [add_one_le_exp ((k:ℝ)/2)]) 2
      rwa [sq (exp _), ← exp_add, add_halves] at h
    have h4' := (div_lt_iff₀ (by positivity : 0 < c*z)).mp h4
    rw [exp_neg]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ c*z),
      mul_lt_mul_of_pos_right h4' hk0]
  · rw [Nat.cast_pow, sqrt_le_left (by positivity : 0 ≤ δ/8)]
    have h5' := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp h5
    field_simp
    linarith only [h5']

end OracleCount
