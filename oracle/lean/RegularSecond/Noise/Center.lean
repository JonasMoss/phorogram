module

public import RegularSecond.Maxima.Main
public import RegularSecond.Maxima.Scale

/-! # Removing the average from a finite family of forms

Terms of the covariance that involve one member only disappear. If the covariances are nearly
constant off the diagonal, they become nearly 0. -/

open MeasureTheory Set Filter Real Matrix
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {κ : Type*} [Fintype κ] {I : Finset ℕ} {A : ℕ → Matrix κ κ ℝ} {b : ℕ → κ → ℝ}

/-- The form of member m minus the average form. -/
def cenA (I : Finset ℕ) (A : ℕ → Matrix κ κ ℝ) (m : ℕ) : Matrix κ κ ℝ :=
  A m - (I.card : ℝ)⁻¹ • ∑ k ∈ I, A k
def cenB (I : Finset ℕ) (b : ℕ → κ → ℝ) (m : ℕ) : κ → ℝ := b m - (I.card : ℝ)⁻¹ • ∑ k ∈ I, b k

theorem gForm_sub (A A' : Matrix κ κ ℝ) (b b' w : κ → ℝ) :
    gForm (A - A') (b - b') w = gForm A b w - gForm A' b' w := by
  simp only [Maxima.gForm_eq, sub_mulVec, dotProduct_sub, sub_dotProduct, trace_sub]; ring

theorem gForm_sum (I : Finset ℕ) (A : ℕ → Matrix κ κ ℝ) (b : ℕ → κ → ℝ) (w : κ → ℝ) :
    gForm (∑ k ∈ I, A k) (∑ k ∈ I, b k) w = ∑ k ∈ I, gForm (A k) (b k) w := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [gForm]
  | insert i s hi h => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      Maxima.gForm_add, h]

theorem gForm_cen (I : Finset ℕ) (A : ℕ → Matrix κ κ ℝ) (b : ℕ → κ → ℝ) (m : ℕ) (w : κ → ℝ) :
    gForm (cenA I A m) (cenB I b m) w =
      gForm (A m) (b m) w - (∑ k ∈ I, gForm (A k) (b k) w) / I.card := by
  rw [cenA, cenB, gForm_sub, Maxima.gForm_smul, gForm_sum, div_eq_inv_mul]

theorem gCov_comm (A A' : Matrix κ κ ℝ) (b b' : κ → ℝ) : gCov A b A' b' = gCov A' b' A b := by
  simp only [gCov, mul_comm]

theorem gCov_sub_left (A A' B : Matrix κ κ ℝ) (b b' c : κ → ℝ) :
    gCov (A - A') (b - b') B c = gCov A b B c - gCov A' b' B c := by
  simp only [gCov, Matrix.sub_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring

theorem gCov_smul_left (t : ℝ) (A B : Matrix κ κ ℝ) (b c : κ → ℝ) :
    gCov (t • A) (t • b) B c = t * gCov A b B c := by
  simp only [gCov, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem gCov_sum_left (I : Finset ℕ) (A : ℕ → Matrix κ κ ℝ) (b : ℕ → κ → ℝ) (B : Matrix κ κ ℝ)
    (c : κ → ℝ) : gCov (∑ k ∈ I, A k) (∑ k ∈ I, b k) B c = ∑ k ∈ I, gCov (A k) (b k) B c := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [gCov]
  | insert i s hi h =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, ← h]
    simp only [gCov, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

/-- Covariances after removing averages. -/
theorem gCov_cen (I : Finset ℕ) (A : ℕ → Matrix κ κ ℝ) (b : ℕ → κ → ℝ) (m m' : ℕ) :
    gCov (cenA I A m) (cenB I b m) (cenA I A m') (cenB I b m') =
      gCov (A m) (b m) (A m') (b m') - (I.card:ℝ)⁻¹ * ∑ k ∈ I, gCov (A m) (b m) (A k) (b k)
      - (I.card:ℝ)⁻¹ * ∑ k ∈ I, (gCov (A k) (b k) (A m') (b m')
        - (I.card:ℝ)⁻¹ * ∑ k' ∈ I, gCov (A k) (b k) (A k') (b k')) := by
  have h (B : Matrix κ κ ℝ) (c : κ → ℝ) : gCov B c (cenA I A m') (cenB I b m') =
      gCov B c (A m') (b m') - (I.card:ℝ)⁻¹ * ∑ k ∈ I, gCov B c (A k) (b k) := by
    rw [gCov_comm, cenA, cenB, gCov_sub_left, gCov_smul_left, gCov_sum_left, gCov_comm]
    rw [Finset.sum_congr rfl fun k _ => gCov_comm (A k) B (b k) c]
  conv_lhs => rw [cenA, cenB]
  rw [gCov_sub_left, gCov_smul_left, gCov_sum_left, h]
  simp only [h]

theorem opBound_smul_add {A A' : Matrix κ κ ℝ} {q q' : ℝ} (h : OpBound A q) (h' : OpBound A' q') :
    OpBound (A + A') (q + q') := by
  refine (Maxima.opBound_iff _ _).2 ⟨add_nonneg h.1 h'.1, fun w => ?_⟩
  rw [← Maxima.nrm_sq, ← Maxima.nrm_sq, ← mul_pow, add_mulVec]
  refine pow_le_pow_left₀ (Maxima.nrm_nonneg _) ((Maxima.nrm_add _ _).trans ?_) 2
  linarith [Maxima.nrm_mulVec h w, Maxima.nrm_mulVec h' w]

theorem opBound_sum {I : Finset ℕ} {q : ℝ} (h : ∀ k ∈ I, OpBound (A k) q) :
    OpBound (∑ k ∈ I, A k) (I.card * q) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [OpBound]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have := opBound_smul_add (h i (Finset.mem_insert_self _ _))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    convert this using 1; push_cast; ring

theorem opBound_cen {q : ℝ} (h : ∀ k ∈ I, OpBound (A k) q) {m : ℕ} (hm : m ∈ I) :
    OpBound (cenA I A m) (2 * q) := by
  have hc : (0:ℝ) < I.card := by exact_mod_cast Finset.card_pos.mpr ⟨m, hm⟩
  have := opBound_smul_add (h m hm) (Maxima.opBound_smul (opBound_sum h) (-(I.card:ℝ)⁻¹))
  convert this using 1
  · rw [cenA, neg_smul, sub_eq_add_neg]
  · rw [abs_neg, abs_of_pos (inv_pos.mpr hc)]; field_simp; ring

omit [Fintype κ] in
theorem cenA_symm (h : ∀ k ∈ I, (A k).IsSymm) {m : ℕ} (hm : m ∈ I) : (cenA I A m).IsSymm := by
  rw [Matrix.IsSymm, cenA, transpose_sub, transpose_smul, transpose_sum, h m hm,
    Finset.sum_congr rfl fun k hk => h k hk]

/-- Averages of a function close to o except at few points. -/
theorem avg_close {I : Finset ℕ} {g : ℕ → ℝ} {o ε B : ℝ} {T m : ℕ} (hI : I.Nonempty) (hε : 0 ≤ ε)
    (hB : 0 ≤ B) (h1 : ∀ k ∈ I, |g k - o| ≤ B)
    (h2 : ∀ k ∈ I, (T:ℝ) ≤ |(m:ℝ) - k| → |g k - o| ≤ ε) :
    |(I.card:ℝ)⁻¹ * ∑ k ∈ I, g k - o| ≤ ε + B * (2 * T) / I.card := by
  have hc : (0:ℝ) < I.card := by exact_mod_cast Finset.card_pos.mpr hI
  have e : (I.card:ℝ)⁻¹ * ∑ k ∈ I, g k - o = (I.card:ℝ)⁻¹ * ∑ k ∈ I, (g k - o) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.mpr hc)]
  have h3 : ∀ k ∈ I, |g k - o| ≤ ε + if k ∈ Finset.Ico (m + 1 - T) (m + T) then B else 0 := by
    intro k hk
    split_ifs with h
    · linarith [h1 k hk]
    · rw [add_zero]
      refine h2 k hk ?_
      by_contra hlt
      rw [not_le, abs_lt] at hlt
      refine h ?_
      have a1 : m < k + T := by exact_mod_cast (by linarith : (m:ℝ) < k + T)
      have a2 : k < m + T := by exact_mod_cast (by linarith : (k:ℝ) < m + T)
      rw [Finset.mem_Ico]; omega
  have h4 : ((I.filter fun k => k ∈ Finset.Ico (m + 1 - T) (m + T)).card : ℝ) ≤ 2 * T := by
    have h5 := Finset.card_le_card (show (I.filter fun k => k ∈ Finset.Ico (m + 1 - T) (m + T)) ⊆
      Finset.Ico (m + 1 - T) (m + T) from fun k hk => (Finset.mem_filter.mp hk).2)
    rw [Nat.card_Ico] at h5
    exact_mod_cast h5.trans (by omega)
  have h5 : |∑ k ∈ I, (g k - o)| ≤ I.card * ε + 2 * T * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h3).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    gcongr
  calc _ ≤ (I.card:ℝ)⁻¹ * (I.card * ε + 2 * T * B) := by gcongr
    _ = _ := by field_simp

/-- **Removing averages.** If the covariance is g plus terms in one index and g is close to o off
the diagonal, then the covariance of the centred forms is close to g - o. -/
theorem gCov_cen_close {g : ℕ → ℕ → ℝ} {α : ℕ → ℝ} {c o ε B : ℝ} {T : ℕ} (hI : I.Nonempty)
    (hg : ∀ m ∈ I, ∀ k ∈ I, gCov (A m) (b m) (A k) (b k) = g m k + (α m + α k - c))
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (h1 : ∀ m ∈ I, ∀ k ∈ I, |g m k - o| ≤ B)
    (h2 : ∀ m ∈ I, ∀ k ∈ I, (T:ℝ) ≤ |(m:ℝ) - k| → |g m k - o| ≤ ε) {m m' : ℕ}
    (hm : m ∈ I) (hm' : m' ∈ I) :
    |gCov (cenA I A m) (cenB I b m) (cenA I A m') (cenB I b m') - (g m m' - o)| ≤
      3 * (ε + B * (2 * T) / I.card) := by
  have hc : (I.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hI).ne'
  set N := (I.card:ℝ)
  set δ := ε + B * (2 * T) / N
  have a1 (m) (hm : m ∈ I) : |N⁻¹ * ∑ k ∈ I, g m k - o| ≤ δ :=
    avg_close hI hε hB (h1 m hm) (h2 m hm)
  have a2 : |N⁻¹ * ∑ k ∈ I, g k m' - o| ≤ δ :=
    avg_close hI hε hB (fun k hk => h1 k hk m' hm') fun k hk h => h2 k hk m' hm' (by rwa [abs_sub_comm])
  have a3 : |N⁻¹ * ∑ k ∈ I, (N⁻¹ * ∑ k' ∈ I, g k k') - o| ≤ δ := by
    have := avg_close (T := 0) (m := 0) (B := δ) (ε := δ) (o := o) hI
      ((abs_nonneg _).trans (a1 m hm)) ((abs_nonneg _).trans (a1 m hm)) (fun k hk => a1 k hk)
      fun k hk _ => a1 k hk
    simpa using this
  have s1 (m) (hm : m ∈ I) : N⁻¹ * ∑ k ∈ I, gCov (A m) (b m) (A k) (b k) =
      N⁻¹ * ∑ k ∈ I, g m k + α m + N⁻¹ * ∑ k ∈ I, α k - c := by
    rw [Finset.sum_congr rfl fun k hk => hg m hm k hk]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [show (I.card:ℝ) = N from rfl]
    field_simp; ring
  have s2 : N⁻¹ * ∑ k ∈ I, (gCov (A k) (b k) (A m') (b m') -
      N⁻¹ * ∑ k' ∈ I, gCov (A k) (b k) (A k') (b k')) =
      N⁻¹ * ∑ k ∈ I, g k m' - N⁻¹ * ∑ k ∈ I, (N⁻¹ * ∑ k' ∈ I, g k k') + α m' - N⁻¹ * ∑ k ∈ I, α k := by
    rw [Finset.sum_congr rfl fun k hk => by rw [s1 k hk, hg k hk m' hm']]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [show (I.card:ℝ) = N from rfl]
    field_simp; ring
  rw [gCov_cen, s1 m hm, s2, hg m hm m' hm']
  have b1 := abs_le.mp (a1 m hm)
  have b2 := abs_le.mp a2
  have b3 := abs_le.mp a3
  rw [abs_le]
  constructor <;> linarith

end OracleCount.RegularSecond.Noise
