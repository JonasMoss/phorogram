module

public import RegularSecond.Noise.Band
public import RegularSecond.Noise.Couple
public import RegularSecond.Noise.Proj
public import RegularSecond.Noise.GridForm
public import RegularSecond.Select.Split

/-! # The local form as one function of partial sums

`Phi` turns partial sums on the grid with M bins into the local form for m bins, m a divisor of M.
Applied to the sample it gives `form`, and applied to a normal vector it gives a `gForm`. -/

open MeasureTheory Set Filter Real Matrix
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {K n m M r : ℕ} {a : ℕ → ℝ} {v : ℝ}

/-- Increments over blocks of r cells. -/
def inc (H : ℕ → ℝ) (r j : ℕ) : ℝ := H ((j + 1) * r) - H (j * r)

def linPart (f : ℝ → ℝ) (n m : ℕ) (x : ℕ → ℝ) : ℝ := m / n * ∑ j ∈ Finset.range m, pr f m j * x j

def Phi (K : ℕ) (a : ℕ → ℝ) (v : ℝ) (f : ℝ → ℝ) (n M m : ℕ) (H : ℕ → ℝ) : ℝ :=
  bandForm K a n m (inc H (M / m)) - bandMean K a f n m +
    v * (linPart f n m (inc H (M / m)) - linPart f n M (inc H 1))

theorem sum_block (r j : ℕ) (z : ℕ → ℝ) : ∑ k ∈ Finset.Ico (j * r) ((j + 1) * r), z k =
    ∑ k ∈ Finset.range ((j + 1) * r), z k - ∑ k ∈ Finset.range (j * r), z k :=
  Finset.sum_Ico_eq_sub _ (Nat.mul_le_mul_right r j.le_succ)

/-- Sums over blocks. -/
theorem regroup (h z : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, h j * ∑ k ∈ Finset.Ico (j * r) ((j + 1) * r), z k =
      ∑ k ∈ Finset.range (m * r), h (k / r) * z k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_range_add_sum_Ico _
      (Nat.mul_le_mul_right r m.le_succ), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    rw [Nat.div_eq_of_lt_le h1 h2]

theorem cdfAt_coarse (hf : UnitDensity f f') (hm : 0 < m) (hr : 0 < r) {j : ℕ} (hj : j ≤ m) :
    cdfAt f (m * r) (j * r) = cdfAt f m j := by
  rw [cdfAt_eq hf (Nat.mul_pos hm hr) (Nat.mul_le_mul_right r hj), cdfAt_eq hf hm hj]
  congr 1
  have : (r:ℝ) ≠ 0 := by positivity
  push_cast; field_simp

theorem pr_block (hf : UnitDensity f f') (hm : 0 < m) (hr : 0 < r) {j : ℕ} (hj : j < m) :
    ∑ k ∈ Finset.Ico (j * r) ((j + 1) * r), pr f (m * r) k = pr f m j := by
  rw [sum_block]
  change cdfAt f (m * r) _ - cdfAt f (m * r) _ = _
  rw [cdfAt_coarse hf hm hr hj, cdfAt_coarse hf hm hr hj.le, cdfAt, cdfAt, Finset.sum_range_succ]
  ring

theorem xi_eq_inc (hf : UnitDensity f f') (hm : 0 < m) (hr : 0 < r) (X : Fin n → ℝ) {j : ℕ}
    (hj : j < m) : xi f m X j = inc (ecum f (m * r) X) r j := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hr' : (r:ℝ) ≠ 0 := by positivity
  have h1 : min ((j + 1) * r) (m * r) = (j + 1) * r := min_eq_left (Nat.mul_le_mul_right r hj)
  have h2 : min (j * r) (m * r) = j * r := min_eq_left (Nat.mul_le_mul_right r hj.le)
  have e1 : (((j + 1) * r : ℕ) : ℝ) / (m * r : ℕ) = (j + 1) / m := by push_cast; field_simp
  have e2 : ((j * r : ℕ) : ℝ) / (m * r : ℕ) = j / m := by push_cast; field_simp
  rw [inc, ecum, ecum, h1, h2, e1, e2, cdfAt_coarse hf hm hr hj, cdfAt_coarse hf hm hr hj.le,
    xi_eq_sum, cdfAt, cdfAt, Finset.sum_range_succ]
  have e3 : ∑ i, (if bin (1 / m) 0 (X i) = (j:ℤ) then (1:ℝ) else 0) =
      (∑ i, if X i ≤ ((j:ℝ) + 1) / m then (1:ℝ) else 0) - ∑ i, if X i ≤ (j:ℝ) / m then (1:ℝ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : bin (1 / (m:ℝ)) 0 (X i) = (j:ℤ) ↔ (j:ℝ) / m < X i ∧ X i ≤ (j + 1) / m := by
      rw [bin_eq_iff (by positivity)]; exact mem_ucell m j (X i)
    have h4 : (j:ℝ) / m ≤ (j + 1) / m := by gcongr; linarith
    by_cases a1 : X i ≤ (j:ℝ) / m
    · rw [ite_eq_right (fun h => absurd (h3.mp h).1 (not_lt.mpr a1)), ite_eq_left (a1.trans h4),
        ite_eq_left a1]; ring
    · by_cases a2 : X i ≤ ((j:ℝ) + 1) / m
      · rw [ite_eq_left (h3.mpr ⟨not_le.mp a1, a2⟩), ite_eq_left a2, ite_eq_right a1]; ring
      · rw [ite_eq_right (fun h => a2 (h3.mp h).2), ite_eq_right a2, ite_eq_right a1]; ring
  rw [e3]; ring

/-- **The sample.** -/
theorem form_eq_Phi (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (hm : 0 < m) (hn : 0 < n)
    (hM : 0 < M) (hd : m ∣ M) {X : Fin n → ℝ} (hX : Inside X) :
    form K a v f m X = Phi K a v f n M m (ecum f M X) + v * slopePart f M X := by
  obtain ⟨r, rfl⟩ := hd
  have hr : 0 < r := Nat.pos_of_mul_pos_left hM
  have e1 : ∀ j ∈ Finset.range m, xi f m X j = inc (ecum f (m * r) X) r j := fun j hj =>
    xi_eq_inc hf hm hr X (Finset.mem_range.mp hj)
  have e2 : ∀ j ∈ Finset.range (m * r), xi f (m * r) X j = inc (ecum f (m * r) X) 1 j :=
    fun j hj => by
      have := xi_eq_inc hf hM one_pos X (Finset.mem_range.mp hj)
      rwa [mul_one] at this
  rw [form, quadPart_eq ha f hn, slopePart_eq hf hm hn hX, slopePart_eq hf hM hn hX, Phi,
    Nat.mul_div_cancel_left r hm]
  have e3 : bandForm K a n m (xi f m X) = bandForm K a n m (inc (ecum f (m * r) X) r) := by
    unfold bandForm
    congr 1
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [e1 i hi, e1 j hj]
  have e4 : ∑ j ∈ Finset.range m, pr f m j * xi f m X j =
      ∑ j ∈ Finset.range m, pr f m j * inc (ecum f (m * r) X) r j :=
    Finset.sum_congr rfl fun j hj => by rw [e1 j hj]
  have e5 : ∑ j ∈ Finset.range (m * r), pr f (m * r) j * xi f (m * r) X j =
      ∑ j ∈ Finset.range (m * r), pr f (m * r) j * inc (ecum f (m * r) X) 1 j :=
    Finset.sum_congr rfl fun j hj => by rw [e2 j hj]
  rw [e3, linPart, linPart, e4, e5]
  ring

/-! ### The Gaussian side -/

/-- $u=(\sqrt{\pi_k})$ -/
def rootPr (f : ℝ → ℝ) (M : ℕ) : Fin M → ℝ := fun k => √(pr f M k)

theorem rootPr_unit (hf : UnitDensity f f') (hM : 0 < M) : rootPr f M ⬝ᵥ rootPr f M = 1 := by
  simp only [rootPr, dotProduct, mul_self_sqrt (hf.pr_nonneg M _)]
  rw [Fin.sum_univ_eq_sum_range fun k => pr f M k, hf.sum_pr hM]

/-- Fine increments of the Gaussian partial sums. -/
def fine (f : ℝ → ℝ) (n M : ℕ) (w : Fin M → ℝ) (k : ℕ) : ℝ :=
  if h : k < M then √n * √(pr f M k) * projV (rootPr f M) w ⟨k, h⟩ else 0

theorem inc_gcum (hf : UnitDensity f f') (w : Fin M → ℝ) {s t : ℕ} (hst : s ≤ t)
    (ht : t ≤ M) : gcum f n M w t - gcum f n M w s = ∑ k ∈ Finset.Ico s t, fine f n M w k := by
  have h1 {t : ℕ} (ht : t ≤ M) : gcum f n M w t = ∑ k ∈ Finset.range t, fine f n M w k := by
    have e : ∑ k ∈ Finset.range t, fine f n M w k =
        ∑ k : Fin M, if (k:ℕ) < t then fine f n M w k else 0 := by
      rw [Fin.sum_univ_eq_sum_range fun k => if k < t then fine f n M w k else 0, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have e2 : cdfAt f M t = ∑ k : Fin M, if (k:ℕ) < t then pr f M k else 0 := by
      rw [Fin.sum_univ_eq_sum_range fun k => if k < t then pr f M k else 0, ← Finset.sum_filter, cdfAt]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have e3 (k : Fin M) : (if (k:ℕ) < t then fine f n M w k else 0) =
        √n * √(pr f M k) * (if (k:ℕ) < t then 1 else 0) * w k -
          (√n * (rootPr f M ⬝ᵥ w)) * (if (k:ℕ) < t then pr f M k else 0) := by
      have h2 : √(pr f M k) * √(pr f M k) = pr f M k := mul_self_sqrt (hf.pr_nonneg M _)
      split_ifs
      · simp only [fine, k.isLt, dite_true, projV, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rootPr]
        linear_combination (-(√n * (rootPr f M ⬝ᵥ w))) * h2
      · ring
    rw [e, Finset.sum_congr rfl fun k _ => e3 k, Finset.sum_sub_distrib, ← Finset.mul_sum, ← e2,
      gcum, min_eq_left ht, dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [rootPr]; ring
  rw [h1 ht, h1 (hst.trans ht), Finset.sum_Ico_eq_sub _ hst]

/-- The matrix and the vector of the Gaussian version of the local form. -/
def frA (K : ℕ) (a : ℕ → ℝ) (f : ℝ → ℝ) (n M m : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  projA (rootPr f M) (gridA K a f n M m)
def frB (v : ℝ) (f : ℝ → ℝ) (n M m : ℕ) : Fin M → ℝ :=
  projV (rootPr f M) (gridB v f n M m - gridB v f n M M)

end OracleCount.RegularSecond.Noise
