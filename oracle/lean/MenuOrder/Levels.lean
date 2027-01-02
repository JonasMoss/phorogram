import MenuOrder.Rare

/-! # Flagged knots are rare: the sum over the points at one level -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {σ : ℝ} {n N : ℕ} {k m L : ℕ} {A Λ : ℝ}

theorem window_of (hD : Dens f f') (hNn : (N:ℝ) ≤ wid σ * n) (hmL : m ≤ L) (h1 : 16^m < k)
    (h2 : k + 16^m < N) (hr : Steady f n N L k) : Window f f' σ n N k (16^m) := by
  have h16 : 16^m ≤ 16^L := Nat.pow_le_pow_right (by norm_num) hmL
  have p1 : 1 ≤ 16^m := Nat.one_le_pow _ _ (by norm_num)
  have hsub {l : ℕ} (hl : l ∈ Finset.Ico (k-16^m) (k+16^m)) :
      l ∈ Finset.Icc (k-16^L) (min (k+16^L) N) := by
    rw [Finset.mem_Ico] at hl; rw [Finset.mem_Icc, le_min_iff]
    generalize 16^m = a at *
    generalize 16^L = b at *
    omega
  exact ⟨hD, by omega, hNn, Nat.one_le_pow _ _ (by norm_num), h1.le, h2.le,
    fun l hl l' hl' => hr l (hsub hl) l' (hsub hl')⟩

/-- Constant for the levels. -/
def clv (f' : ℝ → ℝ) (σ : ℝ) (A : ℝ) : ℝ := 12 * 2^32 * ccm f' σ A * cinn f' σ A

theorem clv_pos (f' : ℝ → ℝ) (σ : ℝ) (hA : 0 ≤ A) : 0 < clv f' σ A := by
  have := ccm_pos f' σ hA; have := cinn_pos f' σ hA; unfold clv; positivity

theorem nearby_int [IsProbabilityMeasure (densLaw f)] (A : ℝ) (α : ℕ → ℝ) (k R N : ℕ) :
    Integrable (fun X : Fin n → ℝ => nearby A α k R N (noi f X N)) (iidLaw (densLaw f) n) :=
  Integrable.of_bound ((nearby_meas A α k R N).comp (noi_meas f n N)).aestronglyMeasurable (2*var α N)
    (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (nearby_nonneg _ _ _ _ _ _)]
      exact nearby_le _ _ _ _ _ _)

theorem level_sum (hD : Dens f f') (hNn : (N:ℝ) ≤ wid σ * n) (h400 : A = 400 * (wid σ * top f')) (hm : 1 ≤ m)
    (hmL : m ≤ L) (hΛ : 2*Λ*(16^m+1) ≤ 1) :
    ∑ k ∈ Finset.Ico 1 N, ∫ X, levelT A Λ (lev f n N) (Steady f n N L) N k m (noi f X N)
      ∂iidLaw (densLaw f) n ≤ clv f' σ A * (1/2)^m * var (lev f n N) N := by
  have hprob := hD.prob
  have ht := top_ge f'
  have hq := wid_ge σ
  have hqt : 2 ≤ wid σ * top f' := by nlinarith
  have hA0 : 0 < A := by rw [h400]; linarith
  have hcc := ccm_pos f' σ hA0.le
  have hci := cinn_pos f' σ hA0.le
  have hV := var_nonneg (lev f n N) N
  set α := lev f n N
  set B : ℝ := 2*(ccm f' σ A * (16^m)^2 * (cinn f' σ A * (1/2:ℝ)^(32*(m-1)) * ((16:ℝ)^m)^4)) with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : ∀ k ∈ Finset.Ico 1 N, ∫ X, levelT A Λ α (Steady f n N L) N k m (noi f X N)
      ∂iidLaw (densLaw f) n ≤ B * ∫ X, nearby A α k (16^m) N (noi f X N) ∂iidLaw (densLaw f) n := by
    intro k _
    by_cases h : ∃ X : Fin n → ℝ, noi f X N ∈ levelSet A Λ α (Steady f n N L) N k m
    · obtain ⟨X, hr, h2, h3, -⟩ := h
      obtain ⟨i, j, hi, hj, hjN, -⟩ := room (R := 16^m) h2 (by
        push_cast; refine le_trans ?_ hΛ; gcongr)
      exact rare_knot (window_of hD hNn hmL (by omega) (by omega) hr) h400 hm hΛ
    · push Not at h
      have e : ∀ X : Fin n → ℝ, levelT A Λ α (Steady f n N L) N k m (noi f X N) = 0 := fun X => by
        simp only [levelT, ite_eq_right (h X)]
      simp only [e, integral_zero]
      exact mul_nonneg hB0 (integral_nonneg fun X => nearby_nonneg _ _ _ _ _ _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun k _ => nearby_int A α k (16^m) N]
  have h3 : ∫ X : Fin n → ℝ, ∑ k ∈ Finset.Ico 1 N, nearby A α k (16^m) N (noi f X N)
      ∂iidLaw (densLaw f) n ≤ (2*((16^m:ℕ):ℝ)+1) * (2*var α N) := by
    have h4 := integral_mono (μ := iidLaw (densLaw f) n)
      (integrable_finsetSum (Finset.Ico 1 N) fun k _ => nearby_int A α k (16^m) N)
      (integrable_const ((2*((16^m:ℕ):ℝ)+1) * (2*var α N))) fun X => nearby_sum A α (16^m) N _ _
    simpa using h4
  refine (mul_le_mul_of_nonneg_left h3 hB0).trans ?_
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m-1, by omega⟩
  have hx : (1:ℝ) ≤ 2^p := one_le_pow₀ one_le_two
  have e2 : (16:ℝ)^(p+1) = 16*(2^p)^4 := by
    rw [pow_succ, show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_mul]; ring_nf
  have e3 : (1/2:ℝ)^(32*p) = 1/(2^p)^32 := by
    rw [one_div, inv_pow, one_div, ← pow_mul]; ring_nf
  have e4 : (1/2:ℝ)^(p+1) = 1/(2*2^p) := by
    rw [one_div, inv_pow, one_div, pow_succ]; ring_nf
  rw [hB, Nat.add_sub_cancel]
  push_cast
  rw [e2, e3, e4]
  unfold clv
  set x : ℝ := 2^p
  have hx0 : 0 < x := by linarith
  have hx4 : x ≤ x^4 := le_self_pow₀ hx (by norm_num)
  have h5 : 2*(16*x^4)+1 ≤ 48*x^4 := by linarith
  set c := ccm f' σ A
  set c' := cinn f' σ A
  set V := var α N
  calc 2*(c*(16*x^4)^2*(c'*(1/x^32)*(16*x^4)^4))*((2*(16*x^4)+1)*(2*V)) ≤
      2*(c*(16*x^4)^2*(c'*(1/x^32)*(16*x^4)^4))*((48*x^4)*(2*V)) := by gcongr
    _ = 12*2^28*c*c'*V*(1/x^4) := by field_simp; ring
    _ ≤ 12*2^28*c*c'*V*(8/x) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) hx0]; linarith
    _ = _ := by field_simp; ring

end OracleCount.MenuOrder
