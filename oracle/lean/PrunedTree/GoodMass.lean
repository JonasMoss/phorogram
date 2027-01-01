import PrunedTree.GoodBasic

/-! # From coefficients to masses

`Small f p δ D m` bounds the ℓ_p norm of the Haar coefficients of level j by D (j+1)^m 2^(-jδ). With δ = 1/2 - b it
bounds the mass of any M intervals of level j by D (j+1)^(m+1) 2^(-j(1-b)) M^(1-b). The proof goes from level to level. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good

variable {f : ℝ → ℝ} {b p D : ℝ} {m : ℕ}

/-- The ℓ_p norm of the Haar coefficients of level j is at most D (j+1)^m 2^(-jδ). -/
def Small (f : ℝ → ℝ) (p δ D : ℝ) (m : ℕ) : Prop :=
  ∀ j : ℕ, ∑ k ∈ range (2^j), |coef f (j,k)|^p ≤ (D * ((j:ℝ)+1)^m * (2:ℝ)^(-(j*δ)))^p

theorem rpow_le_mul {c A q : ℝ} (hc : 0 ≤ c) (h : c ≤ A) (hp : 0 < p) (hq : p ≤ q) : c^q ≤ c^p * A^(q-p) := by
  have e : c^q = c^p * c^(q-p) := by rw [← Real.rpow_add_of_nonneg hc hp.le (by linarith)]; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc h (by linarith)) (Real.rpow_nonneg hc _)

/-- Hölder's inequality with the exponent 1/b ≥ p. -/
theorem sum_le_card {R : Finset ℕ} {c : ℕ → ℝ} {A : ℝ} (hc : ∀ k ∈ R, 0 ≤ c k) (hA : 0 ≤ A) (hp : 0 < p) (hb : 0 < b)
    (hb1 : b < 1) (hpb : p ≤ 1/b) (h : ∑ k ∈ R, c k ^ p ≤ A^p) : ∑ k ∈ R, c k ≤ (#R:ℝ)^(1-b) * A := by
  have h1 : ∀ k ∈ R, c k ≤ A := fun k hk => (Real.rpow_le_rpow_iff (hc k hk) hA hp).mp
    ((single_le_sum (f := fun k => c k ^ p) (fun i hi => Real.rpow_nonneg (hc i hi) _) hk).trans h)
  have hb2 : 0 < 1/b := by positivity
  have h2 : ∑ k ∈ R, c k ^ (1/b) ≤ A^(1/b) := by
    calc _ ≤ ∑ k ∈ R, c k ^ p * A^(1/b-p) := sum_le_sum fun k hk => rpow_le_mul (hc k hk) (h1 k hk) hp hpb
      _ ≤ A^p * A^(1/b-p) := by rw [← sum_mul]; gcongr
      _ = _ := by rw [← Real.rpow_add_of_nonneg hA hp.le (by linarith)]; congr 1; ring
  rw [← Real.rpow_le_rpow_iff (sum_nonneg hc) (by positivity) hb2, Real.mul_rpow (by positivity) hA,
    ← Real.rpow_mul (by positivity)]
  have h3 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg R (by rw [le_div_iff₀ hb]; linarith : 1 ≤ 1/b) hc
  rw [show (1-b)*(1/b) = 1/b-1 by field_simp]
  exact h3.trans (by gcongr)

theorem two_rpow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 < b) (hb1 : b < 1) :
    (x^(1-b) + y^(1-b))/2 ≤ (2:ℝ)^(-(1-b)) * (x+y)^(1-b) := by
  have := (Real.concaveOn_rpow (p := 1-b) (by linarith) (by linarith)).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), ← Real.mul_rpow (by norm_num) (by positivity)]
  calc _ = 1/2*x^(1-b) + 1/2*y^(1-b) := by ring
    _ ≤ _ := this
    _ = _ := by congr 1; ring

theorem two_halves {j : ℕ} {S : Finset ℕ} (hS : S ⊆ range (2^(j+1))) (g : ℕ → ℝ) :
    ∑ k ∈ S, g k = (∑ k ∈ range (2^j) with 2*k ∈ S, g (2*k)) + ∑ k ∈ range (2^j) with 2*k+1 ∈ S, g (2*k+1) := by
  rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_double (fun k => if k ∈ S then g k else 0), ← pow_succ',
    ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hS]

/-- **Masses.** -/
theorem mass_set (hf : IntegrableOn f (Set.Ioc 0 1)) (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hp : 0 < p) (hp2 : p ≤ 2)
    (hb : 0 < b) (hb1 : b < 1/2) (hD : 1 ≤ D) (h : Small f p (1/2-b) D m) (j : ℕ) :
    ∀ S ⊆ range (2^j), ∑ k ∈ S, mass f (j,k) ≤
      D * ((j:ℝ)+1)^(m+1) * (2:ℝ)^(-(j*(1-b))) * (#S:ℝ)^(1-b) := by
  have hb3 : 0 < 1-b := by linarith
  have hpb : p ≤ 1/b := hp2.trans (by rw [le_div_iff₀ hb]; linarith)
  induction j with
  | zero =>
    intro S hS
    have hS' : S ⊆ {0} := by simpa using hS
    rcases subset_singleton_iff.mp hS' with rfl | rfl
    · simp [hb3.ne']
    · simpa [mass, cell, ← intervalIntegral.integral_of_le, h1] using hD
  | succ j ih =>
    intro S hS
    set X := (2:ℝ)^(-(j*(1-b))) with hX
    set Ej := D * ((j:ℝ)+1)^(m+1) with hE
    set Dj := D * ((j:ℝ)+1)^m with hDj
    have hX0 : 0 < X := by positivity
    have hXe : (2:ℝ)^(-(j*(1/2-b))) / √(2^j) = X := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_sub (by norm_num), hX]
      congr 1; ring
    have key : ∀ R ⊆ range (2^j), ∀ g : ℕ → ℝ,
        (∀ k ∈ R, g k ≤ (mass f (j,k) + |coef f (j,k)| / √(2^j)) / 2) →
        ∑ k ∈ R, g k ≤ (Ej + Dj) * X * ((#R:ℝ)^(1-b) / 2) := by
      intro R hR g hg
      have hc := sum_le_card (R := R) (c := fun k => |coef f (j,k)|) (fun _ _ => abs_nonneg _)
        (by positivity) hp hb (by linarith) hpb
        ((sum_le_sum_of_subset_of_nonneg hR fun _ _ _ => by positivity).trans (h j))
      calc _ ≤ ∑ k ∈ R, (mass f (j,k) + |coef f (j,k)| / √(2^j)) / 2 := sum_le_sum hg
        _ = (∑ k ∈ R, mass f (j,k) + (∑ k ∈ R, |coef f (j,k)|) / √(2^j)) / 2 := by
            rw [← sum_div, sum_add_distrib, ← sum_div]
        _ ≤ (Ej * X * (#R:ℝ)^(1-b) + ((#R:ℝ)^(1-b) * (Dj * (2:ℝ)^(-(j*(1/2-b))))) / √(2^j)) / 2 := by
            gcongr
            exact ih R hR
        _ = (Ej * X * (#R:ℝ)^(1-b) + (#R:ℝ)^(1-b) * Dj * X) / 2 := by rw [← hXe]; ring
        _ = _ := by ring
    have hs : 0 < √((2:ℝ)^j) := by positivity
    have c0 := key _ (filter_subset (fun k => 2*k ∈ S) _) (fun k => mass f (j+1, 2*k)) fun k hk => by
      rw [(mass_halves hf (mem_range.mp (mem_filter.mp hk).1)).1]
      have : -(coef f (j,k) / √(2^j)) ≤ |coef f (j,k)| / √(2^j) := by
        rw [← neg_div]; gcongr; exact neg_le_abs _
      linarith
    have c1 := key _ (filter_subset (fun k => 2*k+1 ∈ S) _) (fun k => mass f (j+1, 2*k+1)) fun k hk => by
      rw [(mass_halves hf (mem_range.mp (mem_filter.mp hk).1)).2]
      gcongr; exact le_abs_self _
    have hcard : (#S:ℝ) = #{k ∈ range (2^j) | 2*k ∈ S} + #{k ∈ range (2^j) | 2*k+1 ∈ S} := by
      simpa using two_halves hS fun _ => 1
    have hEs : Ej + Dj ≤ D * (((j+1:ℕ):ℝ)+1)^(m+1) := by
      have : Ej + Dj = D * (((j:ℝ)+1)^m * ((j:ℝ)+1+1)) := by rw [hE, hDj]; ring
      rw [this, pow_succ]; push_cast
      gcongr; linarith
    have hX2 : (2:ℝ)^(-(((j+1:ℕ):ℝ)*(1-b))) = X * (2:ℝ)^(-(1-b)) := by
      rw [hX, ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    rw [two_halves hS fun k => mass f (j+1,k)]
    refine (add_le_add c0 c1).trans ?_
    rw [hX2, hcard, ← mul_add, ← add_div]
    have := two_rpow_le (b := b) (Nat.cast_nonneg (α := ℝ) #{k ∈ range (2^j) | 2*k ∈ S})
      (Nat.cast_nonneg (α := ℝ) #{k ∈ range (2^j) | 2*k+1 ∈ S}) hb (by linarith)
    calc _ ≤ (D * (((j+1:ℕ):ℝ)+1)^(m+1)) * X * _ := mul_le_mul (by gcongr) this (by positivity) (by positivity)
      _ = _ := by ring

end OracleCount.PrunedTree.Good
