module

public import GridH1.ZeroVisits
public import GridH1.ZeroTriples

/-! # Visited cells of a shell, over all depths

Let n a ρ = τ³ be the order of the mean number of observations in a shell. For all curves with
energy of order τ at once, the visited cells that are not fine, summed over all depths up to M,
have mean at most A (√(τ R) + (1+log n)²). -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {lo hi u v a ρ κ₁ κ₂ τ R : ℝ} {N e : ℕ}

/-- The share bound above the base depth, with q = 2^j. -/
theorem share_above {h c : ℝ} (hh : 1 ≤ h) (hτ : 0 < τ) (hR : 0 < R) {q : ℝ} (hq : 0 < q)
    (h1 : 1 ≤ (R/τ)^5*q^5 ∨ c ≤ (R/τ)^5*q^5*(τ/q)) (h2 : c ≤ 2*h*τ/q + 2) :
    c ≤ 2*h*√(τ*R)/√q + 2 := by
  have hsq : 0 < √q := sqrt_pos.mpr hq
  have e1 : √(τ*R)/√q = τ/q*√(R/τ*q) := by
    rw [← sqrt_div (by positivity)]
    have : τ/q = √((τ/q)^2) := (sqrt_sq (by positivity)).symm
    rw [this, ← sqrt_mul (sq_nonneg _)]
    congr 1; field_simp
  have hz : 0 < R/τ*q := by positivity
  have hB : 0 ≤ τ/q*√(R/τ*q) := by positivity
  rw [mul_div_assoc, e1]
  rw [← mul_pow] at h1
  rcases le_or_gt 1 (R/τ*q) with h3 | h3
  · have h4 : 1 ≤ √(R/τ*q) := one_le_sqrt.mpr h3
    have h5 : τ/q ≤ τ/q*√(R/τ*q) := le_mul_of_one_le_right (by positivity) h4
    calc c ≤ 2*h*(τ/q) + 2 := by rw [← mul_div_assoc]; exact h2
      _ ≤ _ := by gcongr
  · have h4 : c ≤ (R/τ*q)^5*(τ/q) := h1.resolve_left fun h => by
      have := pow_lt_one₀ hz.le h3 (n := 5) (by norm_num)
      linarith
    have h5 : (R/τ*q)^5 ≤ √(R/τ*q) := by
      refine (pow_le_of_le_one hz.le h3.le (by norm_num)).trans ?_
      apply le_sqrt_of_sq_le
      exact pow_le_of_le_one hz.le h3.le (by norm_num)
    have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ τ/q)
    nlinarith

theorem shell_visits {lo hi A₀ : ℝ} (hhi1 : 1 ≤ hi) (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n M : ℕ) (τ : ℝ), 2 ≤ τ → 1+log n ≤ τ → 1 ≤ (n:ℝ)*width M → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ {u v a ρ : ℝ}, Shell f g lo hi u v a ρ →
    ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*τ → ∀ {κ₁ κ₂ R : ℝ}, 0 < κ₁ → 0 < κ₂ → 0 < R →
    (ρ/(lo*κ₂))^5 + hi*ρ^3*a^2/(lo^4*κ₁) ≤ R^5 →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*(√(τ*R) + (1+log n)^2) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ w : ℝ → ℝ, HasEnergyOn w 0 1 (2*D X) → ∀ P : Finset ℝ,
        Knots f X w P → (∀ y ∈ P, ∃ x, u ≤ x ∧ x ≤ v ∧ prim f x = y) →
          ((∑ N ∈ Finset.range (M+1),
            (P.image (cellOf N) ∩ roughCells f g κ₁ κ₂ u v N).card : ℕ):ℝ) ≤ V X := by
  obtain ⟨A, hA, hvis⟩ := visited_block hA₀
  refine ⟨2*hi*3 + 4 + A*(4*hi*19+2), by positivity, ?_⟩
  intro n M τ hτ2 hτL hM f g hf u v a ρ s D hD0 hDi hDm κ₁ κ₂ R h1 h2 hR hRR
  have := hf.prob
  have hτ : 0 < τ := by linarith
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  have ha := s.a_pos
  have hr := s.rho_pos
  have hn0 : (0:ℝ) < n := by
    rcases (Nat.cast_nonneg (α := ℝ) n).eq_or_lt with h | h
    · rw [← h] at hM; norm_num at hM
    · exact h
  have hx1 : a*ρ/τ ≤ 1 := (div_le_one hτ).mpr (s.small.trans (by linarith))
  obtain ⟨e, he1, he2⟩ := base_depth (by positivity : 0 < a*ρ/τ) hx1
  have hhalf : width e ≤ 1/2 := he1.trans (by
    rw [div_le_div_iff₀ hτ (by norm_num)]; linarith [s.small])
  have hQ := block_shell s hf (by linarith) he2
  set K := 4*hi*τ
  have hKτ : τ ≤ K := by unfold K; nlinarith
  have hK : 0 < K := by linarith
  let T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by positivity
  have hTn : (n:ℝ) = T^3 := by
    simp only [T]; rw [← rpow_natCast, ← rpow_mul hn0.le]; norm_num
  let Mx := (R/τ)^5
  have hMx : 0 < Mx := by positivity
  let μ (m : ℕ) : ℝ := min 1 (Mx/32^m)
  have hcardS (m : ℕ) : ((roughCells f g κ₁ κ₂ u v (e+m)).card:ℝ) ≤ μ m*(K*2^m) := by
    have hdesc : roughCells f g κ₁ κ₂ u v (e+m) ⊆ descend (shellCells f u v e) e m := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, ?_⟩
      obtain ⟨-, p, q, hp, hpq, hq, rfl, -, hpos, -⟩ := Finset.mem_filter.mp hk
      rw [cellOf_div (by omega) hpos, Nat.add_sub_cancel]
      exact mem_shellCells hf hp (hpq.trans hq) e
    have h3 := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hdesc)).trans
      (descend_card (e := e) hQ.card m)
    rcases rough_share s hf hτ h1 h2 hRR he1 (q := (1/2)^m) (N := e+m) (by positivity)
      (by unfold width; rw [pow_add, mul_comm]) with h4 | h4
    all_goals have e1 : (R/τ)^5*((1/2)^m)^5 = Mx/32^m := by
                rw [← pow_mul, mul_comm m 5, pow_mul, show (1/2:ℝ)^5 = 1/32 by norm_num,
                  one_div_pow, mul_one_div]
    · rw [e1] at h4
      simp only [μ]; rw [min_eq_left h4]; exact h3
    · rw [e1] at h4
      have h5 : ((roughCells f g κ₁ κ₂ u v (e+m)).card:ℝ) ≤ Mx/32^m*(K*2^m) := by
        refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have : τ/(1/2)^m = τ*2^m := by rw [one_div_pow]; field_simp
        rw [this]; gcongr
      simp only [μ]
      rcases min_choice 1 (Mx/32^m) with h | h
      · rw [h]; exact h3
      · rw [h]; exact h5
  have hblock (m : ℕ) (hm : e+m ≤ M) := hvis n T K e m hT hTn (hτL.trans hKτ) hhalf
    (hM.trans (mul_le_mul_of_nonneg_left (width_anti.antitone hm) hn0.le)) hf D hD0 hDi
    (hDm.trans (mul_le_mul_of_nonneg_left hKτ hA₀)) (shellCells f u v e) hQ
    (roughCells f g κ₁ κ₂ u v (e+m)) (μ m) (fun k hk => by
      obtain ⟨-, p, q, hp, hpq, hq, rfl, -, hpos, -⟩ := Finset.mem_filter.mp hk
      rw [cellOf_div (by omega) hpos, Nat.add_sub_cancel]
      exact mem_shellCells hf hp (hpq.trans hq) e)
    (by simp only [μ]; positivity) (min_le_left _ _) (hcardS m)
  choose! V hV hV0 hVm hVa using hblock
  have hMlog := depth_log hM
  have habove (N : ℕ) (hN : N ∈ Finset.range e) : ((roughCells f g κ₁ κ₂ u v N).card:ℝ) ≤
      2*hi*√(τ*R)/√((2:ℝ)^e)*√((2:ℝ)^N) + 2 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.mp hN).le
    have h3 := rough_share (κ₁ := κ₁) (κ₂ := κ₂) s hf hτ h1 h2 hRR he1 (q := 2^j) (N := N)
      (by positivity)
      (by unfold width; rw [pow_add, mul_left_comm, ← mul_pow]; norm_num)
    have h4 := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card
      (rough_sub (κ₁ := κ₁) (κ₂ := κ₂) (N := N) hf (u := u) (v := v)))).trans
      (shell_block s hf (by linarith) he2 N (by omega))
    rw [Nat.add_sub_cancel_left, one_div_pow, mul_one_div] at h4
    refine (share_above hhi1 hτ hR (by positivity) h3 h4).trans (le_of_eq ?_)
    have h5 : √((2:ℝ)^(N+j)) = √((2:ℝ)^N)*√((2:ℝ)^j) := by
      rw [pow_add, sqrt_mul (by positivity)]
    rw [h5]
    have : 0 < √((2:ℝ)^N) := by positivity
    have : 0 < √((2:ℝ)^j) := by positivity
    field_simp
  let I := (Finset.range (M+1-e))
  have hI {m : ℕ} (hm : m ∈ I) : e+m ≤ M := by have := Finset.mem_range.mp hm; omega
  refine ⟨fun X => (∑ N ∈ Finset.range (min e (M+1)), ((roughCells f g κ₁ κ₂ u v N).card:ℝ)) +
    ∑ m ∈ I, V m X, (integrable_const _).add (integrable_finsetSum _ fun m hm => hV m (hI hm)),
    fun X => add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Finset.sum_nonneg fun m hm => hV0 m (hI hm) X), ?_, ?_⟩
  · rw [integral_add (integrable_const _) (integrable_finsetSum _ fun m hm => hV m (hI hm)),
      integral_const, probReal_univ, one_smul, integral_finsetSum _ fun m hm => hV m (hI hm)]
    have i1 : ∑ N ∈ Finset.range (min e (M+1)), ((roughCells f g κ₁ κ₂ u v N).card:ℝ) ≤
        2*hi*3*√(τ*R) + 4*(1+log n) := by
      have hse : 0 < √((2:ℝ)^e) := by positivity
      have hc : ((min e (M+1) : ℕ):ℝ) ≤ 2*(1+log n) :=
        le_trans (by exact_mod_cast min_le_right _ _) hMlog
      calc _ ≤ ∑ N ∈ Finset.range (min e (M+1)),
            (2*hi*√(τ*R)/√((2:ℝ)^e)*√((2:ℝ)^N) + 2) :=
          Finset.sum_le_sum fun N hN => habove N (Finset.mem_range.mpr
            ((Finset.mem_range.mp hN).trans_le (min_le_left _ _)))
        _ = 2*hi*√(τ*R)/√((2:ℝ)^e)*∑ N ∈ Finset.range (min e (M+1)), √((2:ℝ)^N) +
            ((min e (M+1) : ℕ):ℝ)*2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
        _ ≤ 2*hi*√(τ*R)/√((2:ℝ)^e)*(3*√((2:ℝ)^e)) + 2*(1+log n)*2 := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by gcongr)
          refine (geometric_sqrt _).trans ?_
          have : (2:ℝ)^(min e (M+1)) ≤ 2^e := pow_le_pow_right₀ (by norm_num) (min_le_left _ _)
          gcongr
        _ = _ := by field_simp; ring
    have i2 : ∑ m ∈ I, ∫ X, V m X ∂iidLaw (densLaw f) n ≤
        A*(4*hi*19*√(τ*R) + 2*(1+log n)^2) := by
      have hc : (I.card:ℝ) ≤ 2*(1+log n) := by
        rw [Finset.card_range]
        exact le_trans (by exact_mod_cast Nat.sub_le _ _) hMlog
      have h3 := sum_shares hMx (M+1-e)
      have h4 : Mx^(1/10:ℝ) = √(R/τ) := by
        simp only [Mx]; rw [← rpow_natCast, ← rpow_mul (by positivity), sqrt_eq_rpow]; norm_num
      have h5 : τ*√(R/τ) = √(τ*R) := by
        conv_lhs => rw [← sqrt_sq hτ.le]
        rw [sqrt_sq hτ.le]
        nth_rewrite 1 [← sqrt_sq hτ.le]
        rw [← sqrt_mul (sq_nonneg _)]
        congr 1; field_simp
      calc _ ≤ ∑ m ∈ I, A*(K*(√((2:ℝ)^m)*(μ m)^(1/8:ℝ)) + (1+log n)) :=
            Finset.sum_le_sum fun m hm => (hVm m (hI hm)).trans (le_of_eq (by ring))
        _ = A*(K*∑ m ∈ I, √((2:ℝ)^m)*(μ m)^(1/8:ℝ) + I.card*(1+log n)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
        _ ≤ A*(K*(19*Mx^(1/10:ℝ)) + 2*(1+log n)*(1+log n)) := by gcongr
        _ = A*(4*hi*19*(τ*√(R/τ)) + 2*(1+log n)^2) := by rw [h4]; simp only [K]; ring
        _ = _ := by rw [h5]
    have hs := sqrt_nonneg (τ*R)
    have hL : 1+log n ≤ (1+log n)^2 := by nlinarith
    have j1 : 0 ≤ A*(4*hi*19)*(1+log n)^2 := by positivity
    have j2 : 0 ≤ A*2*√(τ*R) := by positivity
    have j3 : 0 ≤ 2*hi*3*(1+log n)^2 := by positivity
    linarith
  · have hall : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ m, e+m ≤ M → ∀ w : ℝ → ℝ,
        HasEnergyOn w 0 1 (2*D X) → ∀ P : Finset ℝ, Knots f X w P →
        (∀ y ∈ P, cellOf e y ∈ shellCells f u v e) →
          ((P.image (cellOf (e+m)) ∩ roughCells f g κ₁ κ₂ u v (e+m)).card:ℝ) ≤ V m X := by
      refine ae_all_iff.mpr fun m => ?_
      by_cases hm : e+m ≤ M
      · filter_upwards [hVa m hm] with X hX _ using hX
      · exact ae_of_all _ fun X h => (hm h).elim
    filter_upwards [hall] with X hX w hw P hP hPin
    have hin (y) (hy : y ∈ P) : cellOf e y ∈ shellCells f u v e := by
      obtain ⟨x, hx1, hx2, rfl⟩ := hPin y hy
      exact mem_shellCells hf hx1 hx2 e
    push_cast
    rcases le_total (M+1) e with h | h
    · rw [min_eq_right h]
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun N _ => Nat.cast_le.mpr
        (Finset.card_le_card Finset.inter_subset_right))
        (Finset.sum_nonneg fun m hm => hV0 m (hI hm) X)
    · rw [min_eq_left h, show M+1 = e+(M+1-e) by omega, Finset.sum_range_add]
      exact add_le_add (Finset.sum_le_sum fun N _ => Nat.cast_le.mpr
        (Finset.card_le_card Finset.inter_subset_right))
        (Finset.sum_le_sum fun m hm => hX m (hI hm) w hw P hP hin)

/-- Cells of triples that are not fine, are visited cells that are not fine. -/
theorem triples_rough {x : ℕ → ℝ} {J : Finset ℕ} (hf : Dens f g) (hv : v ≤ 1)
    (hx : ∀ j ∈ J, u ≤ x j ∧ x j ≤ x (j+2) ∧ x (j+2) ≤ v ∧ 0 < prim f (x j) ∧
      Rough g κ₁ κ₂ (x j) (x (j+2))) (N : ℕ) :
    tripleCells (fun j => prim f (x j)) J N ⊆
      (J.image fun j => prim f (x j)).image (cellOf N) ∩ roughCells f g κ₁ κ₂ u v N := by
  intro k hk
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hj, hs⟩ := Finset.mem_filter.mp hj
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx j hj
  have h6 : prim f (x j) ≤ 1 := by
    rw [← hf.prim_one]; exact hf.mono (h2.trans (h3.trans hv))
  refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hj),
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (cellOf_lt h4 h6),
      x j, x (j+2), h1, h2, h3, rfl, hs.symm, h4, h5⟩⟩

end OracleCount.GridH1
