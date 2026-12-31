import Greedy.BlockCharge

/-!
# One place pays for the bin that starts just below it

`charge`: the bounds for all lengths of the bin, put together. A bin of length about 2^k ω without cuts
inside has a probability of order 2^(-48k), so the long bins add little to the mean.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval
noncomputable section
namespace GreedyBlock

open GreedyStuck

/-- The probability of a union with a second event, by the geometric mean. -/
theorem inter_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (A B : Set Ω) {q : ℝ}
    (hq : √(√(μ.real B)) ≤ q) : μ.real (B ∩ A) ≤ q*√(√(μ.real A)) ∧ √(μ.real (B ∩ A)) ≤ q*√(√(μ.real A)) := by
  have h0 : 0 ≤ μ.real (B ∩ A) := measureReal_nonneg
  have h1 : μ.real (B ∩ A) ≤ μ.real B := measureReal_mono inter_subset_left
  have h2 : μ.real (B ∩ A) ≤ μ.real A := measureReal_mono inter_subset_right
  have h3 : √(μ.real (B ∩ A)) ≤ q*√(√(μ.real A)) := by
    calc √(μ.real (B ∩ A)) = √(√(μ.real (B ∩ A)))*√(√(μ.real (B ∩ A))) := (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
      _ ≤ √(√(μ.real B))*√(√(μ.real A)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)
  refine ⟨le_trans ?_ h3, h3⟩
  have : μ.real (B ∩ A) ≤ 1 := measureReal_le_one
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- **The charge of one place.** -/
theorem charge : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n → ∀ P Q v b ω y : ℝ,
    0 ≤ P → P < Q → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) → 0 < b → 0 < ω → 1 ≤ n*v*ω → y ∈ Icc P Q →
    ∃ c : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ c X) ∧ Integrable c (iidLaw (densLaw f) n) ∧
      (∀ A : Set (Fin n → ℝ), n*∫ X in A, c X ∂iidLaw (densLaw f) n ≤
        C*(1+(v/(n*b^2*ω^3))^4)*(n*b^2*ω^3+v)*√(√((iidLaw (densLaw f) n).real A))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ a β : ℝ, b ≤ |β| → |β| ≤ 4*b →
        3276800*(∫ x in P..Q, (f x - lineAt a β x)^2) ≤ b^2*ω^3 →
        ∀ pick : Rule (List.ofFn X), Greedy (lineAt a β) pick →
        ∀ s t : Cut (List.ofFn X), P ≤ s.x → t.x ≤ Q → s.x + ω ≤ t.x → s.x ≤ y → y < s.x + ω →
          (∀ d ∈ treeOn pick P Q 1, ¬(s.x + ω < d.x ∧ d.x < t.x - ω)) → loss f s [] t ≤ c X := by
  obtain ⟨C1, hC1, H1⟩ := near_cut
  obtain ⟨C2, hC2, H2⟩ := bin_env
  refine ⟨(12288+16*C2)*(1+2*√(√C1)), by positivity,
    fun f g hD n hn P Q v b ω y hP hPQ hQ hv hb hω hnv hy => ?_⟩
  have := hD.prob
  set μ := iidLaw (densLaw f) n
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hv0 : 0 < v := by
    by_contra hc
    have : (n:ℝ)*v*ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hn'.le (not_lt.mp hc)) hω.le
    linarith
  set Z := v/(n*b^2*ω^3) with hZ
  have hZ0 : 0 < Z := by positivity
  have p8 : ∀ j : ℕ, (2:ℝ)^(j+3) = 8*2^j := fun j => by rw [pow_add]; ring
  have p1 : ∀ j : ℕ, (1:ℝ) ≤ 2^j := fun j => one_le_pow₀ (by norm_num)
  have hωl : ∀ j : ℕ, ω ≤ 16*2^j*ω := fun j => le_mul_of_one_le_left hω.le (by linarith [p1 j])
  have hnvl : ∀ l, ω ≤ l → 1 ≤ n*v*l := fun l hl => hnv.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  -- the events
  have hB : ∀ j : ℕ, ∃ B : Set (Fin n → ℝ), MeasurableSet B ∧ √(√(μ.real B)) ≤ √(√C1)*Z^4*(1/8^4)^j ∧
      ∀ X ∉ B, ∀ a β : ℝ, b ≤ |β| → 3276800*(∫ x in P..Q, (f x - lineAt a β x)^2) ≤ b^2*ω^3 →
        ∀ pick : Rule (List.ofFn X), Greedy (lineAt a β) pick → y + (4*2^j-1/2)*ω ≤ Q →
          ∃ c ∈ treeOn pick P Q 1, |c.x - (y + (4*2^j-1/2)*ω)| ≤ 2*2^j*ω := by
    intro j
    have hj := p1 j
    by_cases hpQ : y + (4*2^j-1/2)*ω ≤ Q
    · have hu : ω ≤ 2*2^j*ω := le_mul_of_one_le_left hω.le (by linarith)
      have hjω : ω ≤ 2^j*ω := le_mul_of_one_le_left hω.le hj
      have hy1 := hy.1
      obtain ⟨B, h1, h2⟩ := H1 f g hD n hn P Q v b (2*2^j*ω) (y + (4*2^j-1/2)*ω) hP hPQ hQ hv hb
        (by positivity) (by linarith) (by
          have := hnvl _ hjω
          calc (2:ℝ) ≤ 2*(n*v*(2^j*ω)) := by linarith
            _ = _ := by ring) ⟨by linarith, hpQ⟩
      refine ⟨toMeasurable μ B, measurableSet_toMeasurable _ _, ?_, fun X hX a β hβ hdr pick hp _ => ?_⟩
      · rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
        have e : C1*(v/(n*b^2*(2*2^j*ω)^3))^16 = C1*((Z^4*(1/8^4)^j/8^4)^2)^2 := by
          have : (8:ℝ)^4 ≠ 0 := by norm_num
          have e2 : ((1/8^4:ℝ)^j) = ((1/2^j)^3)^4 := by
            have e3 : (1/2^j:ℝ) = (1/2)^j := by rw [one_div_pow]
            rw [e3, ← pow_mul, ← pow_mul, show j*(3*4) = 12*j by ring, pow_mul]; norm_num
          rw [e2, hZ]; field_simp; norm_num
        rw [e] at h1
        have hz : 0 ≤ Z^4*(1/8^4:ℝ)^j := by positivity
        calc √(√(μ.real B)) ≤ √(√(C1*((Z^4*(1/8^4)^j/8^4)^2)^2)) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h1)
          _ = √(√C1)*(Z^4*(1/8^4)^j/8^4) := by
              rw [Real.sqrt_mul hC1, Real.sqrt_sq (by positivity), Real.sqrt_mul (Real.sqrt_nonneg _),
                Real.sqrt_sq (by positivity)]
          _ ≤ √(√C1)*(Z^4*(1/8^4)^j) :=
              mul_le_mul_of_nonneg_left (div_le_self hz (by norm_num)) (Real.sqrt_nonneg _)
          _ = _ := by ring
      · refine h2 X (fun h => hX (subset_toMeasurable _ _ h)) a β hβ (hdr.trans ?_) pick hp
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hω.le hu 3) (sq_nonneg b)
    · exact ⟨∅, MeasurableSet.empty, by simp; positivity, fun X _ a β _ _ pick _ h => (hpQ h).elim⟩
  choose B b1 b2 b3 using hB
  obtain ⟨c0, d1, d2, d3, d4⟩ := H2 f g hD n hn P Q v b ω y (8*ω) hP hQ hv hω (by linarith) (hnvl _ (by linarith)) hy
  choose c e1 e2 e3 e4 using fun j : ℕ => H2 f g hD n hn P Q v b ω y (16*2^j*ω) hP hQ hv hω (hωl j)
    (hnvl _ (hωl j)) hy
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1/ω) (one_lt_two (α := ℝ))
  have hInt : ∀ j, Integrable ((B j).indicator (c j)) μ := fun j => (e2 j).indicator (b1 j)
  have hsumI : Integrable (fun X => ∑ j ∈ Finset.range N, (B j).indicator (c j) X) μ :=
    integrable_finsetSum _ fun j _ => hInt j
  have hc0 : ∀ j X, 0 ≤ (B j).indicator (c j) X := fun j X => indicator_nonneg (fun X _ => e1 j X) X
  refine ⟨fun X => c0 X + ∑ j ∈ Finset.range N, (B j).indicator (c j) X,
    fun X => add_nonneg (d1 X) (Finset.sum_nonneg fun j _ => hc0 j X), d2.add hsumI, fun A => ?_, ?_⟩
  · set r := √(√(μ.real A)) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    set W := n*b^2*ω^3+v with hW
    have hW0 : 0 < W := by positivity
    have t0 : n*∫ X in A, c0 X ∂μ ≤ (12288+16*C2)*W*r := by
      have h1 := inter_le (μ := μ) A univ (q := 1) (by simp)
      rw [univ_inter, one_mul] at h1
      refine (d3 A).trans ?_
      have e : v*(8*ω)/ω = 8*v := by field_simp
      rw [e]
      have h2 := mul_le_mul_of_nonneg_left h1.1 (by positivity : 0 ≤ 3*n*b^2*(8*ω)^3)
      have h3 := mul_le_mul_of_nonneg_left h1.2 (by positivity : 0 ≤ C2*(8*v))
      have h4 : 0 ≤ (n*b^2*ω^3)*r := by positivity
      have h5 : 0 ≤ v*r := by positivity
      have h6 : 0 ≤ C2*((n*b^2*ω^3)*r) := by positivity
      have h7 : 0 ≤ C2*(v*r) := by positivity
      rw [hW]; nlinarith
    have t1 : ∀ j, n*∫ X in A, (B j).indicator (c j) X ∂μ ≤ (12288+16*C2)*W*(√(√C1)*Z^4)*r*(1/2)^j := by
      intro j
      rw [setIntegral_indicator (b1 j), inter_comm]
      refine (e3 j (B j ∩ A)).trans ?_
      obtain ⟨h1, h2⟩ := inter_le (μ := μ) A (B j) (b2 j)
      have e : v*(16*2^j*ω)/ω = 16*2^j*v := by field_simp
      rw [e]
      set q := √(√C1)*Z^4 with hq
      have hq0 : 0 ≤ q := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3*n*b^2*(16*2^j*ω)^3)
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C2*(16*2^j*v))
      have f1 : ((2:ℝ)^j)^3*(1/8^4)^j ≤ (1/2)^j := by
        rw [← pow_mul, mul_comm j 3, pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have f2 : (2:ℝ)^j*(1/8^4)^j ≤ (1/2)^j := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have g1 := mul_le_mul_of_nonneg_left f1 (by positivity : 0 ≤ 12288*(n*b^2*ω^3)*(q*r))
      have g2 := mul_le_mul_of_nonneg_left f2 (by positivity : 0 ≤ 16*C2*v*(q*r))
      have g3 : 0 ≤ 12288*v*(q*r)*(1/2)^j := by positivity
      have g4 : 0 ≤ 16*C2*(n*b^2*ω^3)*(q*r)*(1/2)^j := by positivity
      calc _ ≤ 3*n*b^2*(16*2^j*ω)^3*(q*(1/8^4)^j*r) + C2*(16*2^j*v)*(q*(1/8^4)^j*r) := add_le_add h3 h4
        _ = 12288*(n*b^2*ω^3)*(q*r)*(((2:ℝ)^j)^3*(1/8^4)^j) + 16*C2*v*(q*r)*((2:ℝ)^j*(1/8^4)^j) := by ring
        _ ≤ 12288*(n*b^2*ω^3)*(q*r)*(1/2)^j + 16*C2*v*(q*r)*(1/2)^j := add_le_add g1 g2
        _ ≤ _ := by rw [hW]; linarith
    rw [integral_add d2.integrableOn hsumI.integrableOn, integral_finsetSum _ fun j _ => (hInt j).integrableOn,
      mul_add, Finset.mul_sum]
    have t2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) => t1 j
    have t3 : ∑ j ∈ Finset.range N, (1/2:ℝ)^j ≤ 2 := by
      have := (summable_geometric_two).sum_le_tsum (Finset.range N) fun j _ => by positivity
      rwa [tsum_geometric_two] at this
    have t4 := mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ (12288+16*C2)*W*(√(√C1)*Z^4)*r)
    refine (add_le_add t0 ((t2.trans_eq (Finset.mul_sum _ _ _).symm).trans t4)).trans ?_
    have g1 : 0 ≤ (12288+16*C2)*W*r*(2*√(√C1)) := by positivity
    have g2 : 0 ≤ (12288+16*C2)*W*r*Z^4 := by positivity
    nlinarith
  · filter_upwards [d4, ae_all_iff.mpr e4] with X hX0 hX a β hβ hβ' hdr pick hp s t hs ht hst hsy hys hfree
    have hdr' : 2*(∫ x in P..Q, (f x - lineAt a β x)^2) ≤ b^2*ω^3/4 := by
      have : 0 ≤ ∫ x in P..Q, (f x - lineAt a β x)^2 := intervalIntegral.integral_nonneg hPQ.le fun x _ => sq_nonneg _
      linarith
    have hsum : ∀ j < N, (B j).indicator (c j) X ≤ ∑ j ∈ Finset.range N, (B j).indicator (c j) X := fun j hj =>
      Finset.single_le_sum (f := fun j => (B j).indicator (c j) X) (fun j _ => hc0 j X) (Finset.mem_range.mpr hj)
    rcases le_or_gt t.x (s.x + 8*ω) with hl | hl
    · exact (hX0 a β hβ' hdr' s t hs ht hst hl hsy hys).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hc0 j X))
    · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := (t.x-s.x)/(8*ω)) (y := 2)
        (by rw [le_div_iff₀ (by positivity)]; linarith) (by norm_num)
      rw [le_div_iff₀ (by positivity)] at hj1
      rw [div_lt_iff₀ (by positivity), pow_succ] at hj2
      have hjω : ω ≤ 2^j*ω := le_mul_of_one_le_left hω.le (p1 j)
      have hjN : j < N := by
        by_contra hc
        have h1 : (2:ℝ)^N ≤ 2^j := pow_le_pow_right₀ (by norm_num) (not_lt.mp hc)
        have h2 : 1 < 2^j*ω := by
          have := hN.trans_le h1
          rwa [div_lt_iff₀ hω] at this
        linarith
      have hXB : X ∈ B j := by
        by_contra hc
        obtain ⟨d, hd, hd2⟩ := b3 j X hc a β hβ hdr pick hp (by linarith)
        have := abs_le.mp hd2
        exact hfree d hd ⟨by linarith [this.1], by linarith [this.2]⟩
      have h1 := hX j a β hβ' hdr' s t hs ht hst (by linarith) hsy hys
      have h2 := hsum j hjN
      rw [indicator_of_mem hXB] at h2
      exact (h1.trans h2).trans (le_add_of_nonneg_left (d1 X))

end GreedyBlock
