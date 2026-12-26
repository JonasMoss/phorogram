module

public import PilotFine.Few
public import PilotFine.NoiseSum
public import GridH1.VisitGood

/-! # Leaf sums over blocks chosen by the data

`few_sum_total` for the leaves inside a set of blocks. The set may depend on the sample, only its
share μ among the blocks is fixed. At depth j such leaves are at most (21/20)^j D and at most
μ 2^j D in number, and high moments of the factors of the windows then give the gain μ^(3/20).
This is the Hölder step of 4.1 in `grid-pilots.md`. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open GridH1

theorem block_level {T μ D : ℝ} (hT : 0 ≤ T) (hμ : 0 < μ) (hD : 0 ≤ D) (j : ℕ) {N : ℕ}
    (v : Fin N → ℝ) (h0 : ∀ i, 0 ≤ v i) (s : Finset (Fin N))
    (hs : (s.card : ℝ) ≤ (21/20:ℝ)^j*D) (hs' : (s.card : ℝ) ≤ μ*2^j*D) :
    (∑ i ∈ s, T/√((2:ℝ)^j)*v i) ≤
      T*μ^(3/20:ℝ)*(9/10:ℝ)^j*(D + μ^(17/20:ℝ)*((∑ i, v i^21)/(2:ℝ)^j)) := by
  set u := (2:ℝ)^j with hu
  have hu0 : 0 < u := by positivity
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  set y := μ*u
  have hy : 0 < y := by positivity
  have hρ : 1 ≤ (21/20:ℝ)^j := one_le_pow₀ (by norm_num)
  set ρ := (21/20:ℝ)^j
  have hsu : 0 < √u := sqrt_pos.mpr hu0
  have hcard : (s.card:ℝ) ≤ ρ*D*y^(1/5:ℝ) := by
    rcases le_total 1 y with h | h
    · exact hs.trans (le_mul_of_one_le_right (by positivity) (one_le_rpow h (by norm_num)))
    · have h1 := rpow_le_rpow_of_exponent_ge hy h (show (1/5:ℝ) ≤ 1 by norm_num)
      rw [rpow_one] at h1
      calc (s.card:ℝ) ≤ 1*(y*D) := by rw [one_mul]; exact hs'
        _ ≤ ρ*(y^(1/5:ℝ)*D) := by gcongr
        _ = _ := by ring
  set a := u^(1/20:ℝ)*μ^(-(1/20):ℝ)
  have ha : 0 < a := by positivity
  have ha20 : a^20 = u/μ := by
    simp only [a]
    rw [mul_pow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul hu0.le, ← rpow_mul hμ.le]
    norm_num
    rw [rpow_neg_one, div_eq_mul_inv]
  have hroot : u^(1/4:ℝ)/√u*ρ ≤ (9/10:ℝ)^j := by
    have h1 : (2:ℝ)^(1/4:ℝ)/√2 ≤ 6/7 := by
      have h2 : ((2:ℝ)^(1/4:ℝ))^2 = √2 := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num), sqrt_eq_rpow]; norm_num
      have h3 : 0 < (2:ℝ)^(1/4:ℝ) := by positivity
      rw [← h2, sq, div_mul_cancel_left₀ h3.ne', inv_le_comm₀ h3 (by norm_num)]
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) h3.le ?_
      rw [← rpow_natCast ((2:ℝ)^(1/4:ℝ)), ← rpow_mul (by norm_num)]
      norm_num
    have e1 : u^(1/4:ℝ) = ((2:ℝ)^(1/4:ℝ))^j := by
      rw [hu, ← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_mul (by norm_num),
        mul_comm]
    have e2 : √u = √2^j := by
      rw [hu, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num),
        ← rpow_mul (by norm_num), mul_comm]
    rw [e1, e2, ← div_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ j
    calc _ ≤ 6/7*(21/20:ℝ) := by gcongr
      _ = _ := by norm_num
  have h1 : (s.card:ℝ)*a/√u ≤ μ^(3/20:ℝ)*(9/10:ℝ)^j*D := by
    have e : y^(1/5:ℝ)*a = u^(1/4:ℝ)*μ^(3/20:ℝ) := by
      simp only [y, a]
      rw [mul_rpow hμ.le hu0.le]
      calc _ = (u^(1/5:ℝ)*u^(1/20:ℝ))*(μ^(1/5:ℝ)*μ^(-(1/20):ℝ)) := by ring
        _ = _ := by rw [← rpow_add hu0, ← rpow_add hμ]; norm_num
    calc _ ≤ ρ*D*y^(1/5:ℝ)*a/√u := by gcongr
      _ = μ^(3/20:ℝ)*(u^(1/4:ℝ)/√u*ρ)*D := by rw [mul_assoc (ρ*D), e]; ring
      _ ≤ _ := by gcongr
  have h2 : 1/(√u*a^20) ≤ μ^(3/20:ℝ)*(9/10:ℝ)^j*(μ^(17/20:ℝ)/u) := by
    have h3 : 1/√u ≤ (9/10:ℝ)^j := by
      refine le_trans ?_ hroot
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hsu.le
      exact one_le_mul_of_one_le_of_one_le (one_le_rpow hu1 (by norm_num)) hρ
    have e : μ^(3/20:ℝ)*μ^(17/20:ℝ) = μ := by rw [← rpow_add hμ]; norm_num
    rw [ha20]
    calc _ = 1/√u*(μ/u) := by field_simp
      _ ≤ (9/10:ℝ)^j*(μ/u) := by gcongr
      _ = (9/10:ℝ)^j*(μ^(3/20:ℝ)*μ^(17/20:ℝ)/u) := by rw [e]
      _ = _ := by ring
  have hV : 0 ≤ ∑ i, v i^21 := Finset.sum_nonneg fun i _ => by have := h0 i; positivity
  calc _ ≤ ∑ i ∈ s, T/√u*(a + v i^21/a^20) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (young_power (h0 i) ha 20) (by positivity)
    _ = T/√u*(s.card*a + (∑ i ∈ s, v i^21)/a^20) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_div]
    _ ≤ T/√u*(s.card*a + (∑ i, v i^21)/a^20) := by
        gcongr
        · exact fun i _ _ => by have := h0 i; positivity
        · exact Finset.subset_univ s
    _ = T*((s.card:ℝ)*a/√u) + T*((∑ i, v i^21)*(1/(√u*a^20))) := by field_simp
    _ ≤ T*(μ^(3/20:ℝ)*(9/10:ℝ)^j*D) +
        T*((∑ i, v i^21)*(μ^(3/20:ℝ)*(9/10:ℝ)^j*(μ^(17/20:ℝ)/u))) := by gcongr
    _ = _ := by ring

/-- One integrable variable for the leaves in every set of blocks of share at most μ. -/
theorem block_sum_total {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T A M μ : ℝ} {m : ℕ} {B : ℕ → ℕ} {K : ∀ j, Fin (B j) → Ω → ℝ} {D : Ω → ℝ}
    (hT : 0 ≤ T) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (h0 : ∀ j < m, ∀ i w, 0 ≤ K j i w)
    (hi : ∀ j < m, ∀ i, Integrable (fun w => K j i w^21) P)
    (h4 : ∀ j < m, (∑ i, ∫ w, K j i w^21 ∂P) ≤ M*T*2^j)
    (hd0 : ∀ w, 0 ≤ D w) (hdi : Integrable D P) (ha : (∫ w, D w ∂P) ≤ A*T)
    (hAM : 0 ≤ (A+M)*T) :
    ∃ U : Ω → ℝ, Integrable U P ∧ (∀ w, 0 ≤ U w) ∧
      (∫ w, U w ∂P) ≤ 10*(A+M)*T^2*μ^(3/20:ℝ) ∧
      ∀ w, ∀ s : ∀ j, Finset (Fin (B j)), (∀ j < m, ((s j).card : ℝ) ≤ (21/20:ℝ)^j*D w) →
        (∀ j < m, ((s j).card : ℝ) ≤ μ*2^j*D w) →
        (∑ j ∈ Finset.range m, ∑ i ∈ s j, T/√((2:ℝ)^j)*K j i w) ≤ U w := by
  let Y (j : ℕ) (w : Ω) := (∑ i, K j i w^21)/(2:ℝ)^j
  let Z (j : ℕ) (w : Ω) := T*μ^(3/20:ℝ)*(9/10:ℝ)^j*(D w + Y j w)
  have hμ' : 0 < μ^(3/20:ℝ) := by positivity
  have hy (j : ℕ) (hj : j < m) : Integrable (Y j) P :=
    (integrable_finsetSum Finset.univ (fun i _ => hi j hj i)).div_const _
  have hz (j : ℕ) (hj : j ∈ Finset.range m) : Integrable (Z j) P :=
    (hdi.add (hy j (Finset.mem_range.mp hj))).const_mul _
  have hY (j : ℕ) (hj : j < m) : (∫ w, Y j w ∂P) ≤ M*T := by
    unfold Y
    rw [integral_div, integral_finsetSum _ (fun i _ => hi j hj i)]
    exact (div_le_iff₀ (by positivity)).mpr (h4 j hj)
  have hY0 (j : ℕ) (hj : j < m) (w : Ω) : 0 ≤ Y j w :=
    div_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (h0 j hj i w) _) (by positivity)
  refine ⟨fun w => ∑ j ∈ Finset.range m, Z j w, integrable_finsetSum _ hz, fun w => ?_, ?_, ?_⟩
  · refine Finset.sum_nonneg fun j hj => ?_
    have h1 := hd0 w
    have h2 := hY0 j (Finset.mem_range.mp hj) w
    positivity
  · have hgeo : (∑ j ∈ Finset.range m, (9/10:ℝ)^j) ≤ 10 := by
      linarith only [geom_sum_mul (9/10:ℝ) m, show (0:ℝ) ≤ (9/10:ℝ)^m by positivity]
    rw [integral_finsetSum _ hz]
    calc _ ≤ ∑ j ∈ Finset.range m, T*μ^(3/20:ℝ)*(9/10:ℝ)^j*((A+M)*T) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          unfold Z
          rw [integral_const_mul, integral_add hdi (hy j hj')]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [hY j hj']
      _ = (∑ j ∈ Finset.range m, (9/10:ℝ)^j)*(T*μ^(3/20:ℝ)*((A+M)*T)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 10*(T*μ^(3/20:ℝ)*((A+M)*T)) := mul_le_mul_of_nonneg_right hgeo (by positivity)
      _ = _ := by ring
  · intro w s hs hs'
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    refine (block_level hT hμ (hd0 w) j (fun i => K j i w) (fun i => h0 j hj' i w) (s j)
      (hs j hj') (hs' j hj')).trans ?_
    change _ ≤ T*μ^(3/20:ℝ)*(9/10:ℝ)^j*(D w + Y j w)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    exact mul_le_of_le_one_left (hY0 j hj' w) (rpow_le_one hμ.le hμ1 (by norm_num))

/-- The factor of one window with all its cells: the time in the tube, with high moments. -/
theorem node_all : ∃ M : ℝ, 0 ≤ M ∧ ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ (n d j : ℕ) (i : Fin (2^(d+j))), 0 < n → width (d+j) ≤ 1/2 → 1 ≤ (n:ℝ)*width (d+j) →
    ∃ K : (Fin n → ℝ) → ℝ, (∀ X, 1 ≤ K X) ∧
      Integrable (fun X => K X^21) (iidLaw (densLaw f) n) ∧
      (∫ X, K X^21 ∂iidLaw (densLaw f) n) ≤ M ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ u, HasEnergyOn u 0 1 1 →
        ∀ r ∈ Icc (1/√((n:ℝ)*width (d+j))) 1,
        volume.real (timeTubeSet (preState (1/√((n:ℝ)*width (d+j)))
            (windowJumps (left (d+j) i) (width (d+j)) (times f X))) u r) ≤ K X*r := by
  obtain ⟨M, hM⟩ := rare_window (β := 0) le_rfl (by norm_num)
  refine ⟨|M 21|, abs_nonneg _, fun {f g} hf n d j i hn hhalf hnb => ?_⟩
  have hwj := width_pos (d+j)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hab : left (d+j) i + width (d+j) ≤ 1 := by
    have := right_le (d := d+j) i.isLt
    linarith [right_sub_left (d+j) i]
  obtain ⟨R, -, hR1, hR, hRa⟩ := hM f g hf n hn (left (d+j) i) (width (d+j))
    (1/√((n:ℝ)*width (d+j))) 1 (left_nonneg _ _) hwj hab hhalf (by positivity)
    ((div_le_one (by positivity)).mpr (one_le_sqrt.mpr hnb))
    (by rw [div_pow, sq_sqrt (by positivity)]; field_simp)
    (by rw [div_pow, sq_sqrt (by positivity), one_pow, div_le_one (by positivity)]; exact hnb)
    le_rfl univ (by rw [univ_inter]; simp)
  refine ⟨R, hR1, (hR 21).1, (hR 21).2.trans (le_abs_self _), ?_⟩
  filter_upwards [hRa] with X hX u hu r hr
  have := hX u hu r hr
  rwa [univ_inter, Real.rpow_zero, mul_one] at this

end OracleCount.PilotFine
