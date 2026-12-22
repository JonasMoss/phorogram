module

public import GridCounts.LowerCoarse
public import GridCounts.UpperMean

/-! The two-sided theorem: for n^{1/3} ≤ G ≤ n^{3/4} the numbers of occupied
bins of all minimizers on the uniform grid with G cells are of order
n^{4/15} G^{1/5} in mean, and at least of that order in probability.
For G of order n^{5/12} this is n^{7/20}. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

/-- For every δ > 0 there is c > 0 such that, for large n and every admissible
grid, all minimizers have at least c n^{4/15} G^{1/5} occupied bins with
probability at least 1-δ. The constant c depends on δ. -/
theorem grid_min_lower_prob {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    (iidLaw linearLaw n).real {X | gridMinCount G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ := by
  obtain ⟨c₁,D,hc₁,hD,hcoarse⟩ := grid_min_coarse hδ
  obtain ⟨A,hA,hsmall⟩ := small_grid_lower D hD
  let c₂ := √(δ/(12*A))/(2*D)
  have hc₂ : 0 < c₂ := by unfold c₂; positivity
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hcoarse,ht.eventually_ge_atTop (max 16 (2/√(δ/(12*A))))] with n hco hn' G hG hGn
  obtain ⟨hT,hTb⟩ := max_le_iff.mp hn'
  obtain ⟨_,hn,_⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ)
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hG4 : (G:ℝ)^4 ≤ (n:ℝ)^3 := by
    calc _ ≤ ((n:ℝ)^(3/4:ℝ))^4 := by gcongr
      _ = _ := by rw [← rpow_mul_natCast (by positivity),← rpow_natCast]; norm_num
  have hJ0 : 0 ≤ gridOrder n G := gridOrder_nonneg
  change (iidLaw linearLaw n).real {X | gridMinCount G X < min c₁ c₂*gridOrder n G} ≤ δ
  have hmono {c : ℝ} (hc : min c₁ c₂ ≤ c) :
      (iidLaw linearLaw n).real {X | gridMinCount G X < min c₁ c₂*gridOrder n G} ≤
        (iidLaw linearLaw n).real {X | gridMinCount G X < c*gridOrder n G} :=
    measureReal_mono (fun X hX => lt_of_lt_of_le hX (mul_le_mul_of_nonneg_right hc hJ0)) (measure_ne_top _ _)
  rcases le_total (D*T) G with h|h
  · exact (hmono (min_le_left _ _)).trans (hco G h hG4)
  refine (hmono (min_le_right _ _)).trans ?_
  have hJT : gridOrder n G ≤ D*T := by
    have hsq := gridOrder_sq hn1 hG0 hT' hn
    have hq5 := criticalSize_pow (n := n) (G := G)
    have hq := criticalSize_pos hn1 hG0
    have hq1 : 1 ≤ criticalSize n G := by
      refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hq.le ?_
      rw [hq5,one_pow,one_le_div hn0,hn]
      gcongr
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    calc gridOrder n G^2 ≤ gridOrder n G^2*criticalSize n G := le_mul_of_one_le_right (sq_nonneg _) hq1
      _ = T*G := hsq
      _ ≤ T*(D*T) := by gcongr
      _ = D*T^2 := by ring
      _ ≤ D^2*T^2 := by gcongr; nlinarith
      _ = _ := by ring
  have hG3 : 3 ≤ G := by
    have : (3:ℝ) ≤ G := by linarith
    exact_mod_cast this
  have hGn2 : 2*G ≤ n := by
    by_contra! hlt
    have h' : (n:ℝ) < 2*G := by exact_mod_cast hlt
    have h2 : (n:ℝ)^4 < (2*G)^4 := by gcongr
    have h3 : (4096:ℝ) ≤ n := by
      rw [hn]
      calc (4096:ℝ) = 16^3 := by norm_num
        _ ≤ T^3 := by gcongr
    have h4 : (4096:ℝ)*n^3 ≤ n^4 := by
      calc _ ≤ (n:ℝ)*n^3 := by gcongr
        _ = _ := by ring
    have h5 : (0:ℝ) < n^3 := by positivity
    linarith
  obtain ⟨Y,hYi,hY0,hYm,hYa⟩ := hsmall n G T hG3 hGn2 hT' hn hG h
  set u := √(δ/(12*A)) with hu
  have hu0 : 0 < u := by positivity
  have hu2 : u^2 = δ/(12*A) := sq_sqrt (by positivity)
  have hP : (0:ℝ) < A*T/δ := by positivity
  let P := iidLaw linearLaw n
  have h1 : P.real {X | gridMinCount G X < c₂*gridOrder n G} ≤ P.real {X | A*T/δ ≤ Y X} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hYa] with X hX hlt
    by_contra hnot
    have h2 : Y X < A*T/δ := not_le.mp hnot
    have hM := gridMinCount_nonneg G X
    have h3 : (T*u)^2 ≤ (gridMinCount G X + 1)^2 := by
      have h4 : T^3 ≤ 12*(gridMinCount G X + 1)^2*(A*T/δ) := hX.trans (by gcongr)
      rw [mul_pow,hu2]
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 12*A*T/δ)
      calc T^2*(δ/(12*A))*(12*A*T/δ) = T^3 := by field_simp
        _ ≤ _ := h4
        _ = _ := by ring
    have h5 := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) h3
    have h6 : 2 ≤ T*u := by rwa [div_le_iff₀ hu0] at hTb
    have h7 : c₂*gridOrder n G ≤ T*u/2 := by
      calc _ ≤ c₂*(D*T) := by gcongr
        _ = _ := by unfold c₂; rw [← hu]; field_simp
    have h8 : gridMinCount G X < c₂*gridOrder n G := hlt
    linarith
  have h2 : A*T/δ*P.real {X | A*T/δ ≤ Y X} ≤ ∫ X, Y X ∂P :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hY0) hYi _
  refine h1.trans (le_of_mul_le_mul_left ?_ hP)
  calc _ ≤ A*T := h2.trans hYm
    _ = _ := by field_simp

/-- Anything of smaller order than n^{4/15} G^{1/5} is exceeded with
probability tending to one. -/
theorem grid_min_lower_tendsto {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0)) {G : ℕ → ℕ}
    (hG : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ G n ∧ (G n:ℝ) ≤ (n:ℝ)^(3/4:ℝ)) :
    Tendsto (fun n : ℕ => (iidLaw linearLaw n).real
      {X | gridMinCount (G n) X < u n*((n:ℝ)^(4/15:ℝ)*(G n:ℝ)^(1/5:ℝ))}) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨c,hc,h⟩ := grid_min_lower_prob (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h.and hG).and (hu.eventually_le_const hc))
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨⟨h1,h2,h3⟩,h4⟩ := hN n hn.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt ((measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)).trans (h1 (G n) h2 h3)) (half_lt_self hε)
  exact lt_of_lt_of_le hX (mul_le_mul_of_nonneg_right h4 (by positivity))

/-- **The order of the number of bins on a uniform grid.** -/
theorem grid_count_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) ≤ ∫ X, gridMinCount G X ∂iidLaw linearLaw n ∧
    ∫ X, gridMinCount G X ∂iidLaw linearLaw n ≤ ∫ X, gridMaxCount G X ∂iidLaw linearLaw n ∧
    ∫ X, gridMaxCount G X ∂iidLaw linearLaw n ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) := by
  obtain ⟨c,hc,hlow⟩ := grid_min_lower_prob (δ := 1/2) (by norm_num)
  obtain ⟨C,hC,hup⟩ := grid_max_upper
  refine ⟨c/2,C,by positivity,hC,?_⟩
  filter_upwards [hlow,eventually_ge_atTop 4096] with n hl hn G hG hGn
  refine ⟨?_,integral_mono (gridMinCount_integrable n G) (gridMaxCount_integrable n G)
    fun X => gridMinCount_le_gridMaxCount G X,hup n G hn hG hGn⟩
  let P := iidLaw linearLaw n
  let x := c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))
  have hx : 0 ≤ x := by unfold x; positivity
  have h1 : P.real {X | gridMinCount G X < x} ≤ 1/2 := hl G hG hGn
  have h2 : x*P.real {X | x ≤ gridMinCount G X} ≤ ∫ X, gridMinCount G X ∂P :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (gridMinCount_nonneg G)) (gridMinCount_integrable n G) _
  have h3 : 1 ≤ P.real {X | gridMinCount G X < x} + P.real {X | x ≤ gridMinCount G X} := by
    have : (univ : Set (Fin n → ℝ)) = {X | gridMinCount G X < x} ∪ {X | x ≤ gridMinCount G X} := by
      ext X; simp [lt_or_ge]
    calc 1 = P.real univ := (probReal_univ).symm
      _ ≤ _ := by rw [this]; exact measureReal_union_le _ _
  calc c/2*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) = x*(1/2) := by unfold x; ring
    _ ≤ x*P.real {X | x ≤ gridMinCount G X} := mul_le_mul_of_nonneg_left (by linarith) hx
    _ ≤ _ := h2

/-- **The exponent 7/20.** For grids with between a n^{5/12} and b n^{5/12}
cells the mean number of occupied bins is of order n^{7/20}. -/
theorem grid_count_seven_twentieths {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      a*(n:ℝ)^(5/12:ℝ) ≤ G → (G:ℝ) ≤ b*(n:ℝ)^(5/12:ℝ) →
      c*(n:ℝ)^(7/20:ℝ) ≤ ∫ X, gridMinCount G X ∂iidLaw linearLaw n ∧
      ∫ X, gridMinCount G X ∂iidLaw linearLaw n ≤ ∫ X, gridMaxCount G X ∂iidLaw linearLaw n ∧
      ∫ X, gridMaxCount G X ∂iidLaw linearLaw n ≤ C*(n:ℝ)^(7/20:ℝ) := by
  obtain ⟨c,C,hc,hC,h⟩ := grid_count_order
  refine ⟨c*a^(1/5:ℝ),C*b^(1/5:ℝ),by positivity,by positivity,?_⟩
  have h12 : Tendsto (fun n : ℕ => (n:ℝ)^(1/12:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).comp tendsto_natCast_atTop_atTop
  have h13 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h,h12.eventually_ge_atTop (1/a),h13.eventually_ge_atTop b,eventually_gt_atTop 0]
    with n hn h1 h2 hn0 G hG1 hG2
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have k1 : (n:ℝ)^(1/3:ℝ) ≤ G := by
    refine le_trans ?_ hG1
    have e : (n:ℝ)^(5/12:ℝ) = (n:ℝ)^(1/12:ℝ)*(n:ℝ)^(1/3:ℝ) := by rw [← rpow_add hn']; norm_num
    rw [e]
    have : 1 ≤ a*(n:ℝ)^(1/12:ℝ) := by rw [div_le_iff₀ ha] at h1; linarith
    calc (n:ℝ)^(1/3:ℝ) = 1*(n:ℝ)^(1/3:ℝ) := (one_mul _).symm
      _ ≤ a*(n:ℝ)^(1/12:ℝ)*(n:ℝ)^(1/3:ℝ) := by gcongr
      _ = _ := by ring
  have k2 : (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) := by
    refine hG2.trans ?_
    have e : (n:ℝ)^(3/4:ℝ) = (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(5/12:ℝ) := by rw [← rpow_add hn']; norm_num
    rw [e]; gcongr
  have e (x : ℝ) (hx : 0 < x) : (n:ℝ)^(4/15:ℝ)*(x*(n:ℝ)^(5/12:ℝ))^(1/5:ℝ) = x^(1/5:ℝ)*(n:ℝ)^(7/20:ℝ) := by
    rw [mul_rpow hx.le (by positivity),← rpow_mul hn'.le,mul_left_comm,← rpow_add hn']
    norm_num
  obtain ⟨r1,r2,r3⟩ := hn G k1 k2
  refine ⟨le_trans ?_ r1,r2,r3.trans ?_⟩
  · rw [mul_assoc,← e a ha]
    gcongr
  · rw [mul_assoc C,← e b hb]
    gcongr

end OracleCount
