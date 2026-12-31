import MenuOrder.Energy
import GridH1.Energy

/-! # Half as many grid cells: the loss grows by a multiple of (nN)^(-1/2) -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral GridH1

variable {f f' : ℝ → ℝ} {σ : ℝ} {n N m : ℕ} {A κ T : ℝ}

theorem chain_le (A : ℝ) (α g : ℕ → ℝ) (hN : 0 < N) :
    chainBase A α g N ≤ opt (base α g) N + (14*var α N + 1/N) := by
  refine le_trans ?_ ((taxed_price A α g hN).trans_eq (add_assoc _ _ _))
  rw [← binSum_self]
  refine binSum_mono fun i j h _ => ?_
  have h1 := len_pos h
  have h2 := osc_nonneg α i j
  have h3 := mark_nonneg A g i
  have h4 := mark_nonneg A g j
  unfold taxed
  have h5 : 0 ≤ 1/((j:ℝ)-i) := by positivity
  have h6 := mul_nonneg h2 (add_nonneg h3 h4)
  linarith

/-- The least loss is of order at most T for every grid with at least T cells. -/
theorem cheap (hD : Dens f f') (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (hTN : T ≤ N) :
    n * ∫ X, gridLoss f X N ∂iidLaw (densLaw f) n ≤ 4 * top f' * T := by
  obtain ⟨D, -, -, hD2, hD3, hD4⟩ := grid_cheap_all hD hT hn hTN
  have hN : 0 < N := by exact_mod_cast (by linarith : (0:ℝ) < N)
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by rw [hn]; positivity)
  rw [← integral_const_mul]
  refine (integral_mono ((integrable_gridLoss hD hn' hN).const_mul _) hD2 fun X => ?_).trans
    (hD3.trans ?_)
  · obtain ⟨C, hC, h⟩ := hD4 X
    rw [← hC.histLoss_cont X hD.cont] at h
    exact (mul_le_mul_of_nonneg_left (gridLoss_le f X hC) n.cast_nonneg).trans h
  · unfold top; nlinarith

/-- Constant of one step. -/
def cst (f' : ℝ → ℝ) (σ : ℝ) : ℝ := 262 * (wid σ * top f') + 58016 * top f' + 28 * ((4*(400*(wid σ * top f'))^2 + 48*cmo f' σ 2 * wid σ +
  clv f' σ (400*(wid σ * top f'))) * top f') + 14 * (1184 * top f' + 2^16 * cbd f' σ) +
  144 * ((1 + 8*(cmo f' σ 3 * top f')) * top f')

/-- Means over the samples for the taxed partition of a grid with N cells, between a multiple of T and a
multiple of n. -/
theorem fine_means (hD : Dens f f') (h1 : ∀ x, 1 < x → f' x = 0) (hN0 : 0 < N) (hmn : (N:ℝ) ≤ wid σ * n)
    (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (hκ : 2^16 * T ≤ N) (hA : A = 400 * (wid σ * top f')) :
    1 ≤ wid σ * nu n N ∧ var (lev f n N) N ≤ 2 * top f' * nu n N ∧
    (∀ X : Fin n → ℝ, chainBase A (lev f n N) (noi f X N) N ≤ n * gridLoss f X N + (14*var (lev f n N) N + 1/N)) ∧
    Integrable (fun X => chainBase A (lev f n N) (noi f X N) N) (iidLaw (densLaw f) n) ∧
    (∫ X, chainBase A (lev f n N) (noi f X N) N ∂iidLaw (densLaw f) n)/(N:ℝ)^2 ≤ 33 * top f' * (wid σ * nu n N) ∧
    ∫ X, ranges A (lev f n N) (noi f X N) N ∂iidLaw (densLaw f) n ≤ 1184 * top f' * nu n N ∧
    Integrable (fun X => weight A (lev f n N) (noi f X N) N) (iidLaw (densLaw f) n) ∧
    ∫ X, weight A (lev f n N) (noi f X N) N ∂iidLaw (densLaw f) n ≤
      (4*A^2 + 48*cmo f' σ 2 * wid σ + clv f' σ A) * (2 * top f' * nu n N) + 1184 * top f' * nu n N +
      2^16 * cbd f' σ * nu n N ∧
    Integrable (fun X => wvar (lev f n N) (far (noi f X N) N) N) (iidLaw (densLaw f) n) ∧
    ∫ X, wvar (lev f n N) (far (noi f X N) N) N ∂iidLaw (densLaw f) n ≤
      (1 + 8*(cmo f' σ 3 * top f')) * (2 * top f' * nu n N) := by
  have hprob := hD.prob
  have hn0 : 0 < n := pos_of_wid hN0 hmn
  have hq := wid_ge σ
  have hT0 : 0 < T := by linarith
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN0
  set κ := √(N/T) with hκd
  have hκ2 : κ^2 = N/T := Real.sq_sqrt (by positivity)
  have hNκ : (N:ℝ) = T*κ^2 := by rw [hκ2]; field_simp
  have hκ8 : 2^8 ≤ κ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hT0]; linarith
  have hκ0 : 0 < κ := by linarith
  have hκ1 : 1 ≤ κ := by linarith
  obtain ⟨L, hL1, hL2⟩ := exists_nat_pow_near hκ1 (show (1:ℝ) < 2^8 by norm_num)
  rw [← pow_mul] at hL1 hL2
  have hL : 1 ≤ L := by
    by_contra h
    rw [show L = 0 by omega] at hL2
    norm_num at hL2 hκ8; linarith
  set ν := nu n N with hν
  have hν0 : 0 < ν := nu_pos hn0 hN0
  have hν1 : 1 ≤ wid σ * ν := by
    have := nu_wide hN0 hmn
    refine (one_le_sq_iff₀ (by positivity)).1 ?_
    rw [mul_pow]
    calc 1 ≤ ν^2 * wid σ := this
      _ ≤ ν^2 * wid σ * wid σ := le_mul_of_one_le_right (by positivity) hq
      _ = _ := by ring
  have hνκ : ν = T/κ := by
    rw [hν, nu, hn, hNκ]
    rw [show T^3/(T*κ^2) = (T/κ)^2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  have hνT : ν ≤ T := by rw [hνκ]; exact div_le_self hT0.le hκ1
  have ht := top_ge f'
  have hA1 : (0:ℝ) ≤ A := by rw [hA]; positivity
  have hc2 := cmo_pos f' σ 2
  have hc3 := cmo_pos f' σ 3
  have hcb := cbd_pos f' σ
  have hcl := clv_pos f' σ hA1
  set α := lev f n N with hα
  have hV := var_nonneg α N
  have hV1 : var α N ≤ 2 * top f' * ν := var_lev hD hN0 h1
  have hE1 : energy α N ≤ 2 * top f' * (ν^2/N) := energy_lev hD hN0 h1
  have hc := hD.cont
  have hz := noi_meas f n N
  -- integrals
  have iF := (integrable_gridLoss hD hn0 hN0).const_mul (n:ℝ)
  have hch (X : Fin n → ℝ) : chainBase A α (noi f X N) N ≤ n * gridLoss f X N +
      (14*var α N + 1/N) := by
    have := grid_opt hc hn0 hN0 X
    have := rest_nonneg hc hn0 hN0 N
    have := chain_le A α (noi f X N) hN0
    linarith
  have ic : Integrable (fun X => chainBase A α (noi f X N) N) (iidLaw (densLaw f) n) := by
    refine (iF.add (integrable_const (14*var α N + 1/N))).mono'
      ((chainBase_meas A α N).comp hz).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (chainBase_nonneg _ _ _ _)]; exact hch X
  have ir := ranges_int (n := n) (f := f) A α N
  obtain ⟨iw, hw⟩ := weight_mean hD hmn hN0 hA hL hL1 hL2
  obtain ⟨iv, hv⟩ := wvar_mean hD hN0 hmn α
  set Ec := ∫ X, chainBase A α (noi f X N) N ∂iidLaw (densLaw f) n with hEc
  set Er := ∫ X, ranges A α (noi f X N) N ∂iidLaw (densLaw f) n with hEr
  set Ew := ∫ X, weight A α (noi f X N) N ∂iidLaw (densLaw f) n with hEw
  set Ev := ∫ X, wvar α (far (noi f X N) N) N ∂iidLaw (densLaw f) n with hEv
  have hEc0 : 0 ≤ Ec := integral_nonneg fun X => chainBase_nonneg _ _ _ _
  have hEr0 : 0 ≤ Er := integral_nonneg fun X => ranges_nonneg _ _ _ _
  have hinv : 1/(N:ℝ) ≤ 1 := by rw [div_le_one hN']; exact hN1
  have b1 : Ec ≤ 33 * top f' * T := by
    have h2 := integral_mono ic (iF.add (integrable_const (14*var α N + 1/N))) hch
    rw [integral_add' iF (integrable_const _), integral_const_mul] at h2
    have h3 := cheap hD hT hn (show T ≤ N by linarith)
    simp only [integral_const, probReal_univ, one_smul] at h2
    have h4 : 2 * top f' * ν ≤ 2 * top f' * T := by gcongr
    have h5 : 2 * 1 ≤ top f' * T := mul_le_mul ht hT zero_le_one (by linarith)
    change Ec ≤ _ at h2
    linarith
  have b2 : κ * Er ≤ 1184 * top f' * ν := by
    set r := ⌈κ^2⌉₊ with hr
    have hr0 : 0 < r := Nat.ceil_pos.2 (by positivity)
    have hr1 : κ^2 ≤ r := Nat.le_ceil _
    have hr2 : (r:ℝ) ≤ 2*κ^2 := by
      have := Nat.ceil_lt_add_one (sq_nonneg κ)
      have : 1 ≤ κ^2 := one_le_pow₀ hκ1
      linarith
    have hr' : (0:ℝ) < r := by exact_mod_cast hr0
    have h2 := integral_mono ir ((ic.const_mul (32/(r:ℝ))).add (integrable_const (32*r*energy α N)))
      fun X => ranges_le A α (noi f X N) hr0 N
    rw [integral_add' (ic.const_mul _) (integrable_const _), integral_const_mul] at h2
    simp only [integral_const, probReal_univ, one_smul] at h2
    change Er ≤ 32/(r:ℝ) * Ec + _ at h2
    have h3 : 32/(r:ℝ) * Ec ≤ 32/κ^2 * (33 * top f' * T) := by gcongr
    have h4 : 32*r*energy α N ≤ 32*(2*κ^2)*(2 * top f' * (ν^2/N)) := by
      refine mul_le_mul (by linarith) hE1 ?_ (by positivity)
      unfold energy; positivity
    calc κ * Er ≤ κ * (32/κ^2 * (33 * top f' * T) + 32*(2*κ^2)*(2 * top f' * (ν^2/N))) :=
          mul_le_mul_of_nonneg_left (by linarith) hκ0.le
      _ = 1184 * top f' * ν := by rw [hνκ, hNκ]; field_simp; ring
  have b3 : Er ≤ 1184 * top f' * ν := (le_mul_of_one_le_left hEr0 hκ1).trans b2
  have b4 : (N:ℝ)/κ^3 = ν := by rw [hνκ, hNκ]; field_simp
  have b5 : Ew ≤ (4*A^2 + 48*cmo f' σ 2 * wid σ + clv f' σ A) * (2 * top f' * ν) + 1184 * top f' * ν +
      2^16 * cbd f' σ * ν := by
    rw [b4] at hw
    have h2 : 48*cmo f' σ 2/ν ≤ 48*cmo f' σ 2 * wid σ := by
      rw [div_le_iff₀ hν0]
      have := mul_le_mul_of_nonneg_left hν1 (show 0 ≤ 48*cmo f' σ 2 by positivity)
      linarith
    have h3 : (4*A^2 + 48*cmo f' σ 2/ν + clv f' σ A) * var α N ≤
        (4*A^2 + 48*cmo f' σ 2 * wid σ + clv f' σ A) * (2 * top f' * ν) := by gcongr
    change Ew ≤ _ + κ * Er + _ at hw
    linarith
  have b6 : Ev ≤ (1 + 8*(cmo f' σ 3 * top f')) * (2 * top f' * ν) :=
    hv.trans (mul_le_mul_of_nonneg_left hV1 (by positivity))
  have b7 : Ec/(N:ℝ)^2 ≤ 33 * top f' * (wid σ * ν) := by
    have hTN : T ≤ N := by linarith
    have : T/(N:ℝ)^2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    calc Ec/(N:ℝ)^2 ≤ 33 * top f' * T/(N:ℝ)^2 := by gcongr
      _ = 33 * top f' * (T/(N:ℝ)^2) := by ring
      _ ≤ 33 * top f' * 1 := by gcongr
      _ ≤ _ := by gcongr
  exact ⟨hν1, hV1, hch, ic, b7, b3, iw, b5, iv, b6⟩

/-- **One step.** -/
theorem fine_step (hD : Dens f f') (h1 : ∀ x, 1 < x → f' x = 0) (hm : 0 < m) (hmn : ((2*m:ℕ):ℝ) ≤ wid σ * n)
    (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (hκ : 2^16 * T ≤ 2*m) :
    n * ∫ X, gridLoss f X m ∂iidLaw (densLaw f) n - n * ∫ X, gridLoss f X (2*m) ∂iidLaw (densLaw f) n ≤
      cst f' σ * nu n (2*m) := by
  have hprob := hD.prob
  obtain ⟨N, hN⟩ : ∃ N, N = 2*m := ⟨_, rfl⟩
  rw [← hN] at hmn ⊢
  have hκ : 2^16 * T ≤ (N:ℝ) := by rw [hN]; push_cast; exact hκ
  have hN0 : 0 < N := by omega
  have hn0 : 0 < n := pos_of_wid hN0 hmn
  have hq := wid_ge σ
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN0
  have hinv : 1/(N:ℝ) ≤ 1 := by rw [div_le_one hN']; exact hN1
  set A := 400 * (wid σ * top f') with hA
  have ht := top_ge f'
  have hc := hD.cont
  obtain ⟨hν1, hV1, hch, ic, b7, b3, iw, b5, iv, b6⟩ := fine_means hD h1 hN0 hmn hT hn hκ hA
  have ir := ranges_int (n := n) (f := f) A (lev f n N) N
  have iF := (integrable_gridLoss hD hn0 hN0).const_mul (n:ℝ)
  have iG := (integrable_gridLoss hD hn0 hm).const_mul (n:ℝ)
  set ν := nu n N with hν
  have hν0 : 0 < ν := nu_pos hn0 hN0
  set α := lev f n N with hα
  set Ec := ∫ X, chainBase A α (noi f X N) N ∂iidLaw (densLaw f) n with hEc
  set Er := ∫ X, ranges A α (noi f X N) N ∂iidLaw (densLaw f) n with hEr
  set Ew := ∫ X, weight A α (noi f X N) N ∂iidLaw (densLaw f) n with hEw
  set Ev := ∫ X, wvar α (far (noi f X N) N) N ∂iidLaw (densLaw f) n with hEv
  -- one sample
  have hs (X : Fin n → ℝ) : n * gridLoss f X m ≤ n * gridLoss f X N + ((14*var α N + 1/N) +
      (4*var α N + (6 * (chainBase A α (noi f X N) N / (N:ℝ)^2) + (14 * weight A α (noi f X N) N +
        (49 * ranges A α (noi f X N) N + 72 * wvar α (far (noi f X N) N) N))))) := by
    have e1 := grid_opt hc hn0 hN0 X
    have e2 := grid_opt_even hc hn0 hm X
    rw [← hN] at e2
    have e3 := round_mean (A := A) (α := α) (far_dom (noi f X N) N) (far_nonneg _ _) hm hN
    have e4 := chain_le A α (noi f X N) hN0
    linarith
  have i5 := (ir.const_mul 49).add (iv.const_mul 72)
  have i4 := (iw.const_mul 14).add i5
  have i3 := ((ic.div_const ((N:ℝ)^2)).const_mul 6).add i4
  have i2 := (integrable_const (4*var α N)).add i3
  have i1 := (integrable_const (14*var α N + 1/(N:ℝ))).add i2
  have h2 := integral_mono iG (iF.add i1) hs
  rw [integral_add' iF i1, integral_add' (integrable_const _) i2, integral_add' (integrable_const _) i3,
    integral_add' ((ic.div_const ((N:ℝ)^2)).const_mul 6) i4, integral_add' (iw.const_mul 14) i5,
    integral_add' (ir.const_mul 49) (iv.const_mul 72)] at h2
  simp only [integral_const_mul, integral_div, integral_const, probReal_univ, one_smul] at h2
  change _ ≤ _ + (_ + (_ + (6*(Ec/(N:ℝ)^2) + (14*Ew + (49*Er + 72*Ev))))) at h2
  have hs1 : 1/(N:ℝ) ≤ top f' * (wid σ * ν) :=
    hinv.trans (one_le_mul_of_one_le_of_one_le (by linarith) hν1)
  have e : cst f' σ * ν = 262 * (top f' * (wid σ * ν)) + 58016 * top f' * ν + 14 *
      ((4*A^2 + 48*cmo f' σ 2 * wid σ + clv f' σ A) * (2 * top f' * ν) + 1184 * top f' * ν + 2^16 * cbd f' σ * ν) +
      72 * ((1 + 8*(cmo f' σ 3 * top f')) * (2 * top f' * ν)) := by unfold cst; rw [← hA]; ring
  rw [e]
  have : 0 < top f' * ν := by positivity
  have : top f' * ν ≤ top f' * (wid σ * ν) := by
    refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hν0.le hq) (by linarith)
  linarith

end OracleCount.MenuOrder
