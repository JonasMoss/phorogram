import MenuOrder.Shove
import MenuOrder.Limit
import MenuOrder.Few

/-! # Grids with more than n cells

`many_step`: from N = 2m cells to m cells the mean loss grows by at most C/N, if N is at least a
multiple of n. `many_cells`: a grid with G cells loses at most C/G against free knots. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral GeneralPilot

variable {f f' : ℝ → ℝ} {n N m : ℕ}

theorem fits_of (hD : Dens f f') (h1 : ∀ x, 1 < x → f' x = 0) (hn : 0 < n)
    (hN : 406 * top f' * n ≤ N) : ∃ R₀, Fits f f' n N R₀ := by
  have ht := top_ge f'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hP : 406 * top f' ≤ (N:ℝ)/n := by rw [le_div_iff₀ hn']; exact hN
  set y := (N:ℝ)/n/(9 * top f') with hy
  have e : y * (9 * top f') = (N:ℝ)/n := by rw [hy]; field_simp
  have hy1 : 45 ≤ y := by rw [hy, le_div_iff₀ (by positivity)]; linarith
  have a1 := Nat.floor_le (show 0 ≤ (y-1)/2 by linarith)
  have a2 := Nat.lt_floor_add_one ((y-1)/2)
  set r := ⌊(y-1)/2⌋₊
  refine ⟨2*r+1, hD, h1, hn, by exact_mod_cast hN', by omega, ?_, ?_, hP⟩
  · rw [← e]; push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [← e]; push_cast
    have := mul_le_mul_of_nonneg_right (show y ≤ 3*(2*(r:ℝ)+1) by linarith)
      (show 0 ≤ 9 * top f' by positivity)
    linarith

theorem mea_scale (f f' : ℝ → ℝ) (N : ℕ) : mea f N = fun l => thk f' * al f f' N l := by
  have := thk_ge f'
  funext l; unfold al; rw [mul_inv_cancel_left₀ (by linarith)]

theorem exc_scale (f f' : ℝ → ℝ) (X : Fin n → ℝ) (N : ℕ) : exc f X N = fun l => thk f' * ga f f' X N l := by
  have := thk_ge f'
  funext l; unfold ga; rw [mul_inv_cancel_left₀ (by linarith)]

/-- **One step.** -/
theorem many_step : ∃ C : ℝ, 0 < C ∧ ∀ (f f' : ℝ → ℝ) (n m : ℕ), Dens f f' → (∀ x, 1 < x → f' x = 0) →
    0 < n → 406 * top f' * n ≤ ((2*m:ℕ):ℝ) →
    ∫ X, gridLoss f X m ∂iidLaw (densLaw f) n - ∫ X, gridLoss f X (2*m) ∂iidLaw (densLaw f) n ≤
      C * thk f' ^ 2 / ((2*m:ℕ):ℝ) := by
  obtain ⟨C, hC, hr⟩ := rule_cost
  refine ⟨C + 1, by positivity, fun f f' n m hD h1 hn hN => ?_⟩
  have hprob := hD.prob
  obtain ⟨R₀, h⟩ := fits_of hD h1 hn hN
  have hm : 0 < m := by have := h.N0; omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < ((2*m:ℕ):ℝ) := by exact_mod_cast h.N0
  have hκ : 0 < thk f' := by have := thk_ge f'; linarith
  set N := 2*m with hNd
  set P := iidLaw (densLaw f) n
  have e1 (X : Fin n → ℝ) : n * gridLoss f X N =
      n/N * (thk f'^2 * opt (base (al f f' N) (ga f f' X N)) N) + rest f n N N := by
    rw [fine_opt hD.cont hn h.N0 X, mea_scale f f', exc_scale f f', ← opt_smul (r := thk f'^2) _ (by positivity)]
    congr 3; funext i j; exact base_scale _ _ _ _ _
  have e2 (X : Fin n → ℝ) : n * gridLoss f X m =
      n/N * (thk f'^2 * opt (fun i j => base (al f f' N) (ga f f' X N) (2*i) (2*j)) m) + rest f n N N := by
    rw [fine_opt_even hD.cont hn hm X, mea_scale f f', exc_scale f f', ← opt_smul (r := thk f'^2) _ (by positivity)]
    congr 3; funext i j; exact base_scale _ _ _ _ _
  set q : ℝ := n/N * thk f'^2 with hq
  have hq0 : 0 < q := by positivity
  have iF := (integrable_gridLoss hD hn h.N0).const_mul (n:ℝ)
  have iG := (integrable_gridLoss hD hn hm).const_mul (n:ℝ)
  have iR := opt_rul_int (f' := f') hD hn h.N0 (∅ : Finset ℕ)
  have ib : Integrable (fun X => opt (base (al f f' N) (ga f f' X N)) N) P := by
    have : (fun X : Fin n → ℝ => opt (base (al f f' N) (ga f f' X N)) N) =
        fun X => q⁻¹ * (n * gridLoss f X N - rest f n N N) := by
      funext X; rw [e1 X, hq]; field_simp; ring
    rw [this]; exact (iF.sub (integrable_const _)).const_mul _
  have h2 := integral_mono_ae iG (((iR.add (integrable_const (1:ℝ))).const_mul q).add
    (integrable_const (rest f n N N))) ((unit_ae hD n).mono fun X hX => by
      have := mul_le_mul_of_nonneg_left (shove hD hn hm hNd h1 hX) hq0.le
      change n * gridLoss f X m ≤ q * (opt (rul f f' ∅ X N) N + 1) + rest f n N N
      rw [e2 X]
      refine add_le_add (le_trans (le_of_eq ?_) this) le_rfl
      rw [hq]; ring)
  have h3 : ∫ X, n * gridLoss f X N ∂P = q * ∫ X, opt (base (al f f' N) (ga f f' X N)) N ∂P + rest f n N N := by
    have : (fun X : Fin n → ℝ => n * gridLoss f X N) =
        fun X => q * opt (base (al f f' N) (ga f f' X N)) N + rest f n N N := by
      funext X; rw [e1 X, hq]; ring
    rw [this, integral_add (ib.const_mul _) (integrable_const _), integral_const_mul]; simp
  rw [integral_add' ((iR.add (integrable_const (1:ℝ))).const_mul q) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_add' iR (integrable_const _)] at h2
  rw [integral_const_mul] at h3
  simp only [integral_const, probReal_univ, one_smul] at h2
  have h4 := mul_le_mul_of_nonneg_left (hr f f' n N R₀ h) hq0.le
  have h5 : n * (∫ X, gridLoss f X m ∂P - ∫ X, gridLoss f X N ∂P) ≤ n * ((C+1) * thk f'^2/N) := by
    have e : n * ((C+1) * thk f'^2/N) = q * (C+1) := by rw [hq]; ring
    rw [e, mul_sub, h3]; linarith
  exact le_of_mul_le_mul_left h5 hn'

/-- **More than n cells.** -/
theorem many_cells : ∃ C : ℝ, 0 < C ∧ ∀ (f f' : ℝ → ℝ) (n G : ℕ), Dens f f' → (∀ x, 1 < x → f' x = 0) →
    0 < n → 406 * top f' * n ≤ (G:ℝ) →
    ∫ X, gridLoss f X G ∂iidLaw (densLaw f) n - ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n ≤
      C * thk f' ^ 2 / G := by
  obtain ⟨C, hC, hs⟩ := many_step
  refine ⟨C, hC, fun f f' n G hD h1 hn hG => ?_⟩
  have ht := top_ge f'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hG
  have hG0 : 0 < G := by exact_mod_cast hG'
  have h2 (j : ℕ) : ∫ X, gridLoss f X G ∂iidLaw (densLaw f) n -
      ∫ X, gridLoss f X (2^j*G) ∂iidLaw (densLaw f) n ≤ C * thk f' ^ 2 / G * (1 - (1/2)^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      have e : 2^(j+1)*G = 2*(2^j*G) := by ring
      have h3 := hs f f' n (2^j*G) hD h1 hn (by push_cast; nlinarith)
      rw [← e] at h3
      have e2 : C * thk f' ^ 2 / ((2^(j+1)*G : ℕ):ℝ) = C * thk f' ^ 2 / G * (1/2)^(j+1) := by
        push_cast; rw [one_div, inv_pow]; field_simp
      rw [e2] at h3
      have e3 : ((1:ℝ)/2)^j = 2 * (1/2)^(j+1) := by rw [pow_succ]; ring
      rw [e3] at ih
      linarith
  have hlim : Tendsto (fun j => 2^j*G) atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.lt_two_pow_self.le).trans (Nat.le_mul_of_pos_right _ hG0)) tendsto_id
  refine le_of_tendsto (tendsto_const_nhds.sub (mean_to_free hD hn hlim fun j => by positivity))
    (Eventually.of_forall fun j => (h2 j).trans ?_)
  have : (0:ℝ) < (1/2)^j := by positivity
  exact mul_le_of_le_one_right (by positivity) (by linarith)

end OracleCount.MenuOrder
