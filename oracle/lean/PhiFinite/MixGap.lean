module

public import PhiFinite.MixPrice
public import PhiFinite.LawSum
import Mathlib.Tactic

/-! # The two ends of the interpolation

Section 9.1 of `oracle/notes/phi-law-finite.md`. If all odd points are forbidden, the chain is one
on the mesh of width 2δ. `dgap_cost`: the difference of the mean costs with all and without any
forbidden point is `dgap`, up to the price. -/

open MeasureTheory Set Filter
open scoped Topology
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {S : Set ℕ} {m M : ℕ}

/-- A chain with even points only is a chain on the coarse mesh. -/
theorem opt_even (c : ℕ → ℕ → ℝ) (m : ℕ) (h : ∀ k ∈ pts c m, Even k) :
    opt (fun i j => c (2*i) (2*j)) (m/2) ≤ opt c m := by
  revert h
  induction m using chain_ind c with
  | h0 => intro _; simp [opt_zero]
  | hs m hm ih =>
    intro h
    rw [pts_pos c hm] at h
    have h1 := prev_lt c hm
    have h2 := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    obtain ⟨a, ha⟩ := h m (Finset.mem_insert_self _ _)
    obtain ⟨d, hd⟩ := h (prev c m) (Finset.mem_insert_of_mem (pts_self c _))
    have h3 := opt_le (fun i j => c (2*i) (2*j)) (show prev c m / 2 < m / 2 by omega)
    simp only [show 2 * (prev c m / 2) = prev c m by omega, show 2 * (m/2) = m by omega] at h3
    rw [opt_prev c hm]
    linarith

theorem base_le_fin (hδ : 0 < δ) (he : 0 < e) {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (g : ℕ → ℝ)
    {i j : ℕ} (h : i < j) : baseCost (δ*√δ) g i j ≤ finCost δ e b g i j := by
  have hn := len_pos h
  have f1 := flagF_nonneg g i
  have f2 := flagF_nonneg g j
  have h1 : 0 ≤ √e * (δ * √δ) * ((j:ℝ) - i) * (flagF g i + flagF g j) := by positivity
  have h2 : 0 ≤ e / ((j:ℝ) - i) := by positivity
  have h3 := hb j
  unfold finCost
  linarith

theorem unit_sq (hδ : 0 < δ) : (δ*√δ)^2 = δ^3 := by rw [mul_pow, Real.sq_sqrt hδ.le]; ring

/-- No point is forbidden: the mean cost on the fine mesh, up to the price. -/
theorem mean_fine (hδ : 0 < δ) (he : 0 < e) (hM : 0 < M) :
    modelRisk 1 1 δ M ≤ meanCost δ e ∅ M ∧
      meanCost δ e ∅ M ≤ modelRisk 1 1 δ M + (6*√(e*δ)*(δ*M) + e/M) := by
  have h1 : Integrable (cost δ e ∅ M) gaussLaw := chain_integrable δ e hδ he ∅ M
  have h2 := baseOpt_integrable (unit_sq hδ) M
  have hb (g : ℕ → ℝ) : ∀ k, 0 ≤ wall δ e ∅ M g k := wall_nonneg hδ he g
  rw [risk_fine (unit_sq hδ) M]
  constructor
  · exact integral_mono h2 h1 fun g => opt_mono fun i j h _ => base_le_fin hδ he (hb g) g h
  · have h3 := integral_mono h1 (h2.add (integrable_const (6*√(e*δ)*(δ*M) + e/M))) fun g => by
      have h4 := price_base hδ he (hb g) g hM
      have h5 (k : ℕ) : wall δ e ∅ M g k = 0 := wall_zero δ e M g (notMem_empty k)
      simp only [h5, add_zero] at h4
      simp only [Pi.add_apply, cost]
      linarith
    rw [integral_add' h2 (integrable_const _)] at h3
    simpa [meanCost] using h3

/-- All odd points are forbidden: the mean cost on the coarse mesh, up to the price. -/
theorem mean_coarse_all (hδ : 0 < δ) (he : 0 < e) (hS : ∀ k ∈ S, Odd k)
    (hS' : ∀ k < 2*m, Odd k → k ∈ S) (hm : 0 < m) :
    modelRisk 1 1 (2*δ) m ≤ meanCost δ e S (2*m) ∧
      meanCost δ e S (2*m) ≤
        modelRisk 1 1 (2*δ) m + (6*√(e*δ)*(δ*(2*m : ℕ)) + e/(2*m : ℕ)) := by
  have h1 : Integrable (cost δ e S (2*m)) gaussLaw := chain_integrable δ e hδ he S (2*m)
  obtain ⟨h2, h3⟩ := risk_coarse (unit_sq hδ) m
  have hb (g : ℕ → ℝ) : ∀ k, 0 ≤ wall δ e S (2*m) g k := wall_nonneg hδ he g
  have hM : Even (2*m) := even_two_mul m
  rw [h3]
  constructor
  · refine integral_mono h2 h1 fun g => ?_
    have h4 := opt_even (finCost δ e (wall δ e S (2*m) g) g) (2*m) fun k hk => by
      by_contra hk'
      have hk' := Nat.not_even_iff_odd.1 hk'
      have h5 := pts_le hk
      have h6 : k ≠ 2*m := fun h => Nat.not_odd_iff_even.2 hM (h ▸ hk')
      exact wall_avoid hδ he hS hM g k hk (hS' k (by omega) hk')
    rw [show 2*m/2 = m by omega] at h4
    exact (opt_mono fun i j h _ => base_le_fin hδ he (hb g) g (by omega)).trans h4
  · have h4 := integral_mono h1
      (h2.add (integrable_const (6*√(e*δ)*(δ*(2*m : ℕ)) + e/(2*m : ℕ)))) fun g => by
      have h4 := price_base hδ he (hb g) g (M := 2*m) (by omega)
      have h5 := opt_spread two_pos
        (fun i j => baseCost (δ*√δ) g i j + wall δ e S (2*m) g j) m
      have h6 (k : ℕ) : wall δ e S (2*m) g (2*k) = 0 :=
        (wall_site hδ he hS (2*m) g).2 _ (even_two_mul k)
      simp only [h6, add_zero] at h5
      simp only [Pi.add_apply, cost]
      linarith
    rw [integral_add' h2 (integrable_const _)] at h4
    simpa [meanCost] using h4

/-- **9.1.** The difference of the two ends is `dgap`, up to the price. -/
theorem dgap_cost {δ e ε : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 < ε) {N : ℕ}
    (hN : 0 < N) (hN2 : Even N) : ∀ᶠ m : ℕ in atTop,
      |dgap (1/(2*δ)) - √(1/2) * ((meanCost δ e (odds N (Finset.range m)) (N*m) -
        meanCost δ e ∅ (N*m)) / (√δ * (δ*(N*m : ℕ))))| ≤ 6*√e + ε := by
  have _ := he1
  obtain ⟨n, hn⟩ := hN2
  have hn : N = 2*n := by omega
  subst hn
  have hn0 : 0 < n := by omega
  have hq : 0 < √δ := Real.sqrt_pos.2 hδ
  have t1 : Tendsto (fun m : ℕ => n*m) atTop atTop := tendsto_id.const_mul_atTop' hn0
  have t2 : Tendsto (fun m : ℕ => 2*n*m) atTop atTop := tendsto_id.const_mul_atTop' hN
  have t3 := (GridGeneral.gridC_tendsto 1 zero_le_one (show 0 < 2*δ by positivity)).comp t1
  have t4 := (GridGeneral.gridC_tendsto 1 zero_le_one hδ).comp t2
  have t5 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp t2 |>.const_div_atTop (e/(√δ*δ))
  have t6 := ((((t3.sub t4).const_sub
    (GridGeneral.gridC 1 1 (2*δ) - GridGeneral.gridC 1 1 δ)).abs.const_mul (1/√δ)).add
      t5).add_const (6*√e)
  rw [sub_self, abs_zero, mul_zero, zero_add, zero_add] at t6
  filter_upwards [t6.eventually_le_const (show 6*√e < 6*√e + ε by linarith),
    eventually_gt_atTop 0] with m h1 hm
  refine le_trans ?_ h1
  have hM : 0 < 2*n*m := by positivity
  have hnm : 0 < n*m := by positivity
  obtain ⟨a1, a2⟩ := mean_fine hδ he hM
  have hodd (k : ℕ) (hk : k < 2*(n*m)) (hk' : Odd k) : k ∈ odds (2*n) (Finset.range m) := by
    refine ⟨hk', Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hN).2 ?_)⟩
    rw [mul_comm m, mul_assoc]; exact hk
  obtain ⟨b1, b2⟩ := mean_coarse_all hδ he (S := odds (2*n) (Finset.range m)) (fun k hk => hk.1)
    hodd hnm
  rw [← mul_assoc] at b1 b2
  have hMr : (0:ℝ) < ((2*n*m : ℕ) : ℝ) := Nat.cast_pos.2 hM
  have hM1 : (1:ℝ) ≤ ((2*n*m : ℕ) : ℝ) := Nat.one_le_cast.2 hM
  have e1 : ((n*m : ℕ) : ℝ) * (2*δ) = ((2*n*m : ℕ) : ℝ) * δ := by push_cast; ring
  have e2 : dgap (1/(2*δ)) =
      √(1/2) * (1/√δ * (GridGeneral.gridC 1 1 (2*δ) - GridGeneral.gridC 1 1 δ)) := by
    unfold dgap GridGeneral.phi
    rw [show 1/(1/(2*δ)) = 2*δ by field_simp, show 1/(2*(1/(2*δ))) = δ by field_simp,
      show 1/(2*δ) = 1/2 * (1/δ) by field_simp, Real.sqrt_mul (by norm_num),
      Real.sqrt_div' _ hδ.le, Real.sqrt_one, mul_assoc]
  simp only [Function.comp_apply]
  rw [e2, e1, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  set F := meanCost δ e (odds (2*n) (Finset.range m)) (2*n*m)
  set G := meanCost δ e ∅ (2*n*m)
  set A := modelRisk 1 1 δ (2*n*m)
  set B := modelRisk 1 1 (2*δ) (n*m)
  set x := ((2*n*m : ℕ) : ℝ)
  set X := GridGeneral.gridC 1 1 (2*δ) - GridGeneral.gridC 1 1 δ
  have h2 : √(1/2:ℝ) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
  refine (mul_le_of_le_one_left (abs_nonneg _) h2).trans ?_
  have h3 : |(F - G) - (B - A)| ≤ 6*√(e*δ)*(δ*x) + e/x := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : 1/√δ * X - (F - G)/(√δ*(δ*x)) =
      1/√δ * (X - (B/(x*δ) - A/(x*δ))) - ((F - G) - (B - A))/(√δ*(δ*x)) := by
    field_simp; ring
  have h5 : (6*√(e*δ)*(δ*x) + e/x)/(√δ*(δ*x)) ≤ e/(√δ*δ)/x + 6*√e := by
    rw [Real.sqrt_mul he.le, add_div]
    have h6 : 6*(√e*√δ)*(δ*x)/(√δ*(δ*x)) = 6*√e := by field_simp
    have h7 : e/x/(√δ*(δ*x)) = e/(√δ*δ)/x * (1/x) := by field_simp
    have h8 : e/(√δ*δ)/x * (1/x) ≤ e/(√δ*δ)/x :=
      mul_le_of_le_one_right (by positivity) ((div_le_one hMr).2 hM1)
    rw [h6, h7]; linarith
  rw [h4]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (one_div_pos.2 hq), abs_div,
    abs_of_pos (show 0 < √δ*(δ*x) by positivity)]
  have h6 := div_le_div_of_nonneg_right h3 (show 0 ≤ √δ*(δ*x) by positivity)
  linarith

end OracleCount.PhiFinite
