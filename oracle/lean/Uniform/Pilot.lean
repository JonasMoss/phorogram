module

public import GeneralPilot.Spline
public import LineUpper.UnitStat

/-! # The cross-validated spline, uniformly over sets of densities

The constant in the selection bound depends on the density only through an upper bound of its
values. So the risk of the cross-validated spline is o(n^{-2/3}) uniformly over every set of
densities with bounded energy that linear splines approximate uniformly well. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Uniform
open GeneralPilot

variable {f : ℝ → ℝ} {S : Set (ℝ → ℝ)}

/-- The squared L² distance between f' and its means over J equal cells. -/
def slopeErr (J : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range J, ∫ x in ((i:ℝ)/J)..(((i:ℝ)+1)/J),
    (J * (∫ t in ((i:ℝ)/J)..(((i:ℝ)+1)/J), deriv f t) - deriv f x)^2

/-- The means of f' over 2^i equal cells converge to f' in L²[0,1], uniformly over f in S. -/
def SlopesClose (S : Set (ℝ → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ f ∈ S, slopeErr (2^i) f ≤ ε

/-- The L² distance of f from the linear splines on 2^i equal cells is o(2^{-i}), uniformly over f
in S. -/
def SplineClose (S : Set (ℝ → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ f ∈ S, ∃ c : ℕ → ℝ,
    ((2^i : ℕ):ℝ)^2 * sqDist (hatSum (2^i) c) f ≤ ε

theorem slopeErr_eq (h : H1Density f) {J : ℕ} (hJ : 0 < J) :
    slopeErr J f = ∫ x in (0:ℝ)..1, (deriv (nodal J f) x - deriv f x)^2 := by
  rw [← sum_cells hJ (slope_sq_integrable h.ac h.sq J)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  symm
  rw [cell_congr (G := fun x =>
    (J * (∫ t in ((i:ℝ)/J)..(((i:ℝ)+1)/J), deriv f t) - deriv f x)^2) fun x hx => by
      rw [nodal, (hatSum_hasDerivAt hi' _ hx).deriv, nodal_slope h.ac hi']]

/-- Uniformly close slopes give uniformly good splines. -/
theorem SlopesClose.spline (hS : ∀ f ∈ S, H1Density f) (h : SlopesClose S) : SplineClose S := by
  intro ε hε
  obtain ⟨k, hk⟩ := h ε hε
  refine ⟨k, fun i hi f hf => ⟨fun j => f (j/(2^i:ℕ)), ?_⟩⟩
  have hJ : 0 < 2^i := by positivity
  refine (nodal_error_le hJ (hS f hf).ac (hS f hf).sq).trans ?_
  rw [← slopeErr_eq (hS f hf) hJ]
  exact hk i hi f hf

/-- A density with energy at most Γ is at most 2+Γ. -/
theorem ext_le (h : H1Density f) {Γ : ℝ} (hΓ : (∫ x in (0:ℝ)..1, deriv f x^2) ≤ Γ) (x : ℝ) :
    ext f x ≤ 2+Γ := by
  have h1 : ext f x = ext f (max 0 (min x 1)) := (ext_eq (clip_mem x)).symm
  rw [h1]
  refine (h.dens.sup_le (clip_mem x)).trans (add_le_add le_rfl (le_trans (le_of_eq ?_) hΓ))
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by simp only [indicator_of_mem hx]

/-- The second moments of the errors, with a constant that depends on a bound for f only. -/
theorem linPilot_error_unif (F A D₀ : ℝ) (hA : 0 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ f : ℝ → ℝ, H1Density f → (∀ x, ext f x ≤ F) →
    ∀ n : ℕ, 2 ≤ n → ∀ (D : ℝ) (K : ℝ → ℝ → ℝ), D ≤ D₀ * n → GoodKernel A D K →
    ∀ M : ℝ, M = ∫ X, sqDist (linPilot K X) f ∂sampleLaw f n →
      Integrable (fun X => (shiftScore f K X - M) ^ 2 + (sqDist (linPilot K X) f - M) ^ 2)
        (sampleLaw f n) ∧
      ∫ X, ((shiftScore f K X - M) ^ 2 + (sqDist (linPilot K X) f - M) ^ 2) ∂sampleLaw f n ≤
        C * M / n := by
  refine ⟨|KerData.errConst F A D₀ F| + 1, by positivity, fun f h hF n hn D K hD hK M hM => ?_⟩
  have := unitVol_isProb
  have := h.prob
  have hd := hK.data h hF
  have hG : ∫ x, ext f x ^ 2 ∂unitVol ≤ F := by
    have hc := h.dens.cont
    have h1 : ∫ x in (0:ℝ)..1, ext f x ^ 2 ≤ ∫ x in (0:ℝ)..1, F * ext f x :=
      intervalIntegral.integral_mono_on zero_le_one ((hc.pow 2).intervalIntegrable _ _)
        ((continuous_const.mul hc).intervalIntegrable _ _) fun x _ => by
          rw [pow_two]; exact mul_le_mul_of_nonneg_right (hF x) (h.dens.nonneg x)
    rw [intervalIntegral.integral_const_mul, h.dens.mass, mul_one, unit_int] at h1
    exact h1
  have hE : KerData.errConst F A D₀ (∫ x, ext f x ^ 2 ∂unitVol) ≤
      |KerData.errConst F A D₀ F| + 1 := by
    have h1 := mul_le_mul_of_nonneg_left hG hA
    have h2 := le_abs_self (KerData.errConst F A D₀ F)
    unfold KerData.errConst at h2 ⊢
    linarith
  have hM' : M = genRisk unitVol (densLaw f) (ext f) K n := by
    rw [hM, (linPilot_risk h hK (by omega)).2, genRisk_eq hK h]
  obtain ⟨h1, h2⟩ := hd.error_sq_le hn hD
  have he : (fun X => (shiftScore f K X - M) ^ 2 + (sqDist (linPilot K X) f - M) ^ 2)
      =ᵐ[sampleLaw f n] fun X =>
        (genScore unitVol (densLaw f) (ext f) K X - genRisk unitVol (densLaw f) (ext f) K n) ^ 2 +
        (genLoss unitVol (ext f) K X - genRisk unitVol (densLaw f) (ext f) K n) ^ 2 := by
    filter_upwards [shiftScore_ae h hK] with X hX
    rw [hX, sqDist_loss, hM']
  refine ⟨h1.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  refine h2.trans ?_
  have hR : 0 ≤ genRisk unitVol (densLaw f) (ext f) K n := KerData.genRisk_nonneg n
  rw [hM']
  gcongr

/-- **Same-sample selection with a uniform constant.** The constant depends on a bound F for the
density and on the two constants of the kernels only. -/
theorem cv_risk_unif (F A D₀ : ℝ) (hA : 0 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ f : ℝ → ℝ, H1Density f → (∀ x, ext f x ≤ F) → ∀ n : ℕ, 2 ≤ n →
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (K : ι → ℝ → ℝ → ℝ),
      (∀ j, GoodKernel A (D₀ * n) (K j)) → ∀ s : (Fin n → ℝ) → ι,
      (∀ j, MeasurableSet {X | s X = j}) →
      (∀ X j, cvScore (K (s X)) X ≤ cvScore (K j) X) →
      Integrable (fun X => sqDist (linPilot (K (s X)) X) f) (sampleLaw f n) ∧
      ∀ k, ∫ X, sqDist (linPilot (K (s X)) X) f ∂sampleLaw f n ≤
        4 * (∫ X, sqDist (linPilot (K k) X) f ∂sampleLaw f n) +
          C * (Fintype.card ι) / n := by
  obtain ⟨C, hC, hE⟩ := linPilot_error_unif F A D₀ hA
  refine ⟨2 + 7 * C, by positivity, fun f h hF n hn ι _ _ K hK s hs hmin => ?_⟩
  have := h.prob
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hη : (0:ℝ) < 1 / n := by positivity
  let M (j : ι) := ∫ X, sqDist (linPilot (K j) X) f ∂sampleLaw f n
  have hM0 (j : ι) : 0 ≤ M j := integral_nonneg fun _ => sqDist_nonneg _ _
  have hL (j : ι) := (linPilot_risk h (hK j) (by omega : 0 < n)).1
  have hi := integrable_select hL hs
  refine ⟨hi, fun k => ?_⟩
  have he (j : ι) := hE f h hF n hn _ (K j) le_rfl (hK j) (M j) rfl
  let U (X : Fin n → ℝ) := errSum (fun j => shiftScore f (K j) X)
    (fun j => sqDist (linPilot (K j) X) f) M (1 / n)
  have hU : Integrable U (sampleLaw f n) :=
    integrable_finsetSum _ fun j _ => (he j).1.div_const _
  have hUi : ∫ X, U X ∂sampleLaw f n ≤ Fintype.card ι * (C / n) := by
    have : ∫ X, U X ∂sampleLaw f n = ∑ j, ∫ X, ((shiftScore f (K j) X - M j) ^ 2 +
        (sqDist (linPilot (K j) X) f - M j) ^ 2) / (M j + 1 / n) ∂sampleLaw f n :=
      integral_finsetSum _ fun j _ => (he j).1.div_const _
    rw [this]
    refine (Finset.sum_le_sum (g := fun _ => C / n) fun j _ => ?_).trans_eq (by simp)
    have hp : 0 < M j + 1 / n := by linarith [hM0 j]
    rw [integral_div, div_le_iff₀ hp]
    refine (he j).2.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpt (X : Fin n → ℝ) : sqDist (linPilot (K (s X)) X) f ≤
      4 * M k + 2 * (1 / n) + 7 * U X :=
    le_trans (le_add_of_nonneg_right (hM0 _))
      (selection_sum (S := fun j => shiftScore f (K j) X)
        (L := fun j => sqDist (linPilot (K j) X) f) (M := M) (h := s X) (k := k)
        (by simp only [shiftScore]; linarith [hmin X k]) hM0 hη)
  refine (integral_mono hi ((integrable_const _).add (hU.const_mul 7)) hpt).trans ?_
  have e1 : ∫ X, (4 * M k + 2 * (1 / n) + 7 * U X) ∂sampleLaw f n =
      4 * M k + 2 * (1 / n) + 7 * ∫ X, U X ∂sampleLaw f n := by
    rw [integral_add (integrable_const _) (hU.const_mul 7), integral_const_mul]
    simp
  refine e1.trans_le ?_
  have hN : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have h1 : (1:ℝ) / n ≤ Fintype.card ι / n := by gcongr
  calc _ ≤ 4 * M k + 2 * (Fintype.card ι / n) + 7 * (Fintype.card ι * (C / n)) := by linarith
    _ = _ := by ring

/-- The risk of a fixed candidate, compared with any spline on its grid. -/
theorem cand_risk_le (h : H1Density f) {n J : ℕ} (hn : 1 ≤ n) (hJ : 0 < J) (c : ℕ → ℝ) :
    ∫ X, sqDist (linPilot (hatKernel J) X) f ∂sampleLaw f n ≤
      sqDist (hatSum J c) f + 4 * J / n := by
  refine (linPilot_risk_le h (hatKernel_good' hJ) hn).2.trans (add_le_add ?_ le_rfl)
  have h1 := hatProj_sqDist_le hJ (h1_memLp h) (h1_memLp h) c
  have h2 : sqDist f f = 0 := by simp [sqDist]
  rw [h2, zero_add] at h1
  exact h1

/-- **The cross-validated spline is uniformly good.** Let S be a set of densities in H¹[0,1] with
energy at most Γ that linear splines approximate uniformly well. Then n^{2/3} times the risk of the
cross-validated spline tends to zero uniformly over S. The sample size N works for every measurable
minimizer s of the score. -/
theorem uniform_pilot (hS : ∀ f ∈ S, H1Density f) {Γ : ℝ}
    (hΓ : ∀ f ∈ S, (∫ x in (0:ℝ)..1, deriv f x^2) ≤ Γ) (hA : SplineClose S) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f ∈ S, ∀ s : (Fin n → ℝ) → Fin (top n + 1),
      (∀ j, MeasurableSet {X | s X = j}) →
      (∀ X j, cvScore (cand n (s X)) X ≤ cvScore (cand n j) X) →
      Integrable (fun X => sqDist (cvSpline n s X) f) (sampleLaw f n) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, sqDist (cvSpline n s X) f ∂sampleLaw f n ≤ ε := by
  obtain ⟨C, hC, hcv⟩ := cv_risk_unif (2+Γ) 1 4 zero_le_one
  have hgood {n : ℕ} (hn : 1 ≤ n) (j) : GoodKernel 1 (4*n) (cand n j) := by
    have h1 := hatKernel_good' (J := 2^(j:ℕ)) (by positivity)
    refine ⟨h1.meas, h1.op, h1.adj, h1.col_memLp, fun t ht => (h1.col t ht).trans ?_⟩
    have h2 : ((2^(j:ℕ) : ℕ):ℝ) ≤ (2^top n : ℕ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp j.2))
    have h3 : (n:ℝ)^(1/3:ℝ) ≤ n := by
      calc _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
        _ = n := Real.rpow_one _
    linarith [top_le hn]
  -- the comparison candidate has 2^{top n - a} cells, with a fixed
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 16 / (2:ℝ)^a < ε / 3 := by
    obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (48/ε) (one_lt_two (α := ℝ))
    refine ⟨a, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at ha ⊢
    linarith
  obtain ⟨k, hk⟩ := hA (ε/3/(16*((2:ℝ)^a)^2)) (by positivity)
  have hl : Tendsto (fun n : ℕ => C * (((top n:ℕ):ℝ) + 1) / (2:ℝ)^top n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m:ℝ)^1 / (2:ℝ)^m) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
    have h2 : Tendsto (fun m : ℕ => 1 / (2:ℝ)^m) atTop (𝓝 0) := by
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
    have h3 := (((h1.add h2).const_mul C)).comp top_tendsto
    simp only [add_zero, mul_zero] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply, pow_one]; ring
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop 2, top_tendsto.eventually_ge_atTop (a+k),
    hl.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with n hn hna hl f hf s hs hmin
  have h := hS f hf
  obtain ⟨c, hb⟩ := hk (top n - a) (by omega) f hf
  have hcv := hcv f h (ext_le h (hΓ f hf)) n hn (cand n) (hgood (by omega)) s hs hmin
  simp_rw [cvSpline_sqDist]
  refine ⟨hcv.1, ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk := hcv.2 ⟨top n - a, by omega⟩
  rw [Fintype.card_fin] at hk
  have hr := cand_risk_le h (n := n) (J := 2^(top n - a)) (by omega) (by positivity) c
  have hT1 := top_le (n := n) (by omega)
  have hT2 := lt_top n
  have hT3 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hT4 : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hJa : ((2^top n : ℕ):ℝ) = (2:ℝ)^a * ((2^(top n - a) : ℕ):ℝ) := by
    push_cast; rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hz := sqDist_nonneg (hatSum (2^(top n - a)) c) f
  set T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hT1
  set Q := ((2^(top n - a) : ℕ):ℝ)
  have hQ : 0 < Q := by positivity
  set z := sqDist (hatSum (2^(top n - a)) c) f
  rw [le_div_iff₀ (by positivity)] at hb
  have h1 : T^2 * (4 * z) ≤ 16 * ((2:ℝ)^a)^2 * (Q^2 * z) := by
    have : T^2 ≤ (2 * ((2:ℝ)^a * Q))^2 := by
      refine pow_le_pow_left₀ hT.le ?_ 2
      rw [← hJa]; exact hT2.le
    nlinarith
  have h2 : T^2 * (4 * (4 * Q / n)) ≤ 16 / (2:ℝ)^a := by
    have e : T^2 * (4 * (4 * Q / n)) = 16 * Q / T := by rw [hT4]; field_simp; norm_num
    rw [e, div_le_div_iff₀ hT (by positivity)]
    rw [hJa] at hT1
    linarith
  have h3 : T^2 * (C * ((top n + 1 : ℕ):ℝ) / n) ≤ C * (((top n:ℕ):ℝ) + 1) / (2:ℝ)^top n := by
    have e : T^2 * (C * ((top n + 1 : ℕ):ℝ) / n) = C * (((top n:ℕ):ℝ) + 1) / T := by
      rw [hT4]; push_cast; field_simp
    rw [e]
    push_cast at hT1
    gcongr
  rw [hT3]
  have h4 : T^2 * ∫ X, sqDist (linPilot (cand n (s X)) X) f ∂sampleLaw f n ≤
      T^2 * (4 * z) + T^2 * (4 * (4 * Q / n)) + T^2 * (C * ((top n + 1 : ℕ):ℝ) / n) := by
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (hk.trans ?_) (by positivity)
    have : ∫ X, sqDist (linPilot (cand n ⟨top n - a, by omega⟩) X) f ∂sampleLaw f n ≤
      z + 4 * Q / n := hr
    linarith
  linarith

end OracleCount.Uniform
