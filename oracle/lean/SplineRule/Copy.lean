import SplineRule.Parts
import SplineRule.Pilot
import SplineRule.Noise

/-! # Smooth splines can copy separate pieces

Proposition 3 of splines/hindsight.md. Replace each cut z by the `s` knots z, z-η, ..., z-(s-1)η. As η → 0, the
smooth splines for these knots turn into the separate pieces with the cuts `z`, and the fits and the losses follow.

* `fit_tendsto`: if the members of a basis converge, so does the loss of the fit.
* `smooth_span`, `pieces_span`: the powers and the truncated powers span both spaces.
* `smooth_copies`: for each sample, a smooth spline with at most `s` times as many knots is as good as the given
  separate pieces, up to ε.
* `smooth_best_le`: so the oracle for smooth splines is at least as good, at every sample. -/

open MeasureTheory Set Filter Polynomial Matrix
open scoped Finset Topology
noncomputable section
namespace SplineRule
variable {n s : ℕ} {f : Fun} {X : Fin n → ℝ} {Z : Finset ℝ}

/-! ## The loss of a fit, from a spanning family -/

section Limit
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the integrals ∫ b_i b_j. -/
def gram (b : ι → Fun) : Matrix ι ι ℝ := .of fun i j => pair (b i) (b j)

/-- The coefficients of the fit. -/
def coef (b : ι → Fun) (X : Fin n → ℝ) : ι → ℝ := (gram b)⁻¹ *ᵥ fun i => mean X (b i)

theorem loss_fit_eq {W : Submodule ℝ Fun} {b : ι → Fun} (hW : FitSpace W) (hb : ∀ i, b i ∈ W)
    (hspan : W ≤ Submodule.span ℝ (range b)) (hdet : (gram b).det ≠ 0) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hf : Square f) :
    loss f (fit W X) = ∑ i, coef b X i * mean X (b i) - 2 * ∑ i, coef b X i * pair (b i) f + pair f f := by
  have hs (i) : Square (b i) := hW.square _ (hb i)
  set g : Fun := ∑ i, coef b X i • b i
  have hg : g ∈ W := sum_mem fun i _ => W.smul_mem _ (hb i)
  have hgb (j) : pair g (b j) = mean X (b j) := by
    have h1 : gram b *ᵥ coef b X = fun i => mean X (b i) := by
      rw [coef, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
    rw [pair_sum_left _ _ hs (hs j), ← congrFun h1 j, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [gram, of_apply, pair_comm (b i)]; ring
  have hmean (c : ι → ℝ) : mean X (∑ i, c i • b i) = ∑ i, c i * mean X (b i) := by
    simp only [mean, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, mul_div_assoc]
  have hfit : IsFit W X g := by
    refine ⟨hg, fun v hv => ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan hv)
    rw [pair_comm, pair_sum_left _ _ hs (hW.square _ hg), hmean]
    exact Finset.sum_congr rfl fun i _ => by rw [pair_comm, hgb]
  have h1 : loss f (fit W X) = loss f g := by
    simp only [loss]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => ?_
    rw [(isFit_fit hW hX).unique hW hfit ⟨hx.1.le, hx.2⟩]
  rw [h1, loss_expand hf (hW.square _ hg), hfit.eq g hg, hmean, pair_sum_left _ _ hs hf]

theorem gram_det {V : Submodule ℝ Fun} {b : ι → Fun} (hV : FitSpace V) (hb : ∀ i, b i ∈ V)
    (hind : ∀ c : ι → ℝ, (∀ x ∈ Ico (0:ℝ) 1, ∑ i, c i * b i x = 0) → c = 0) : (gram b).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, h0⟩ := exists_mulVec_eq_zero_iff.mpr h
  refine hc (hind c fun x hx => ?_)
  have hs (i) : Square (b i) := hV.square _ (hb i)
  have hg : ∑ i, c i • b i ∈ V := sum_mem fun i _ => V.smul_mem _ (hb i)
  have h1 : pair (∑ i, c i • b i) (∑ i, c i • b i) = 0 := by
    rw [pair_sum_left _ _ hs (hV.square _ hg)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h3 := congrFun h0 i
    simp only [mulVec, dotProduct, gram, of_apply, Pi.zero_apply] at h3
    rw [pair_comm, pair_sum_left _ _ hs (hs i), Finset.sum_congr rfl fun j _ => by
      rw [pair_comm (b j), mul_comm], h3, mul_zero]
  have h2 := hV.square _ hg
  rw [← inner_toLp h2 h2, inner_self_eq_zero] at h1
  simpa using hV.definite _ hg (toLp_zero h2 h1) x hx

/-- **Fits converge** if the members of a basis converge at every point of [0,1] and stay bounded. -/
theorem fit_tendsto {T : Type*} {l : Filter T} [l.IsCountablyGenerated] {V : Submodule ℝ Fun} {b : ι → Fun}
    {W : T → Submodule ℝ Fun} {d : T → ι → Fun} {B : ℝ} (hV : FitSpace V) (hb : ∀ i, b i ∈ V)
    (hspan : V ≤ Submodule.span ℝ (range b))
    (hind : ∀ c : ι → ℝ, (∀ x ∈ Ico (0:ℝ) 1, ∑ i, c i * b i x = 0) → c = 0)
    (hW : ∀ t, FitSpace (W t)) (hd : ∀ t i, d t i ∈ W t) (hWspan : ∀ᶠ t in l, W t ≤ Submodule.span ℝ (range (d t)))
    (hB : ∀ᶠ t in l, ∀ i, ∀ x ∈ Icc (0:ℝ) 1, |d t i x| ≤ B)
    (hlim : ∀ i, ∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun t => d t i x) l (𝓝 (b i x)))
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hf : Square f) :
    Tendsto (fun t => loss f (fit (W t) X)) l (𝓝 (loss f (fit V X))) := by
  have hds (t i) : Square (d t i) := (hW t).square _ (hd t i)
  have hsub {x : ℝ} (hx : x ∈ uIoc (0:ℝ) 1) : x ∈ Icc (0:ℝ) 1 := by
    rw [uIoc_of_le zero_le_one] at hx; exact Ioc_subset_Icc_self hx
  have hm {u : Fun} (hu : Square u) : AEStronglyMeasurable u (volume.restrict (uIoc (0:ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one, ← unit_eq]; exact hu.aestronglyMeasurable
  have l1 (i) : Tendsto (fun t => mean X (d t i)) l (𝓝 (mean X (b i))) :=
    (tendsto_finsetSum _ fun k _ => hlim i _ (Ico_subset_Icc_self (hX k))).div_const _
  have l2 (i) : Tendsto (fun t => pair (d t i) f) l (𝓝 (pair (b i) f)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => B * |f x|)
      (.of_forall fun t => (hm (hds t i)).mul (hm hf)) ?_ (hf.int.abs.const_mul _)
      (.of_forall fun x hx => (hlim i x (hsub hx)).mul_const _)
    filter_upwards [hB] with t ht
    refine .of_forall fun x hx => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (ht i x (hsub hx)) (abs_nonneg _)
  have l3 (i j) : Tendsto (fun t => pair (d t i) (d t j)) l (𝓝 (pair (b i) (b j))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B * B)
      (.of_forall fun t => (hm (hds t i)).mul (hm (hds t j))) ?_ intervalIntegrable_const
      (.of_forall fun x hx => (hlim i x (hsub hx)).mul (hlim j x (hsub hx)))
    filter_upwards [hB] with t ht
    refine .of_forall fun x hx => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (ht i x (hsub hx)) (ht j x (hsub hx)) (abs_nonneg _)
      ((abs_nonneg _).trans (ht i x (hsub hx)))
  have hdet := gram_det hV hb hind
  have l4 : Tendsto (fun t => gram (d t)) l (𝓝 (gram b)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => l3 i j
  have l5 : Tendsto (fun t => (gram (d t)).det) l (𝓝 (gram b).det) :=
    ((continuous_id.matrix_det).tendsto (gram b)).comp l4
  have l6 : Tendsto (fun t => (gram (d t))⁻¹) l (𝓝 (gram b)⁻¹) := by
    simp only [inv_def, Ring.inverse_eq_inv']
    exact (l5.inv₀ hdet).smul (((continuous_id.matrix_adjugate).tendsto (gram b)).comp l4)
  have l7 (i) : Tendsto (fun t => coef (d t) X i) l (𝓝 (coef b X i)) := by
    simp only [coef, mulVec, dotProduct]
    exact tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp l6 i) j).mul (l1 j)
  rw [loss_fit_eq hV hb hspan hdet hX hf]
  refine Tendsto.congr' ?_ (((tendsto_finsetSum Finset.univ fun i _ => (l7 i).mul (l1 i)).sub
    ((tendsto_finsetSum Finset.univ fun i _ => (l7 i).mul (l2 i)).const_mul 2)).add_const (pair f f))
  filter_upwards [hWspan, l5.eventually_ne hdet] with t h1 h2
  exact (loss_fit_eq (hW t) (hd t) h1 h2 hX hf).symm

end Limit

/-! ## Truncated powers -/

/-- The power t^m for t ≥ 0, and 0 for t < 0. -/
def tpow (m : ℕ) (t : ℝ) : ℝ := if 0 ≤ t then t ^ m else 0

theorem tpow_nonneg {m : ℕ} {t : ℝ} (ht : 0 ≤ t) : tpow m t = t ^ m := ite_eq_left ht
theorem tpow_neg {m : ℕ} {t : ℝ} (ht : t < 0) : tpow m t = 0 := ite_eq_right (not_le.mpr ht)

theorem power_mem {k : ℕ} (hk : k < s) (z : ℝ) : (Polynomial.X - C z) ^ k ∈ degreeLT ℝ s := by
  refine mem_degreeLT.mpr ((degree_pow_le _ _).trans_lt ?_)
  rw [degree_X_sub_C, nsmul_one]; exact_mod_cast hk

/-- The truncated power of the highest degree is a smooth spline. -/
theorem tpow_smooth (hs : 1 ≤ s) {z : ℝ} (hz : z ∈ Z) : (fun x => tpow (s - 1) (x - z)) ∈ smooth s Z := by
  have h := IsSplineSpace.smooth hs Z
  have h1 := sub_mem (h.poly _ (power_mem (Nat.sub_lt hs one_pos) z))
    ((smooth s Z).smul_mem ((-1) ^ (s - 1) * ((s - 1).factorial : ℝ)) (h.ramp z hz))
  convert h1 using 1
  funext x
  have hfac : ((s - 1).factorial : ℝ) ≠ 0 := by positivity
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eval_pow, eval_sub, eval_X, eval_C, ramp, sub_pos]
  split_ifs with h2
  · rw [tpow_neg (sub_neg.mpr h2), ← neg_sub z x, neg_pow]; field_simp; ring
  · rw [tpow_nonneg (sub_nonneg.mpr (not_lt.mp h2))]; ring

/-- Separate pieces may have a truncated power of any degree below `s` at a cut. -/
theorem tpow_pieces {k : ℕ} (hk : k < s) {z : ℝ} (hz : z ∈ Z) : (fun x => tpow k (x - z)) ∈ pieces s Z := by
  refine ⟨fun c => if c < #{t ∈ Z | t ≤ z} then 0 else (Polynomial.X - C z) ^ k, fun c => ?_, fun x => ?_⟩
  · beta_reduce; split_ifs
    · exact zero_mem _
    · exact power_mem hk z
  · simp only [count_lt hz]
    split_ifs with h
    · rw [tpow_neg (sub_neg.mpr h)]; simp
    · rw [tpow_nonneg (sub_nonneg.mpr (not_lt.mp h))]; simp

/-! ## What spans the spaces -/

theorem poly_span {S : Submodule ℝ Fun} (h : ∀ k < s, (fun x : ℝ => x ^ k) ∈ S) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ s) :
    (fun x => p.eval x) ∈ S := by
  rcases eq_or_ne p 0 with rfl | h0
  · simp only [eval_zero]; exact S.zero_mem
  have hd : p.natDegree < s := (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp hp)
  have : (fun x => p.eval x) = ∑ k ∈ Finset.range s, p.coeff k • fun x : ℝ => x ^ k := by
    funext x; simp [eval_eq_sum_range' hd]
  rw [this]; exact sum_mem fun k hk => S.smul_mem _ (h k (Finset.mem_range.mp hk))

/-- Remove the last cut. The number of cuts up to `x` in the larger set. -/
theorem count_insert {z : ℝ} (hz : ∀ t ∈ Z, t < z) (x : ℝ) :
    #{t ∈ insert z Z | t ≤ x} = if x < z then #{t ∈ Z | t ≤ x} else #Z + 1 := by
  have h0 : z ∉ Z := fun h => lt_irrefl _ (hz z h)
  split_ifs with h
  · rw [Finset.filter_insert, ite_eq_right (not_le.mpr h)]
  · rw [Finset.filter_insert, ite_eq_left (not_lt.mp h), Finset.card_insert_of_notMem (by simp [h0]),
      Finset.filter_true_of_mem fun t ht => (hz t ht).le.trans (not_lt.mp h)]

theorem count_full {z : ℝ} (hz : ∀ t ∈ Z, t < z) {x : ℝ} (hx : z ≤ x) : #{t ∈ Z | t ≤ x} = #Z := by
  rw [Finset.filter_true_of_mem fun t ht => (hz t ht).le.trans hx]

/-- Powers and truncated powers span the separate pieces. -/
theorem pieces_span {S : Submodule ℝ Fun} (h1 : ∀ k < s, (fun x : ℝ => x ^ k) ∈ S)
    (h2 : ∀ z ∈ Z, ∀ k < s, (fun x => tpow k (x - z)) ∈ S) : pieces s Z ≤ S := by
  induction Z using Finset.induction_on_max with
  | empty =>
    rintro v ⟨p, hp, hv⟩
    have : v = fun x => (p 0).eval x := by funext x; simpa using hv x
    rw [this]; exact poly_span h1 (hp 0)
  | insert z Z hz ih =>
    rintro v ⟨p, hp, hv⟩
    set q := p (#Z + 1) - p #Z
    have hq : (fun x => if z ≤ x then q.eval x else 0) ∈ S := by
      have hqd : q.comp (Polynomial.X + C z) ∈ degreeLT ℝ s := by
        have : q ∈ degreeLT ℝ s := sub_mem (hp _) (hp _)
        rcases eq_or_ne q 0 with h0 | h0
        · simp [h0]
        · refine mem_degreeLT.mpr ((degree_le_natDegree).trans_lt ?_)
          rw [natDegree_comp, natDegree_X_add_C, mul_one]
          exact_mod_cast (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp this)
      have hS : q.comp (Polynomial.X + C z) ∈ (S.comap
          ({  toFun := fun (r : ℝ[X]) (x : ℝ) => if z ≤ x then r.eval (x - z) else 0
              map_add' := fun r t => by funext x; simp only [Pi.add_apply]; split_ifs <;> simp
              map_smul' := fun c r => by funext x; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp } : ℝ[X] →ₗ[ℝ] Fun)) := by
        refine degreeLT_eq_span_X_pow (R := ℝ) (n := s) ▸ hqd |> fun h => Submodule.span_le.mpr ?_ h
        intro r hr
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
        have := h2 z (Finset.mem_insert_self _ _) k (Finset.mem_range.mp hk)
        simpa [tpow, sub_nonneg] using this
      simpa [eval_comp] using hS
    have hr : v - (fun x => if z ≤ x then q.eval x else 0) ∈ S := by
      refine ih (fun t ht => h2 t (Finset.mem_insert_of_mem ht)) ⟨p, hp, fun x => ?_⟩
      rw [Pi.sub_apply, hv x, count_insert hz]
      rcases lt_or_ge x z with h | h
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mpr h, count_full hz h, q]
    simpa using add_mem hr hq

theorem iteratedDeriv_eval (p : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun x => p.eval x) = fun x => (derivative^[k] p).eval x := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']; funext x; exact Polynomial.deriv _

/-- At a simple knot only the highest power can change. -/
theorem jump_power (hs : 1 ≤ s) {v : Fun} (hv : ∀ k : ℕ, k + 2 ≤ s → ContDiff ℝ k v) {p q : ℝ[X]}
    (hp : p ∈ degreeLT ℝ s) (hq : q ∈ degreeLT ℝ s) {a z b : ℝ} (haz : a < z) (hzb : z < b)
    (h1 : ∀ x ∈ Ioo a z, v x = p.eval x) (h2 : ∀ x ∈ Ioo z b, v x = q.eval x) :
    ∃ c : ℝ, q - p = C c * (Polynomial.X - C z) ^ (s - 1) := by
  have hd (k : ℕ) (hk : k + 2 ≤ s) : (derivative^[k] (q - p)).eval z = 0 := by
    have hc : Continuous (iteratedDeriv k v) := (hv k hk).continuous_iteratedDeriv k le_rfl
    have key {r : ℝ[X]} {u w : ℝ} (hr : ∀ x ∈ Ioo u w, v x = r.eval x) {x : ℝ} (hx : x ∈ Ioo u w) :
        iteratedDeriv k v x = (derivative^[k] r).eval x := by
      have : v =ᶠ[𝓝 x] fun x => r.eval x := by filter_upwards [Ioo_mem_nhds hx.1 hx.2] using hr
      rw [this.iteratedDeriv_eq, iteratedDeriv_eval]
    have l1 : iteratedDeriv k v z = (derivative^[k] p).eval z :=
      tendsto_nhds_unique (hc.continuousWithinAt (s := Iio z)) (((derivative^[k] p).continuous.continuousWithinAt
        (s := Iio z)).tendsto.congr' (by
          filter_upwards [Ioo_mem_nhdsLT haz] with x hx using (key h1 hx).symm))
    have l2 : iteratedDeriv k v z = (derivative^[k] q).eval z :=
      tendsto_nhds_unique (hc.continuousWithinAt (s := Ioi z)) (((derivative^[k] q).continuous.continuousWithinAt
        (s := Ioi z)).tendsto.congr' (by
          filter_upwards [Ioo_mem_nhdsGT hzb] with x hx using (key h2 hx).symm))
    rw [iterate_derivative_sub, eval_sub, ← l1, ← l2, sub_self]
  rcases eq_or_ne (q - p) 0 with h0 | h0
  · exact ⟨0, by simp [h0]⟩
  have hdvd : (Polynomial.X - C z) ^ (s - 1) ∣ q - p := by
    rcases Nat.lt_or_ge s 2 with h | h
    · simp [show s - 1 = 0 by omega]
    · refine (le_rootMultiplicity_iff h0).mp ?_
      have := (lt_rootMultiplicity_iff_isRoot_iterate_derivative h0 (n := s - 2) (t := z)).mpr
        fun k hk => hd k (by omega)
      omega
  obtain ⟨r, hr⟩ := hdvd
  have hr0 : r ≠ 0 := fun h => h0 (by rw [hr, h, mul_zero])
  have h3 : (q - p).natDegree < s := (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp (sub_mem hq hp))
  rw [hr, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero z)) hr0, natDegree_pow, natDegree_X_sub_C] at h3
  refine ⟨r.coeff 0, ?_⟩
  rw [hr, mul_comm]
  congr 1
  exact eq_C_of_natDegree_eq_zero (by omega)

/-- Powers and truncated powers of the highest degree span the smooth splines. -/
theorem smooth_span (hs : 1 ≤ s) {S : Submodule ℝ Fun} (h1 : ∀ k < s, (fun x : ℝ => x ^ k) ∈ S)
    (h2 : ∀ z ∈ Z, (fun x => tpow (s - 1) (x - z)) ∈ S) : smooth s Z ≤ S := by
  induction Z using Finset.induction_on_max with
  | empty => exact fun v hv => pieces_span h1 (Z := ∅) (by simp) hv.1
  | insert z Z hz ih =>
    rintro v ⟨⟨p, hp, hv⟩, hc⟩
    obtain ⟨a, haz, ha⟩ : ∃ a < z, ∀ t ∈ Z, t ≤ a := by
      rcases Z.eq_empty_or_nonempty with rfl | h
      · exact ⟨z - 1, by linarith, by simp⟩
      · exact ⟨Z.max' h, hz _ (Z.max'_mem h), fun t ht => Z.le_max' t ht⟩
    obtain ⟨c, hq⟩ := jump_power hs hc (hp #Z) (hp (#Z + 1)) haz (lt_add_one z)
      (fun x hx => by
        rw [hv x, count_insert hz, ite_eq_left hx.2,
          Finset.filter_true_of_mem fun t ht => (ha t ht).trans hx.1.le])
      (fun x hx => by rw [hv x, count_insert hz, ite_eq_right (not_lt.mpr hx.1.le)])
    have hr : v - c • (fun x => tpow (s - 1) (x - z)) ∈ smooth s Z := by
      refine ⟨⟨p, hp, fun x => ?_⟩, fun k hk => ?_⟩
      · rw [Pi.sub_apply, hv x, count_insert hz, Pi.smul_apply, smul_eq_mul]
        rcases lt_or_ge x z with h | h
        · simp [h, tpow_neg (sub_neg.mpr h)]
        · have := congrArg (eval x) hq
          simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at this
          rw [ite_eq_right (not_lt.mpr h), count_full hz h, tpow_nonneg (sub_nonneg.mpr h), ← this]; ring
      · exact (hc k hk).sub (((tpow_smooth hs (Finset.mem_singleton_self z)).2 k hk).const_smul c)
    have := add_mem (ih (fun t ht => h2 t (Finset.mem_insert_of_mem ht)) hr)
      (S.smul_mem c (h2 z (Finset.mem_insert_self _ _)))
    simpa using this

/-! ## Independence -/

theorem coeffs_zero {κ : Type*} [Fintype κ] {e : κ → ℕ} (he : Function.Injective e) {c : κ → ℝ}
    (h : ∑ k, C (c k) * Polynomial.X ^ e k = 0) (k : κ) : c k = 0 := by
  classical
  have := congrArg (fun p => p.coeff (e k)) h
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, he.eq_iff] using this

/-- The powers x^k and the truncated powers (x-z)^(s-1-k) for x ≥ z, with their factors. -/
def base (s : ℕ) (Z : Finset ℝ) : Fin s ⊕ Z × Fin s → Fun :=
  Sum.elim (fun k x => x ^ (k : ℕ)) fun p x => (s - 1).choose p.2 * tpow (s - 1 - p.2) (x - p.1)

theorem eq_zero_of_eventually {p : ℝ[X]} {z : ℝ} {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] z)
    (h : ∀ᶠ x in l, p.eval x = 0) : p = 0 := by
  refine eq_zero_of_infinite_isRoot p fun hfin => ?_
  have h1 : ∀ᶠ x in l, x ∉ {x | p.IsRoot x} := hl.trans (nhdsNE_le_cofinite z) hfin.compl_mem_cofinite
  obtain ⟨x, h2, h3⟩ := (h.and h1).exists
  exact h3 h2

theorem base_independent (hZ : ∀ z ∈ Z, z ∈ Ioo (0:ℝ) 1) (c : Fin s ⊕ Z × Fin s → ℝ)
    (h : ∀ x ∈ Ico (0:ℝ) 1, ∑ i, c i * base s Z i x = 0) : c = 0 := by
  let p : ℝ[X] := ∑ k : Fin s, C (c (.inl k)) * Polynomial.X ^ (k : ℕ)
  let q : Z → ℝ[X] := fun z => ∑ k : Fin s, C (c (.inr (z, k)) * (s - 1).choose k) * (Polynomial.X - C (z:ℝ)) ^ (s - 1 - k)
  have hsum {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : p.eval x + ∑ z : Z, (if (z:ℝ) ≤ x then (q z).eval x else 0) = 0 := by
    refine Eq.trans ?_ (h x hx)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [p, q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, base, Sum.elim_inl, Sum.elim_inr]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · exact Finset.sum_congr rfl fun k _ => by rw [tpow_nonneg (sub_nonneg.mpr hz)]; ring
    · exact (Finset.sum_eq_zero fun k _ => by rw [tpow_neg (sub_neg.mpr (not_le.mp hz))]; ring).symm
  have hq (z : Z) : q z = 0 := by
    have hz := hZ z z.2
    have hU : ∀ᶠ x in 𝓝 (z:ℝ), x ∈ Ico (0:ℝ) 1 := Ico_mem_nhds hz.1 hz.2
    have h1 : p + ∑ t : Z, (if (t:ℝ) ≤ z then q t else 0) = 0 := by
      refine eq_zero_of_eventually (z := (z:ℝ)) (l := 𝓝[>] (z:ℝ)) (nhdsWithin_mono _ fun x hx => ne_of_gt hx) ?_
      have h2 : ∀ᶠ x in 𝓝[>] (z:ℝ), ∀ t : Z, (t:ℝ) ≤ x ↔ (t:ℝ) ≤ z := by
        refine eventually_all.mpr fun t => ?_
        rcases le_or_gt (t:ℝ) z with ht | ht
        · filter_upwards [self_mem_nhdsWithin] with x hx using ⟨fun _ => ht, fun _ => ht.trans (le_of_lt hx)⟩
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with x hx
          exact ⟨fun h => absurd hx (not_lt.mpr h), fun h => absurd ht (not_lt.mpr h)⟩
      filter_upwards [h2, nhdsWithin_le_nhds hU] with x h2 hx
      rw [eval_add]
      refine Eq.trans (congrArg₂ (· + ·) rfl ?_) (hsum hx)
      rw [eval_finsetSum]
      exact Finset.sum_congr rfl fun t _ => by simp only [h2 t]; split_ifs <;> simp
    have h3 : p + ∑ t : Z, (if (t:ℝ) < z then q t else 0) = 0 := by
      refine eq_zero_of_eventually (z := (z:ℝ)) (l := 𝓝[<] (z:ℝ)) (nhdsWithin_mono _ fun x hx => ne_of_lt hx) ?_
      have h2 : ∀ᶠ x in 𝓝[<] (z:ℝ), ∀ t : Z, (t:ℝ) ≤ x ↔ (t:ℝ) < z := by
        refine eventually_all.mpr fun t => ?_
        rcases lt_or_ge (t:ℝ) z with ht | ht
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with x hx using ⟨fun _ => ht, fun _ => le_of_lt hx⟩
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact ⟨fun h => absurd (h.trans_lt hx) (not_lt.mpr ht), fun h => absurd h (not_lt.mpr ht)⟩
      filter_upwards [h2, nhdsWithin_le_nhds hU] with x h2 hx
      rw [eval_add]
      refine Eq.trans (congrArg₂ (· + ·) rfl ?_) (hsum hx)
      rw [eval_finsetSum]
      exact Finset.sum_congr rfl fun t _ => by simp only [h2 t]; split_ifs <;> simp
    have h4 : ∑ t : Z, ((if (t:ℝ) ≤ z then q t else 0) - if (t:ℝ) < z then q t else 0) = 0 := by
      rw [Finset.sum_sub_distrib]; linear_combination h1 - h3
    rw [Finset.sum_eq_single z (fun t _ ht => ?_) (by simp)] at h4
    · simpa using h4
    · rcases lt_trichotomy (t:ℝ) z with h | h | h
      · simp [h, h.le]
      · exact absurd (Subtype.ext h) ht
      · simp [not_le.mpr h, not_lt.mpr h.le]
  have hp : p = 0 := by
    refine eq_zero_of_infinite_isRoot p (((Ico_infinite (zero_lt_one' ℝ))).mono fun x hx => ?_)
    simpa [hq] using hsum hx
  funext i
  rcases i with k | ⟨z, k⟩
  · exact coeffs_zero (e := fun k : Fin s => (k:ℕ)) Fin.val_injective hp k
  · have h1 := congrArg (fun r => r.comp (Polynomial.X + C (z:ℝ))) (hq z)
    simp only [q, Polynomial.sum_comp, mul_comp, C_comp, pow_comp, sub_comp, X_comp, add_sub_cancel_right, zero_comp] at h1
    have h2 := coeffs_zero (e := fun k : Fin s => s - 1 - (k:ℕ)) (fun a b hab => Fin.ext (by
      have := a.2; have := b.2; simp only at hab; omega)) h1 k
    refine (mul_eq_zero.mp h2).resolve_right ?_
    exact_mod_cast (Nat.choose_pos (by have := k.2; omega : (k:ℕ) ≤ s - 1)).ne'

/-! ## Clusters of knots -/

/-- The knots z, z-η, ..., z-(s-1)η for each cut `z`. -/
def cluster (s : ℕ) (Z : Finset ℝ) (η : ℝ) : Finset ℝ := (Z ×ˢ Finset.range s).image fun p => p.1 - p.2 * η

theorem cluster_card (s : ℕ) (Z : Finset ℝ) (η : ℝ) : #(cluster s Z η) ≤ s * #Z := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_product, Finset.card_range, mul_comm]

/-- The matrix of the powers j^k, j, k < s. -/
def powers (s : ℕ) : Matrix (Fin s) (Fin s) ℝ := vandermonde fun j => (j:ℝ)

theorem powers_det (s : ℕ) : IsUnit (powers s).det := by
  refine isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr fun i j h => ?_)
  exact Fin.ext (by exact_mod_cast h)

/-- The smooth spline that replaces a truncated power. -/
def copy (s : ℕ) (Z : Finset ℝ) (η : ℝ) : Fin s ⊕ Z × Fin s → Fun :=
  Sum.elim (fun k x => x ^ (k : ℕ)) fun p x =>
    (η ^ (p.2 : ℕ))⁻¹ * ((powers s)⁻¹ *ᵥ fun j => tpow (s - 1) (x - (p.1 - j * η))) p.2

/-- To the right of the cut the copy is exact. -/
theorem copy_right {η : ℝ} (hη : 0 < η) (z : Z) (k : Fin s) {x : ℝ} (hx : (z:ℝ) ≤ x) :
    copy s Z η (.inr (z, k)) x = (s - 1).choose k * (x - z) ^ (s - 1 - k) := by
  have h1 : (fun j : Fin s => tpow (s - 1) (x - (z - j * η))) =
      powers s *ᵥ fun m => η ^ (m:ℕ) * (x - z) ^ (s - 1 - m) * (s - 1).choose m := by
    funext j
    have h0 : 0 ≤ (j:ℝ) * η := by positivity
    rw [tpow_nonneg (by linarith), show x - (z - j * η) = j * η + (x - z) by ring, add_pow,
      Nat.sub_add_cancel (by have := k.2; omega : 1 ≤ s), ← Fin.sum_univ_eq_sum_range
        fun m => ((j:ℝ) * η) ^ m * (x - z) ^ (s - 1 - m) * (s - 1).choose m, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun m _ => by rw [powers, vandermonde_apply, mul_pow]; ring
  simp only [copy, Sum.elim_inr]
  rw [h1, mulVec_mulVec, nonsing_inv_mul _ (powers_det s), one_mulVec]
  field_simp

theorem copy_mem (hs : 1 ≤ s) (η : ℝ) (i) : copy s Z η i ∈ smooth s (cluster s Z η) := by
  rcases i with k | ⟨z, k⟩
  · have := (IsSplineSpace.smooth hs (cluster s Z η)).poly (Polynomial.X ^ (k:ℕ))
      (by simpa using power_mem (s := s) k.2 0)
    simpa [copy] using this
  · have : copy s Z η (.inr (z, k)) = ∑ j : Fin s, ((η ^ (k : ℕ))⁻¹ * (powers s)⁻¹ k j) •
        fun x => tpow (s - 1) (x - (z - j * η)) := by
      funext x; simp [copy, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [this]
    refine sum_mem fun j _ => Submodule.smul_mem _ _ (tpow_smooth hs (Finset.mem_image.mpr ⟨(z, j), ?_, rfl⟩))
    exact Finset.mem_product.mpr ⟨z.2, Finset.mem_range.mpr j.2⟩

theorem copy_span (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η) :
    smooth s (cluster s Z η) ≤ Submodule.span ℝ (range (copy s Z η)) := by
  have hmem (i) : copy s Z η i ∈ Submodule.span ℝ (range (copy s Z η)) := Submodule.subset_span ⟨i, rfl⟩
  refine smooth_span hs (fun k hk => hmem (.inl ⟨k, hk⟩)) fun t ht => ?_
  obtain ⟨⟨z, j⟩, hzj, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hz, hj⟩ := Finset.mem_product.mp hzj
  have : (fun x => tpow (s - 1) (x - (z - j * η))) = ∑ k : Fin s,
      (powers s ⟨j, Finset.mem_range.mp hj⟩ k * η ^ (k:ℕ)) • copy s Z η (.inr (⟨z, hz⟩, k)) := by
    funext x
    have h1 : powers s *ᵥ ((powers s)⁻¹ *ᵥ fun j : Fin s => tpow (s - 1) (x - (z - j * η))) =
        fun j : Fin s => tpow (s - 1) (x - (z - j * η)) := by
      rw [mulVec_mulVec, mul_nonsing_inv _ (powers_det s), one_mulVec]
    have h2 := congrFun h1 ⟨j, Finset.mem_range.mp hj⟩
    simp only at h2
    rw [← h2, mulVec, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, copy, Sum.elim_inr]
    rw [mul_assoc, mul_inv_cancel_left₀ (by positivity)]
  rw [this]
  exact sum_mem fun k _ => Submodule.smul_mem _ _ (hmem _)

/-- A bound for the copies, for all small η. -/
def copyBound (s : ℕ) : ℝ := 1 + ∑ k : Fin s, (((s - 1).choose k : ℝ) + ∑ j, |(powers s)⁻¹ k j| * (s:ℝ) ^ (s - 1))

theorem copy_le (hZ : ∀ z ∈ Z, z ∈ Ioo (0:ℝ) 1) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (i) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : |copy s Z η i x| ≤ copyBound s := by
  have h0 (k : Fin s) : 0 ≤ ((s - 1).choose k : ℝ) + ∑ j, |(powers s)⁻¹ k j| * (s:ℝ) ^ (s - 1) := by positivity
  rcases i with k | ⟨z, k⟩
  · simp only [copy, Sum.elim_inl, abs_pow]
    refine (pow_le_one₀ (abs_nonneg _) (by rw [abs_of_nonneg hx.1]; exact hx.2)).trans ?_
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => h0 k)
  · refine le_trans ?_ ((Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left zero_le_one))
    rcases le_or_gt (z:ℝ) x with h | h
    · rw [copy_right hη z k h, abs_of_nonneg (by have := sub_nonneg.mpr h; positivity)]
      refine le_trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (sub_nonneg.mpr h) ?_))
        (le_add_of_nonneg_right (by positivity))
      linarith [(hZ z z.2).1, hx.2]
    · have ht (j : Fin s) : |tpow (s - 1) (x - (z - j * η))| ≤ (s * η) ^ (s - 1) := by
        rcases le_or_gt 0 (x - (z - j * η)) with h1 | h1
        · rw [tpow_nonneg h1, abs_of_nonneg (by positivity)]
          have h2 : (j:ℝ) * η ≤ s * η := by gcongr; exact_mod_cast j.2.le
          exact pow_le_pow_left₀ h1 (by linarith) _
        · rw [tpow_neg h1, abs_zero]; positivity
      have hk : (η ^ (k:ℕ))⁻¹ * (s * η) ^ (s - 1) ≤ (s:ℝ) ^ (s - 1) := by
        rw [inv_mul_le_iff₀ (by positivity), mul_pow, mul_comm]
        gcongr ?_ * _
        exact pow_le_pow_of_le_one hη.le hη1 (by have := k.2; omega)
      simp only [copy, Sum.elim_inr]
      rw [abs_mul, abs_of_nonneg (by positivity), mulVec, dotProduct]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      calc _ ≤ (η ^ (k:ℕ))⁻¹ * ∑ j, |(powers s)⁻¹ k j| * (s * η) ^ (s - 1) := by
            gcongr
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul]; gcongr; exact ht j
        _ = ∑ j, |(powers s)⁻¹ k j| * ((η ^ (k:ℕ))⁻¹ * (s * η) ^ (s - 1)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ _ := by gcongr

/-- At each point the copy is exact for all small η. -/
theorem copy_limit (i) (x : ℝ) : Tendsto (fun η => copy s Z η i x) (𝓝[>] 0) (𝓝 (base s Z i x)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases i with k | ⟨z, k⟩
  · exact .of_forall fun η => rfl
  · rcases le_or_gt (z:ℝ) x with h | h
    · filter_upwards [self_mem_nhdsWithin] with η hη
      rw [copy_right hη z k h]; simp [base, tpow_nonneg (sub_nonneg.mpr h)]
    · have h1 : ∀ᶠ η in 𝓝[>] (0:ℝ), (s:ℝ) * η < (z:ℝ) - x := by
        have : Tendsto (fun η : ℝ => s * η) (𝓝[>] 0) (𝓝 (s * 0)) :=
          ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
        rw [mul_zero] at this
        exact this.eventually_lt_const (sub_pos.mpr h)
      filter_upwards [h1, self_mem_nhdsWithin] with η h1 hη
      have hη0 : 0 < η := hη
      have h2 (j : Fin s) : tpow (s - 1) (x - (z - j * η)) = 0 := tpow_neg (by
        have : (j:ℝ) * η ≤ s * η := by gcongr; exact_mod_cast j.2.le
        linarith)
      simp only [base, copy, Sum.elim_inr, tpow_neg (sub_neg.mpr h), h2, mul_zero]
      simp [mulVec, dotProduct]

/-! ## Proposition 3 -/

/-- **The loss follows.** As each cut is replaced by `s` knots that move together, the loss of the smooth spline tends
to the loss of the separate pieces. -/
theorem cluster_tendsto (hs : 1 ≤ s) (hZ : ∀ z ∈ Z, z ∈ Ioo (0:ℝ) 1) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hf : Square f) :
    Tendsto (fun η => loss f (fit (smooth s (cluster s Z η)) X)) (𝓝[>] 0) (𝓝 (loss f (fit (pieces s Z) X))) := by
  have hc (k : Fin s) : ((s - 1).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by have := k.2; omega : (k:ℕ) ≤ s - 1)).ne'
  refine fit_tendsto (b := base s Z) (d := copy s Z) (B := copyBound s) (.pieces s Z) (fun i => ?_) ?_
    (base_independent hZ) (fun η => .smooth s _) (copy_mem hs) ?_ ?_ (fun i x _ => copy_limit i x) hX hf
  · rcases i with k | ⟨z, k⟩
    · have := (IsSplineSpace.pieces hs Z).poly (Polynomial.X ^ (k:ℕ)) (by simpa using power_mem (s := s) k.2 0)
      simpa [base] using this
    · exact (pieces s Z).smul_mem ((s - 1).choose k : ℝ) (tpow_pieces (k := s - 1 - k) (by omega) z.2)
  · have hmem (i) : base s Z i ∈ Submodule.span ℝ (range (base s Z)) := Submodule.subset_span ⟨i, rfl⟩
    refine pieces_span (fun k hk => hmem (.inl ⟨k, hk⟩)) fun z hz k hk => ?_
    let m : Fin s := ⟨s - 1 - k, by omega⟩
    have h1 := Submodule.smul_mem _ ((s - 1).choose m : ℝ)⁻¹ (hmem (.inr (⟨z, hz⟩, m)))
    convert h1 using 1
    funext x
    have h2 : s - 1 - (m:ℕ) = k := by simp only [m]; omega
    simp only [base, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, h2]
    rw [inv_mul_cancel_left₀ (hc m)]
  · filter_upwards [self_mem_nhdsWithin] with η hη using copy_span hs hη
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with η hη i x hx using copy_le hZ hη.1 hη.2 i hx

/-- **Proposition 3.** For every sample and every `f`, some smooth spline with at most `s` knots for each cut has a
loss below that of the given separate pieces plus ε. -/
theorem smooth_copies (hs : 1 ≤ s) (hZ : ∀ z ∈ Z, z ∈ Ioo (0:ℝ) 1) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hf : Square f)
    {ε : ℝ} (hε : 0 < ε) : ∃ Z' : Finset ℝ, (∀ z ∈ Z', z ∈ Ioo (0:ℝ) 1) ∧ #Z' ≤ s * #Z ∧
      loss f (fit (smooth s Z') X) < loss f (fit (pieces s Z) X) + ε := by
  have h1 : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ z ∈ Z, (s:ℝ) * η < z := by
    refine (Filter.eventually_all_finset Z).mpr fun z hz => ?_
    have : Tendsto (fun η : ℝ => s * η) (𝓝[>] 0) (𝓝 (s * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at this
    exact this.eventually_lt_const (hZ z hz).1
  obtain ⟨η, h2, h3, h4⟩ := (((cluster_tendsto hs hZ hX hf).eventually_lt_const (lt_add_of_pos_right _ hε)).and
    (h1.and self_mem_nhdsWithin)).exists
  have hη : 0 < η := h4
  refine ⟨cluster s Z η, fun t ht => ?_, cluster_card s Z η, h2⟩
  obtain ⟨⟨z, j⟩, hzj, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hz, hj⟩ := Finset.mem_product.mp hzj
  have h5 : (j:ℝ) * η ≤ s * η := by gcongr; exact_mod_cast (Finset.mem_range.mp hj).le
  have h6 : 0 ≤ (j:ℝ) * η := by positivity
  exact ⟨by linarith [h3 z hz], by linarith [(hZ z hz).2]⟩

/-- **The oracle for smooth splines is at least as good** as the one for separate pieces, at every sample. -/
theorem smooth_best_le (hs : 1 ≤ s) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hf : Square f) :
    best (smoothSpaces s) f X ≤ best (separateSpaces s) f X := by
  have : Nonempty (separateSpaces s) := separate_nonempty.to_subtype
  refine le_ciInf fun V => le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, Z, hZ, rfl⟩ := V
  obtain ⟨Z', h1, -, h2⟩ := smooth_copies hs hZ hX hf hε
  exact (best_le (show smooth s Z' ∈ smoothSpaces s from ⟨Z', h1, rfl⟩)).trans h2.le

end SplineRule
