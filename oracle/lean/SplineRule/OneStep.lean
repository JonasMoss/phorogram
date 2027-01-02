import SplineRule.Taylor

/-! # One linear step after the pilot

The part of Proposition 6 of splines/learning.md that holds at every sample. Correct the pilot `g` by the fit
in a space `V`: h = g + ĝ_V - P_V g.

* `oneStep_sub`: h - f = (I - P)(g - f) + Pξ on [0,1), where `noise` is Pξ, see `noise_represents`.
  `oneStep_loss`: the two parts are orthogonal. `oneStep_abstract`: the same in any inner product space.
* `exists_close`: a function in H^s is close to separate pieces of order `s` on `K` equal cells.
* `oneStep_bound`: the loss of h is at most K^(-2s) ‖g^(s) - f^(s)‖² + ‖Pξ‖².

The mean of ‖Pξ‖² is in Noise.lean, and the choice of `K` in OneStepMean.lean. -/

open MeasureTheory Set Polynomial Filter
open scoped Nat Finset
noncomputable section
namespace SplineRule
variable {n m s K : ℕ} {X : Fin n → ℝ} {f g h d : Fun} {V : Submodule ℝ Fun}

/-! ## Definitions -/

/-- The pilot `g`, corrected by the fit in `V`. -/
def oneStep (V : Submodule ℝ Fun) (X : Fin n → ℝ) (g : Fun) : Fun := g + fit V X - proj V g

/-- The noise of the fit, ĝ_V - P_V f = P_V ξ. -/
def noise (V : Submodule ℝ Fun) (X : Fin n → ℝ) (f : Fun) : Fun := fit V X - proj V f

/-- The cuts 1/K, ..., (K-1)/K of `K` equal cells. -/
def equalCuts (K : ℕ) : Finset ℝ := (Finset.Ioo 0 K).image fun j : ℕ => (j:ℝ) / K

/-! ## The two parts -/

/-- **The two parts in any inner product space**, for the orthogonal projection on `W` and any `q` in `W`. -/
theorem oneStep_abstract {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] (f g : E) {q : E} (hq : q ∈ W) :
    (g + q - W.starProjection g) - f = ((g - f) - W.starProjection (g - f)) + (q - W.starProjection f) ∧
      ‖(g + q - W.starProjection g) - f‖ ^ 2 =
        ‖(g - f) - W.starProjection (g - f)‖ ^ 2 + ‖q - W.starProjection f‖ ^ 2 := by
  have h1 : (g + q - W.starProjection g) - f =
      ((g - f) - W.starProjection (g - f)) + (q - W.starProjection f) := by
    rw [map_sub]; abel
  refine ⟨h1, ?_⟩
  have h2 : inner ℝ ((g - f) - W.starProjection (g - f)) (q - W.starProjection f) = 0 :=
    W.starProjection_inner_eq_zero (g - f) _ (sub_mem hq (W.starProjection_apply_mem f))
  rw [h1, norm_add_sq_real, h2]; ring

/-- The noise represents ξ = F_n - f dx on `V`. -/
theorem noise_represents (hV : FitSpace V) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hf : Square f) :
    Represents V (rest X f) (noise V X f) := by
  have h1 := isFit_fit hV hX
  have h2 := isProj_proj hV hf
  refine ⟨sub_mem h1.mem h2.mem, fun v hv => ?_⟩
  rw [noise, pair_sub_left (hV.square _ h1.mem) (hV.square _ h2.mem) (hV.square _ hv), h1.eq v hv, h2.eq v hv,
    rest]

theorem proj_sub (hV : FitSpace V) (hf : Square f) (hg : Square g) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    proj V (g - f) x = proj V g x - proj V f x := by
  have h1 := isProj_proj hV hf
  have h2 := isProj_proj hV hg
  refine (isProj_proj hV (hg.sub hf)).unique hV (h := proj V g - proj V f)
    ⟨sub_mem h2.mem h1.mem, fun v hv => ?_⟩ hx
  have hv' := hV.square _ hv
  rw [pair_sub_left (hV.square _ h2.mem) (hV.square _ h1.mem) hv', pair_sub_left hg hf hv', h1.eq v hv,
    h2.eq v hv]

/-- **The identity** h - f = (I - P)(g - f) + Pξ, at each point of [0,1). -/
theorem oneStep_sub (hV : FitSpace V) (X : Fin n → ℝ) (hf : Square f) (hg : Square g) {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) :
    oneStep V X g x - f x = ((g - f) x - proj V (g - f) x) + noise V X f x := by
  rw [proj_sub hV hf hg hx]
  simp only [oneStep, noise, Pi.add_apply, Pi.sub_apply]; ring

/-- The projection leaves something orthogonal to `V`, so it is the best approximation in `V`. -/
theorem loss_proj (hV : FitSpace V) {e : Fun} (he : Square e) {v : Fun} (hv : v ∈ V) :
    loss e v = loss e (proj V e) + loss (proj V e) v := by
  have h1 := isProj_proj hV he
  have h2 := hV.square _ h1.mem
  have h3 := hV.square _ hv
  rw [loss_expand he h3, loss_expand he h2, loss_expand h2 h3, pair_comm v e, pair_comm v (proj V e),
    h1.eq v hv, pair_comm (proj V e) e, ← h1.eq _ h1.mem]
  ring

theorem proj_best (hV : FitSpace V) {e : Fun} (he : Square e) {v : Fun} (hv : v ∈ V) :
    loss e (proj V e) ≤ loss e v := by
  rw [loss_proj hV he hv]; linarith [loss_nonneg (proj V e) v]

/-- **The two parts are orthogonal**: ‖h - f‖² = ‖(I - P)(g - f)‖² + ‖Pξ‖². -/
theorem oneStep_loss (hV : FitSpace V) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hf : Square f) (hg : Square g) :
    loss f (oneStep V X g) = loss (g - f) (proj V (g - f)) + pair (noise V X f) (noise V X f) := by
  have he := hg.sub hf
  have hp := isProj_proj hV he
  have hn := (noise_represents hV hX hf).mem
  have hps := hV.square _ hp.mem
  have hns := hV.square _ hn
  have h1 : loss f (oneStep V X g) = loss (proj V (g - f) - noise V X f) (g - f) := by
    simp only [loss]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => ?_
    rw [oneStep_sub hV X hf hg ⟨hx.1.le, hx.2⟩]
    simp only [Pi.sub_apply]; ring
  rw [h1, loss_comm, loss_proj hV he (sub_mem hp.mem hn), loss_pair (proj V (g - f)), sub_sub_cancel_left]
  congr 1
  simp [pair]

/-! ## Separate pieces on equal cells -/

theorem count_equal {j : ℕ} (hj : j < K) {x : ℝ} (hx : x ∈ Ico ((j:ℝ) / K) ((j + 1 : ℕ) / K)) :
    #{z ∈ equalCuts K | z ≤ x} = j := by
  have hK : (0:ℝ) < K := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have hi : Function.Injective fun j : ℕ => (j:ℝ) / K := fun a b h => by
    simpa [hK.ne'] using h
  have h1 : {z ∈ equalCuts K | z ≤ x} = (Finset.Ioc 0 j).image fun j : ℕ => (j:ℝ) / K := by
    ext z
    simp only [equalCuts, Finset.mem_filter, Finset.mem_image, Finset.mem_Ioo, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h⟩
      have := (div_lt_div_iff_of_pos_right hK).mp (h.trans_lt hx.2)
      exact ⟨i, ⟨hi.1, Nat.lt_succ_iff.mp (by exact_mod_cast this)⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, ⟨hi.1, hi.2.trans_lt hj⟩, rfl⟩, le_trans ?_ hx.1⟩
      gcongr; exact_mod_cast hi.2
  rw [h1, Finset.card_image_of_injective _ hi]; simp

theorem sq_integral_abs_le {a b : ℝ} (hab : a < b) (h1 : IntervalIntegrable (fun x => |d x|) volume a b)
    (h2 : IntervalIntegrable (fun x => d x ^ 2) volume a b) :
    (∫ x in a..b, |d x|) ^ 2 ≤ (b - a) * ∫ x in a..b, d x ^ 2 := by
  have hw : 0 < b - a := sub_pos.mpr hab
  set I := ∫ x in a..b, |d x|
  have h3 : 0 ≤ ∫ x in a..b, (|d x| - I / (b - a)) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have h4 : ∫ x in a..b, (|d x| - I / (b - a)) ^ 2 =
      (∫ x in a..b, d x ^ 2) - 2 * (I / (b - a)) * I + (b - a) * (I / (b - a)) ^ 2 := by
    have e (x : ℝ) : (|d x| - I / (b - a)) ^ 2 =
        d x ^ 2 - 2 * (I / (b - a)) * |d x| + (I / (b - a)) ^ 2 := by
      rw [sub_sq, sq_abs]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (h2.sub (h1.const_mul _)) (by simp),
      intervalIntegral.integral_sub h2 (h1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  have h5 : (∫ x in a..b, d x ^ 2) - 2 * (I / (b - a)) * I + (b - a) * (I / (b - a)) ^ 2 =
      ((b - a) * (∫ x in a..b, d x ^ 2) - I ^ 2) / (b - a) := by
    field_simp; ring
  rw [h4, h5] at h3
  have := mul_nonneg h3 hw.le
  rw [div_mul_cancel₀ _ hw.ne'] at this
  linarith

/-- **Approximation.** The difference of two functions in H^s is close to separate pieces of order `s` on `K`
equal cells: the squared distance is at most K^(-2s) ∫ (g^(s) - f^(s))². -/
theorem exists_close (hs : 1 ≤ s) (hK : 0 < K) (hf : Hs s f) (hg : Hs s g) :
    ∃ v ∈ pieces s (equalCuts K),
      loss (g - f) v ≤ (1 / (K:ℝ)) ^ (2 * s) * loss (iteratedDeriv s f) (iteratedDeriv s g) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  set d : Fun := iteratedDeriv (m + 1) g - iteratedDeriv (m + 1) f
  have hd : Square d := hg.square.sub hf.square
  let c : ℕ → ℝ := fun j => j / K
  have hc (j : ℕ) : c (j + 1) - c j = 1 / K := by simp only [c]; push_cast; ring
  have hmem {j : ℕ} (hj : j ≤ K) : c j ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hK0.le⟩
  have hsub {j : ℕ} (hj : j < K) : uIcc (c j) (c (j + 1)) ⊆ uIcc 0 1 :=
    uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact hmem hj.le)
      (by rw [uIcc_of_le zero_le_one]; exact hmem hj)
  have hlt (j : ℕ) : c j < c (j + 1) := by
    have := hc j
    have : (0:ℝ) < 1 / K := by positivity
    linarith
  have hT (j : ℕ) : ∃ p ∈ degreeLT ℝ (m + 1), j < K → ∀ y ∈ Icc (c j) (c (j + 1)),
      (g - f) y = p.eval y + (-1) ^ (m + 1) * ∫ t in y..c (j + 1), (t - y) ^ m / m ! * d t := by
    by_cases hj : j < K
    · obtain ⟨p, hp, h1⟩ := exists_taylor hg (hmem hj)
      obtain ⟨q, hq, h2⟩ := exists_taylor hf (hmem hj)
      refine ⟨p - q, sub_mem hp hq, fun _ y hy => ?_⟩
      have hy0 : 0 ≤ y := (hmem hj.le).1.trans hy.1
      have hi {u : Fun} (hu : Square u) :
          IntervalIntegrable (fun t => (t - y) ^ m / m ! * u t) volume y (c (j + 1)) := by
        refine (hu.int.mono_set ?_).continuousOn_mul (by fun_prop)
        exact uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact ⟨hy0, hy.2.trans (hmem hj).2⟩)
          (by rw [uIcc_of_le zero_le_one]; exact hmem hj)
      have e : ∫ t in y..c (j + 1), (t - y) ^ m / m ! * d t =
          (∫ t in y..c (j + 1), (t - y) ^ m / m ! * iteratedDeriv (m + 1) g t) -
            ∫ t in y..c (j + 1), (t - y) ^ m / m ! * iteratedDeriv (m + 1) f t := by
        rw [← intervalIntegral.integral_sub (hi hg.square) (hi hf.square)]
        exact intervalIntegral.integral_congr fun t _ => by simp only [d, Pi.sub_apply]; ring
      rw [Pi.sub_apply, h1 y ⟨hy0, hy.2⟩, h2 y ⟨hy0, hy.2⟩, e, eval_sub]; ring
    · exact ⟨0, zero_mem _, fun h => absurd h hj⟩
  choose p hp hT using hT
  let v : Fun := fun x => (p #{z ∈ equalCuts K | z ≤ x}).eval x
  have hv : v ∈ pieces (m + 1) (equalCuts K) := ⟨p, hp, fun _ => rfl⟩
  have hsq : Square (v - (g - f)) :=
    (pieces_square hv).sub (hg.continuousOn.square.sub hf.continuousOn.square)
  have hi1 : IntervalIntegrable (fun x => (v x - (g - f) x) ^ 2) volume 0 1 := by
    simpa only [← sq, Pi.sub_apply] using hsq.mul hsq
  have hi2 : IntervalIntegrable (fun x => d x ^ 2) volume 0 1 := by simpa only [← sq] using hd.mul hd
  refine ⟨v, hv, ?_⟩
  have cell {j : ℕ} (hj : j < K) : ∫ x in c j..c (j + 1), (v x - (g - f) x) ^ 2 ≤
      (1 / (K:ℝ)) ^ (2 * (m + 1)) * ∫ x in c j..c (j + 1), d x ^ 2 := by
    have hab := hlt j
    have hda : IntervalIntegrable (fun x => |d x|) volume (c j) (c (j + 1)) :=
      (hd.int.mono_set (hsub hj)).abs
    have hCS := sq_integral_abs_le hab hda (hi2.mono_set (hsub hj))
    rw [hc] at hCS
    set w : ℝ := 1 / K
    have hw : 0 < w := by positivity
    have hpt : ∀ x ∈ Ioo (c j) (c (j + 1)),
        (v x - (g - f) x) ^ 2 ≤ w ^ (2 * m + 1) * ∫ x in c j..c (j + 1), d x ^ 2 := by
      intro x hx
      have h1 : v x - (g - f) x = -((-1) ^ (m + 1) * ∫ t in x..c (j + 1), (t - x) ^ m / m ! * d t) := by
        rw [hT j hj x ⟨hx.1.le, hx.2.le⟩]
        simp only [v]
        rw [count_equal hj ⟨hx.1.le, hx.2⟩]; ring
      have h2 : |∫ t in x..c (j + 1), (t - x) ^ m / m ! * d t| ≤ w ^ m * ∫ t in c j..c (j + 1), |d t| := by
        have h3 : IntervalIntegrable (fun t => |d t|) volume x (c (j + 1)) := hda.mono_set (by
          rw [uIcc_of_le hx.2.le, uIcc_of_le hab.le]; exact Icc_subset_Icc hx.1.le le_rfl)
        calc |∫ t in x..c (j + 1), (t - x) ^ m / m ! * d t|
            ≤ ∫ t in x..c (j + 1), w ^ m * |d t| := by
              rw [← Real.norm_eq_abs]
              refine intervalIntegral.norm_integral_le_of_norm_le hx.2.le (.of_forall fun t ht => ?_)
                (h3.const_mul _)
              have h4 : 0 ≤ t - x := by linarith [ht.1]
              have h5 : t - x ≤ w := by linarith [ht.2, hx.1, hc j]
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
              gcongr
              refine (div_le_self (by positivity) ?_).trans (pow_le_pow_left₀ h4 h5 m)
              exact_mod_cast m.factorial_pos
          _ = w ^ m * ∫ t in x..c (j + 1), |d t| := intervalIntegral.integral_const_mul _ _
          _ ≤ w ^ m * ∫ t in c j..c (j + 1), |d t| := by
              gcongr
              exact intervalIntegral.integral_mono_interval hx.1.le hx.2.le le_rfl
                (.of_forall fun _ => abs_nonneg _) hda
      calc (v x - (g - f) x) ^ 2 = |∫ t in x..c (j + 1), (t - x) ^ m / m ! * d t| ^ 2 := by
            rw [h1, sq_abs, neg_sq, mul_pow, ← pow_mul, mul_comm (m + 1), pow_mul]; norm_num
        _ ≤ (w ^ m * ∫ t in c j..c (j + 1), |d t|) ^ 2 := by gcongr
        _ = w ^ (2 * m) * (∫ t in c j..c (j + 1), |d t|) ^ 2 := by ring
        _ ≤ w ^ (2 * m) * (w * ∫ x in c j..c (j + 1), d x ^ 2) := by gcongr
        _ = _ := by ring
    calc ∫ x in c j..c (j + 1), (v x - (g - f) x) ^ 2
        ≤ ∫ _ in c j..c (j + 1), w ^ (2 * m + 1) * ∫ x in c j..c (j + 1), d x ^ 2 :=
          intervalIntegral.integral_mono_on_of_le_Ioo hab.le (hi1.mono_set (hsub hj)) (by simp) hpt
      _ = _ := by
          rw [intervalIntegral.integral_const, hc, smul_eq_mul]; ring
  have e1 : ∫ x in (0:ℝ)..1, (v x - (g - f) x) ^ 2 =
      ∑ j ∈ Finset.range K, ∫ x in c j..c (j + 1), (v x - (g - f) x) ^ 2 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := c) fun j hj => hi1.mono_set (hsub hj)]
    simp [c, hK0.ne']
  have e2 : ∫ x in (0:ℝ)..1, d x ^ 2 = ∑ j ∈ Finset.range K, ∫ x in c j..c (j + 1), d x ^ 2 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := c) fun j hj => hi2.mono_set (hsub hj)]
    simp [c, hK0.ne']
  have e3 : loss (iteratedDeriv (m + 1) f) (iteratedDeriv (m + 1) g) = ∫ x in (0:ℝ)..1, d x ^ 2 := rfl
  rw [e3, loss, e1, e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => cell (Finset.mem_range.mp hj)

/-- **Proposition 6 at a fixed sample.** Take separate pieces of order `s` on `K` equal cells. The loss of the
corrected pilot is at most K^(-2s) ∫ (g^(s) - f^(s))² plus the square of the noise. -/
theorem oneStep_bound (hs : 1 ≤ s) (hK : 0 < K) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hf : Hs s f) (hg : Hs s g) :
    loss f (oneStep (pieces s (equalCuts K)) X g) ≤
      (1 / (K:ℝ)) ^ (2 * s) * loss (iteratedDeriv s f) (iteratedDeriv s g) +
        pair (noise (pieces s (equalCuts K)) X f) (noise (pieces s (equalCuts K)) X f) := by
  have hV := FitSpace.pieces s (equalCuts K)
  have hfs := hf.continuousOn.square
  have hgs := hg.continuousOn.square
  obtain ⟨v, hv, h1⟩ := exists_close hs hK hf hg
  rw [oneStep_loss hV hX hfs hgs]
  gcongr
  exact (proj_best hV (hgs.sub hfs) hv).trans h1

end SplineRule
