module

public import SquareRisk.Lower.Sum
public import SquareRisk.Lower.Cut

/-! # The lower bound for the best bins, without a bound on f

`squareLower_of`: the lower bound follows from the limit of one block. The proof is that of
`RoughRisk.Lower.Main`. There the points with a large slope are left out. Here the points with a
large value of f are left out too. For the rest f x ≤ R takes the place of f ≤ M. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Lower
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk

variable {f D : ℝ → ℝ} {R K θ ε ς : ℝ} {T k : ℕ}

/-- Points where f is positive, and the slope and f are at most R. -/
def low (f D : ℝ → ℝ) (R : ℝ) : Set ℝ := {x | |D x| ≤ R ∧ f x ≤ R ∧ 0 < f x}

theorem low_measurable (h : SDens f) (hD : Measurable D) (R : ℝ) : MeasurableSet (low f D R) :=
  (measurableSet_le (continuous_abs.measurable.comp hD) measurable_const).inter
    ((measurableSet_le h.meas measurable_const).inter (measurableSet_lt measurable_const h.meas))

theorem rateAt_nonneg (h : SDens f) (D : ℝ → ℝ) (x : ℝ) : 0 ≤ rateAt f D x :=
  Real.rpow_nonneg (mul_nonneg (h.nonneg x) (abs_nonneg _)) _

theorem riskAt_nonneg (h : SDens f) (D : ℝ → ℝ) (T k : ℕ) (x : ℝ) : 0 ≤ riskAt f D T k x :=
  modelRisk_nonneg _ (h.nonneg x) (by positivity) _

theorem riskAt_measurable (h : SDens f) (hD : Measurable D) (T k : ℕ) :
    Measurable (riskAt f D T k) :=
  (modelRisk_continuous (1/k) (T*k)).measurable.comp
    ((continuous_abs.measurable.comp hD).prodMk h.meas)

/-- The points with a large slope or a large value have a small part in the constant. -/
theorem low_large (h : SDens f) (hD : Measurable D) (hi : Integrable (rateAt f D) unitVol)
    (hς : 0 < ς) : ∃ R : ℝ, 0 ≤ R ∧ sharpC * (∫ x, rateAt f D x ∂unitVol) - ς ≤
      ∫ x, (low f D R).indicator (fun x => sharpC * rateAt f D x) x ∂unitVol := by
  have h0 (x : ℝ) : 0 ≤ sharpC * rateAt f D x := mul_nonneg sharpC_nonneg (rateAt_nonneg h D x)
  have h1 : Tendsto (fun R : ℕ => ∫ x, (low f D R).indicator (fun x => sharpC * rateAt f D x) x
      ∂unitVol) atTop (𝓝 (∫ x, sharpC * rateAt f D x ∂unitVol)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => sharpC * rateAt f D x) (fun R => ?_)
      (hi.const_mul _) (fun R => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact (hi.const_mul _).aestronglyMeasurable.indicator (low_measurable h hD _)
    · exact (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (h0 x))
    · rcases (h.nonneg x).eq_or_lt with h2 | h2
      · have h3 : sharpC * rateAt f D x = 0 := by
          rw [rateAt, ← h2, zero_mul, Real.zero_rpow (by norm_num), mul_zero]
        refine tendsto_const_nhds.congr fun R => ?_
        simp only [indicator_apply, h3, ite_self]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
        (max |D x| (f x))] with R hR
      have h3 := max_le_iff.mp hR
      rw [indicator_of_mem (show x ∈ low f D R from ⟨h3.1, h3.2, h2⟩)]
  rw [integral_const_mul] at h1
  obtain ⟨R, hR⟩ := (h1.eventually_const_lt (sub_lt_self _ hς)).exists
  exact ⟨R, R.cast_nonneg, hR.le⟩

/-- The model risk at these points is not cut off and is at least the constant. -/
theorem low_ge (h : SDens f) (hD : Measurable D) (hT : 0 < T) (hk : 0 < k) (hR : 0 ≤ R) :
    ∫ x, (low f D R).indicator (fun x => sharpC * rateAt f D x) x ∂unitVol ≤
      1/T * ∫ x, (low f D R).indicator
        (fun x => min (riskAt f D T k x) (T*(R^2/12+R))) x ∂unitVol := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hK : 0 ≤ T*(R^2/12+R) := by positivity
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (Integrable.const_mul ?_ _)
    (ae_of_all _ fun x => ?_)
  · exact indicator_nonneg (fun x _ => mul_nonneg sharpC_nonneg (rateAt_nonneg h D x)) x
  · refine Integrable.indicator (Integrable.of_bound ((riskAt_measurable h hD T k).min
      measurable_const).aestronglyMeasurable (T*(R^2/12+R)) (ae_of_all _ fun x => ?_))
      (low_measurable h hD R)
    rw [Real.norm_of_nonneg (le_min (riskAt_nonneg h D T k x) hK)]
    exact min_le_right _ _
  · by_cases hx : x ∈ low f D R
    · simp only [indicator_of_mem hx]
      have h1 : riskAt f D T k x ≤ T*(R^2/12+R) := by
        refine (modelRisk_le (h.nonneg x) hT hk).trans ?_
        have h2 := pow_le_pow_left₀ (abs_nonneg _) (show |D x| ≤ R from hx.1) 2
        have h3 : f x ≤ R := hx.2.1
        gcongr
      rw [min_eq_left h1]
      have h3 := modelRisk_ge (abs_nonneg (D x)) (h.nonneg x) (one_div_pos.mpr hk')
        (Nat.mul_pos hT hk)
      rw [one_div_mul_eq_div, le_div_iff₀ hT']
      refine le_of_eq_of_le ?_ h3
      rw [mul_comm |D x|, rateAt]; push_cast; field_simp
    · simp only [indicator_of_notMem hx, mul_zero, le_refl]

/-- The limit of one block at the points with a slope, for this f. -/
def BlockAt (f : ℝ → ℝ) : Prop := ∀ T k : ℕ, 0 < T → 0 < k → ∀ x ∈ Ioo (0:ℝ) 1, ∀ d,
  SlopeAt f x d → Tendsto (fun n : ℕ => blockRisk f n (blocks T n) (T*k) ⌊(blocks T n:ℝ) * x⌋₊)
    atTop (𝓝 (modelRisk |d| (f x) (1/k) (T*k)))

/-- **The average over the good blocks.** -/
theorem low_average (hB : BlockAt f) (h : SDens f) (hD : Measurable D)
    (hs : ∀ᵐ x ∂unitVol, 0 < f x → SlopeAt f x (D x)) (hT : 0 < T) (hk : 0 < k)
    (hθ : 0 < θ) (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ => ∫ x, (low f D R).indicator (fun x =>
      if NearSq f (blocks T n) ⌊(blocks T n:ℝ)*x⌋₊ R (R+R) θ then
        min (blockRisk f n (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊) K else 0) x ∂unitVol) atTop
      (𝓝 (∫ x, (low f D R).indicator (fun x => min (riskAt f D T k x) K) x ∂unitVol)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => K) (fun n => ?_)
    (integrable_const K) (fun n => ae_of_all _ fun x => ?_) ?_
  · exact ((step_measurable (fun J => if NearSq f (blocks T n) J R (R+R) θ then
      min (blockRisk f n (blocks T n) (T*k) J) K else 0) _).indicator
        (low_measurable h hD R)).aestronglyMeasurable
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    split_ifs
    · rw [Real.norm_of_nonneg (le_min (blockRisk_nonneg _ _ _ _ _) hK)]
      exact min_le_right _ _
    · simpa using hK
  · filter_upwards [ae_Ioo, hs] with x hx hd
    by_cases hxS : x ∈ low f D R
    · simp only [indicator_of_mem hxS]
      refine ((hB T k hT hk x hx (D x) (hd hxS.2.2)).min tendsto_const_nhds).congr' ?_
      filter_upwards [near_sq h hT hx.1.le (hd hxS.2.2) hθ hxS.1 hxS.2.1] with n hn
      rw [ite_eq_left hn]
    · simp only [indicator_of_notMem hxS]; exact tendsto_const_nhds

/-- The lower bound with a factor close to one. -/
theorem lower_factor (hB : BlockAt f) (h : SDens f) (hD : Measurable D)
    (hs : ∀ᵐ x ∂unitVol, 0 < f x → SlopeAt f x (D x)) (hi : Integrable (rateAt f D) unitVol)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop, sharpC * (∫ x, rateAt f D x ∂unitVol) - 13*ς ≤
      (1+8*ε) * ((n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n) := by
  obtain ⟨W, hW, hg⟩ := sq_mean
  have hg := hg h
  obtain ⟨R, hR0, hΛ⟩ := low_large h hD hi hς
  obtain ⟨T, k, η, hT, hk, hη, hη1, hkη, hTδ, e1, e2, e3⟩ :=
    params (S := R+R+1) (M := W) (γ := 2*R^2) (δ := ς/(36*R^2+1)) (by positivity) hε hς
      (by positivity)
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  let A := 5*(1+1/ε) + 4*(8*T/(ε*η^2)) + 16
  have hA : 0 < A := by positivity
  obtain ⟨θ, hθ, hθA⟩ : ∃ θ : ℝ, 0 < θ ∧ A*θ^2*(T:ℝ)^2 ≤ ς := by
    refine ⟨√(ς/(A*(T:ℝ)^2)), by positivity, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  have hE : goodErr T R θ ε η * (T:ℝ)^2 ≤ 3*ς := by
    have h1 : goodErr T R θ ε η * (T:ℝ)^2 =
        2*η*(2*R^2)*T + 36*R^2*(3/T) + A*θ^2*(T:ℝ)^2 := by
      simp only [goodErr, A]; field_simp; ring
    have h2 : 36*R^2*(3/T) ≤ ς := by
      refine (mul_le_mul_of_nonneg_left hTδ (by positivity)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  let K := T*(R^2/12+R)
  have hK : 0 ≤ K := by positivity
  have hlim := ((blocks_ratio T).mul (low_average (R := R) hB h hD hs hT0 hk hθ hK)).sub
    (errors_tendsto hT0 (4*(8*T/(ε*η^2))) (√(W*T*k)) ((R+R+1)/k) (4*(16*√W)) (3*(R+R+1)*√T)
      (goodErr T R θ ε η))
  have hlt : sharpC * (∫ x, rateAt f D x ∂unitVol) - 13*ς <
      1/T * (∫ x, (low f D R).indicator (fun x => min (riskAt f D T k x) K) x ∂unitVol) -
        (4*(8*T/(ε*η^2)) * (√(W*T*k) * ((R+R+1)/k)) / T + 4*(16*√W) * (3*(R+R+1)*√T) / T +
        goodErr T R θ ε η * (T:ℝ)^2) := by
    have h1 := low_ge h hD hT0 hk hR0
    have h2 : 4*(8*T/(ε*η^2)) * (√(W*T*k) * ((R+R+1)/k)) / T =
        4*(8/(ε*η^2) * (√(W*T*k) * ((R+R+1)/k))) := by field_simp
    have h3 : 4*(16*√W) * (3*(R+R+1)*√T) / T = 4*(16*√W * (3*(R+R+1)*√T) / T) := by ring
    rw [h2, h3]
    linarith
  filter_upwards [hlim.eventually_const_lt hlt,
    hg T k R (R+R) θ ε η K hT hk (by positivity) hε hε1 hη hη1 hkη, eventually_gt_atTop 0]
    with n h1 h2 hn
  have hN := blocks_pos hT0 hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  let F (J : ℕ) : ℝ := if NearSq f (blocks T n) J R (R+R) θ then
    min (blockRisk f n (blocks T n) (T*k) J) K else 0
  have hF (J : ℕ) : 0 ≤ F J := by
    simp only [F]; split_ifs
    exacts [le_min (blockRisk_nonneg _ _ _ _ _) hK, le_rfl]
  have h3 : ∫ x, (low f D R).indicator (fun x => F ⌊(blocks T n:ℝ)*x⌋₊) x ∂unitVol ≤
      (∑ J ∈ Finset.range (blocks T n), F J)/blocks T n := by
    rw [← step_integral F hN]
    refine integral_mono ((step_integrable F _).indicator (low_measurable h hD R))
      (step_integrable F _) fun x => ?_
    exact indicator_le_self' (fun _ _ => hF _) x
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (blocks T n:ℝ)/(n:ℝ)^(1/3:ℝ))
  have h5 : (blocks T n:ℝ)/(n:ℝ)^(1/3:ℝ) * ((∑ J ∈ Finset.range (blocks T n), F J)/blocks T n) =
      (∑ J ∈ Finset.range (blocks T n), F J)/(n:ℝ)^(1/3:ℝ) := by field_simp
  rw [h5] at h4
  have h6 := div_le_div_of_nonneg_right h2 ht.le
  rw [add_div] at h6
  rw [scaled_eq hn, ← mul_div_assoc (1+8*ε)]
  change (∑ J ∈ Finset.range (blocks T n), F J)/(n:ℝ)^(1/3:ℝ) ≤ _ at h6
  change _ < _ * (∫ x, (low f D R).indicator (fun x => F ⌊(blocks T n:ℝ)*x⌋₊) x ∂unitVol) - _ at h1
  linarith

end OracleCount.SquareRisk.Lower
