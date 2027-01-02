module
public import Penalised.FastShapeLinear
import Mathlib.Tactic

/-! Replace the actual fitted residual by the deterministic cubic trend
on a long bin. The power expansion has a vanishing absolute error before
the O(√(L log L)) approximation to the squared count increment. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeTrend
open Real Set Filter Topology ScanPower ScanSampleRate

variable {n : ℕ} {X : Fin n → ℝ} {f g : ℝ → ℝ}
  {α z b U K w h β y v D M S C R L l r t u : ℝ}

def coeff (b U C R M S : ℝ) := ShapeLinear.coeff b U C R M S + 1

theorem coeff_pos (hb : 0 < b) (hU : 0 ≤ U) (hC : 0 ≤ C) (hR : 0 ≤ R) (M S : ℝ) :
    0 < coeff b U C R M S :=
  add_pos_of_nonneg_of_pos (ShapeLinear.coeff_nonneg hb hU hC hR M S) zero_lt_one

/-- Error in the power expansion, uniform over prices in [0,2L]. -/
def remainder (n : ℕ) (L h w K α b U C R M S : ℝ) :=
  (modulus (α-1)*(ShapeLinear.trendCoeff R S/b + ShapeLinear.coeff b U C R M S) +
    2*modulus α) * (ShapeResidual.relative n w K b (S*R+M) h * L)

structure Ready (n : ℕ) (L h w β K α b U C R M S : ℝ) : Prop where
  linear : ShapeLinear.Ready n L h β
  width : 0 < w
  relative : ShapeResidual.relative n w K b (S*R+M) h ≤ 1/2
  error : remainder n L h w K α b U C R M S ≤ 1

section Regime
variable {ι : Type*} {a : Filter ι} {N : ι → ℕ} {V H W : ι → ℝ}

theorem remainder_limit (reg : Regime a N V H W) (hk : 0 ≤ K) (α b U C R M S : ℝ) :
    Tendsto (fun i => remainder (N i) (V i) (H i) (W i) K α b U C R M S) a (𝓝 0) := by
  have hh : Tendsto (fun i => H i * V i) a (𝓝 0) := by
    simpa only [rpow_one] using reg.h_pow (by norm_num : (0:ℝ)<1) 1
  have hr := ((ShapeHeight.rate_level_limit reg hk).add (hh.const_mul (S*R+M))).div_const (b/2)
  have he := hr.const_mul
    (modulus (α-1)*(ShapeLinear.trendCoeff R S/b + ShapeLinear.coeff b U C R M S) + 2*modulus α)
  rw [mul_zero,add_zero,zero_div,mul_zero] at he
  exact he.congr fun i => by unfold remainder ShapeResidual.relative; ring

theorem eventually_ready (reg : Regime a N V H W) (hβ : 0 < β) (hb : 0 < b) (hk : 0 ≤ K)
    (α U C R M S : ℝ) :
    ∀ᶠ i in a, Ready (N i) (V i) (H i) (W i) β K α b U C R M S := by
  filter_upwards [ShapeLinear.eventually_ready reg hβ,reg.pos_w,
    ShapeResidual.eventually_ready reg hb hk (S*R+M) α,
    (remainder_limit reg hk α b U C R M S).eventually (gt_mem_nhds zero_lt_one)]
      with i hi hw hr he
  exact ⟨hi,hw,hr.radius,he.le⟩

end Regime

theorem expansion (ready : Ready n L h w β K α b U C R M S) (ha : 0 ≤ α)
    (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b) (hv : b ≤ v)
    (hg : ShapeHeight.Heights f X w b U K) (hz : z ∈ Icc 0 (2*L))
    (hl : 0 ≤ l) (hr : r ≤ 1) (he : w ≤ r-l)
    (h₁ : |l-y| ≤ R*h) (h₂ : |r-y| ≤ R*h) (hD : |D| ≤ S)
    (ht : ∀ x ∈ Icc l r, |f x - v - D*(x-y)| ≤ M*h^(1+β))
    (hZ : score (densLaw f) (Ico l r) X ^ 2 ≤ C * log L) :
    |ShapeMerge.cost α z v X l r - increment v X l r ^ 2| ≤
      remainder n L h w K α b U C R M S := by
  have hlt := sub_pos.mp (ready.width.trans_le he)
  have hR := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h₁) ready.linear.pos
  have hm := ShapeLinear.mean_shift ready.linear hf.cont hlt h₁ h₂ hD ht
  have hv' := hb.trans_le hv
  have hh : |sampleHeight X l r / v-1| ≤ ShapeResidual.relative n w K b (S*R+M) h := by
    have hu := (abs_sub_le (sampleHeight X l r) (ShapeResidual.avg f l r) v).trans
      (add_le_add (hg l r hl hr he).2.1 hm)
    rw [div_sub_one hv'.ne',abs_div,abs_of_pos hv']
    exact div_le_div₀ ((abs_nonneg _).trans hu) hu (half_pos hb) (by linarith)
  have hρ := (abs_nonneg _).trans hh
  have hi := ShapeLinear.cap ready.linear hf hs hb hv hl hlt hr hR h₁ h₂ hD ht hZ
  have hn : 0 < n := by have := ready.linear.size; omega
  have hc := ScanPower.cell hn ha hv' hlt ready.relative hh z
  rw [abs_of_nonneg hz.1] at hc
  rw [ShapeMerge.cost,show ∀ p d x : ℝ, p + d - x = p - (x-d) by intros; ring]
  refine hc.trans ?_
  unfold remainder
  linarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg (mod_nonneg (α-1)) hρ),
    mul_le_mul_of_nonneg_right hz.2 (mul_nonneg (mod_nonneg α) hρ)]


/-- Actual costs presented by physical endpoints. -/
theorem coordinates (ready : Ready n L h w β K α b U C R M S) (ha : 0 ≤ α)
    (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b) (hv : b ≤ v)
    (hg : ShapeHeight.Heights f X w b U K) (hz : z ∈ Icc 0 (2*L))
    (hl : 0 ≤ l) (hr : r ≤ 1) (he : w ≤ r-l)
    (h₁ : |l-y| ≤ R*h) (h₂ : |r-y| ≤ R*h) (hD : |D| ≤ S)
    (ht : ∀ x ∈ Icc l r, |f x - v - D*(x-y)| ≤ M*h^(1+β))
    (hZ : score (densLaw f) (Ico l r) X ^ 2 ≤ C * log L) :
    |ShapeMerge.cost α z v X l r - D^2/v*L*ShapeLinear.profile ((l-y)/h) ((r-y)/h)| ≤
      coeff b U C R M S * √(L*log L) := by
  have he' := sub_pos.mp (ready.width.trans_le he)
  have hc := expansion ready ha hf hs hb hv hg hz hl hr he h₁ h₂ hD ht hZ
  have hx := ShapeLinear.coordinates ready.linear hf hs hb hv hl he' hr h₁ h₂ hD ht hZ
  have hu : 1 ≤ √(L*log L) :=
    one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le ready.linear.level ready.linear.large)
  refine (abs_sub_le _ (increment v X l r ^ 2) _).trans ?_
  rw [coeff,add_mul,one_mul,add_comm (_ * √(L*log L))]
  exact add_le_add (hc.trans (ready.error.trans hu)) hx

/-- In local coordinates the first part of the main term telescopes
exactly. The second part is the negative cubic spacing cost. -/
theorem approximation (ready : Ready n L h w β K α b U C R M S) (ha : 0 ≤ α)
    (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b) (hv : b ≤ v)
    (hg : ShapeHeight.Heights f X w b U K) (hz : z ∈ Icc 0 (2*L))
    (hl : 0 ≤ l) (hr : r ≤ 1) (he : w ≤ r-l)
    (hl' : l = y+h*t) (hr' : r = y+h*u) (h₁ : |t| ≤ R) (h₂ : |u| ≤ R) (hD : |D| ≤ S)
    (ht : ∀ x ∈ Icc l r, |f x - v - D*(x-y)| ≤ M*h^(1+β))
    (hZ : score (densLaw f) (Ico l r) X ^ 2 ≤ C * log L) :
    |ShapeMerge.cost α z v X l r - D^2/v*L*ShapeLinear.profile t u| ≤
      coeff b U C R M S * √(L*log L) := by
  have hh := ready.linear.pos
  have h₃ : |l-y| ≤ R*h := by
    rw [hl',add_sub_cancel_left,abs_mul,abs_of_pos hh,mul_comm]
    exact mul_le_mul_of_nonneg_right h₁ hh.le
  have h₄ : |r-y| ≤ R*h := by
    rw [hr',add_sub_cancel_left,abs_mul,abs_of_pos hh,mul_comm]
    exact mul_le_mul_of_nonneg_right h₂ hh.le
  have hc := coordinates ready ha hf hs hb hv hg hz hl hr he h₃ h₄ hD ht hZ
  rwa [show (l-y)/h = t by rw [hl',add_sub_cancel_left,mul_div_cancel_left₀ _ hh.ne'],
    show (r-y)/h = u by rw [hr',add_sub_cancel_left,mul_div_cancel_left₀ _ hh.ne']] at hc

/-- A single starting index works for all eligible windows, all samples
on the simultaneous event, and all prices in the indicated interval.
The local reference height and derivative are evaluated at y. -/
theorem uniform {ι : Type*} {a : Filter ι} {N : ι → ℕ} {V H W : ι → ℝ}
    (reg : Regime a N V H W) (hβ : 0 < β) (hb : 0 < b) (hk : 0 ≤ K)
    (ha : 0 ≤ α) (hM : 0 ≤ M) (U C R S : ℝ) :
    ∀ᶠ i in a, ∀ {f g F : ℝ → ℝ} {X : Fin (N i) → ℝ} {p q y z l r : ℝ},
      Dens f g → Slopes f b U → ShapeHeight.Heights f X (W i) b U K →
      z ∈ Icc 0 (2*V i) → 0 ≤ l → r ≤ 1 → W i ≤ r-l →
      |l-y| ≤ R*H i → |r-y| ≤ R*H i → p ≤ l → r ≤ q → y ∈ Icc p q →
      b ≤ f y → |F y| ≤ S →
      (∀ x ∈ Ioo p q, HasDerivAt f (F x) x) →
      (∀ x ∈ Ioo p q, |F x - F y| ≤ M * |x-y| ^ β) →
      score (densLaw f) (Ico l r) X ^ 2 ≤ C * log (V i) →
      |ShapeMerge.cost α z (f y) X l r -
        (F y)^2 / f y * V i * ShapeLinear.profile ((l-y)/H i) ((r-y)/H i)| ≤
        coeff b U C R (M*R^(1+β)) S * √(V i * log (V i)) := by
  filter_upwards [eventually_ready reg hβ hb hk α U C R (M*R^(1+β)) S] with
    i hi f g F X p q y z l r hf hs hg hz hl hr he h₁ h₂ hp hq hy hv hD hd ho hZ
  exact coordinates hi ha hf hs hb hv hg hz hl hr he h₁ h₂ hD
    (ShapeLinear.taylor hf.cont.continuousOn hd ho hy hM hβ hi.linear.pos h₁ h₂ hp hq) hZ

end OracleCount.Penalised.Extreme.Fast.ShapeTrend
