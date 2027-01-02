module
public import Penalised.FastShapeResidual
import Mathlib.Tactic

/-! Deterministic approximation of the long-bin increment. The only
stochastic input is the bound on the squared standardised count. No
lower length bound is needed beyond strict positivity. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeLinear
open Real Filter Topology Set ScanPower ScanSampleRate

variable {n : ℕ} {X : Fin n → ℝ} {f g : ℝ → ℝ}
  {b U y v D M S C h β L R l r t u : ℝ}

/-- Contribution before multiplying by L times the squared local slope
divided by the reference height. The first term telescopes. -/
def profile (t u : ℝ) := (u^3-t^3)/3 - (u-t)^3/12

theorem profile_eq (t u : ℝ) : profile t u = (u-t)*((u+t)/2)^2 := by
  unfold profile
  ring

def slopeMean (D y l r : ℝ) := D*((l-y)+(r-y))/2

theorem trend_eq (hc : (n:ℝ)*h^3 = L) (hl : l = y+h*t) (hr : r = y+h*u) (D : ℝ) :
    (n:ℝ)*(r-l)*slopeMean D y l r ^ 2 = D^2*L*profile t u := by
  rw [hl,hr,← hc,profile_eq,slopeMean]
  ring

/-- Apply the mean value theorem to the primitive after subtracting
the primitive of the affine approximation. The error in the average
does not deteriorate as the bin gets narrower. -/
theorem average (hf : Continuous f) (he : l < r) {E : ℝ}
    (ht : ∀ z ∈ Icc l r, |f z - v - D*(z-y)| ≤ E) :
    |ShapeResidual.avg f l r - v - slopeMean D y l r| ≤ E := by
  let F := fun x => prim f x - (x-y)*v - D*(x-y)^2/2
  have hd (z : ℝ) : HasDerivAt F (f z - v - D*(z-y)) z := by
    have hi := (hasDerivAt_id' z).sub_const y
    convert ((prim_deriv hf z).sub (hi.mul_const v)).sub
      (((hi.pow 2).const_mul D).div_const 2) using 1
    ring
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  obtain ⟨z,hz,heq⟩ := exists_hasDerivAt_eq_slope F (fun z => f z - v - D*(z-y)) he
    hc.continuousOn fun z _ => hd z
  refine le_trans (le_of_eq ?_) (ht z (Ioo_subset_Icc_self hz))
  congr 1
  rw [heq,ShapeResidual.avg,slopeMean]
  unfold F
  field_simp
  ring

structure Ready (n : ℕ) (L h β : ℝ) : Prop where
  size : 2 ≤ n
  large : 1 ≤ log L
  level : 1 ≤ L
  pos : 0 < h
  cube : (n:ℝ)*h^3 = L
  remainder : L * (h^β)^2 ≤ 1

theorem eventually_ready {ι : Type*} {a : Filter ι} {N : ι → ℕ} {V H W : ι → ℝ}
    (reg : Regime a N V H W) (hβ : 0 < β) :
    ∀ᶠ i in a, Ready (N i) (V i) (H i) β := by
  have ht := reg.h_pow (show 0 < β*2 by positivity) 1
  filter_upwards [reg.size.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp reg.level).eventually (eventually_ge_atTop 1),
    reg.level.eventually (eventually_ge_atTop 1),reg.pos,reg.cube,
    ht.eventually (gt_mem_nhds zero_lt_one)] with i hn hl hL hp hc hs
  refine ⟨hn,hl,hL,hp,hc,?_⟩
  rw [rpow_one,rpow_mul hp.le,rpow_two,mul_comm] at hs
  exact hs.le

/-- A bound on n times length times the squared error after removing
the linear trend. Its multiplier is log L. -/
def errorCoeff (U C R M : ℝ) := 2*(C*U+2*R*M^2)

/-- The corresponding bound on the deterministic trend, in units L. -/
def trendCoeff (R S : ℝ) := 2*R*(S*R)^2

def coeff (b U C R M S : ℝ) :=
  (errorCoeff U C R M + 2*√(errorCoeff U C R M * trendCoeff R S))/b

theorem compare {q a d A B : ℝ} (hq : 0 ≤ q) (hL : 1 ≤ L)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : q*(a-d)^2 ≤ A*log L) (hd : q*d^2 ≤ B*L) :
    |q*a^2-q*d^2| ≤ (A+2*√(A*B))*√(L*log L) := by
  have hp := zero_lt_one.trans_le hL
  have hl := log_nonneg hL
  have hlog : log L ≤ √(L*log L) := by
    rw [le_sqrt hl (by positivity),sq]
    exact mul_le_mul_of_nonneg_right
      ((log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)) hl
  have hc : |q*d*(a-d)| ≤ √(A*B)*√(L*log L) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow (√(A*B)),sq_sqrt (by positivity),sq_sqrt (by positivity)]
    calc
      _ = (q*(a-d)^2)*(q*d^2) := by ring
      _ ≤ (A*log L)*(B*L) := mul_le_mul ha hd (by positivity) (by positivity)
      _ = _ := by ring
  rw [show q*a^2-q*d^2 = q*(a-d)^2+2*(q*d*(a-d)) by ring,add_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity)]
    exact ha.trans (mul_le_mul_of_nonneg_left hlog hA)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

theorem slopeMean_bound (hl : |l-y| ≤ R*h) (hr : |r-y| ≤ R*h) (hd : |D| ≤ S) :
    |slopeMean D y l r| ≤ S*R*h := by
  rw [slopeMean,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht := (abs_add_le ..).trans (add_le_add hl hr)
  exact (div_le_div_of_nonneg_right
    (mul_le_mul hd ht (by positivity) ((abs_nonneg _).trans hd))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem deterministic (ready : Ready n L h β) (he : l < r)
    (hR : 0 ≤ R) (hl : |l-y| ≤ R*h) (hr : |r-y| ≤ R*h) (hd : |D| ≤ S) :
    (n:ℝ)*(r-l)*slopeMean D y l r ^ 2 ≤ trendCoeff R S * L := by
  have hS := (abs_nonneg _).trans hd
  have hw := sub_pos.mpr he
  have hh := ready.pos
  have hx : r-l ≤ 2*R*h := by linarith [(abs_le.mp hl).1,(abs_le.mp hr).2]
  have hy := slopeMean_bound hl hr hd
  calc
    _ ≤ (n:ℝ)*(2*R*h)*(S*R*h)^2 := by
      rw [← sq_abs (slopeMean ..)]
      gcongr
    _ = _ := by rw [← ready.cube,trendCoeff]; ring

theorem residual (ready : Ready n L h β)
    (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b)
    (hl : 0 ≤ l) (he : l < r) (hr : r ≤ 1)
    (hR : 0 ≤ R) (hd : r-l ≤ 2*R*h)
    (ht : ∀ z ∈ Icc l r, |f z - v - D*(z-y)| ≤ M*h^(1+β))
    (hZ : score (densLaw f) (Ico l r) X ^ 2 ≤ C * log L) :
    (n:ℝ)*(r-l)*(sampleHeight X l r - v - slopeMean D y l r)^2 ≤
      errorCoeff U C R M * log L := by
  have hh := ready.pos
  have hw := sub_pos.mpr he
  have hp := (mul_pos hb hw).trans_le (hs _ _ hl he.le hr).1
  have hm := div_pos hp hw
  have h₁ : (n:ℝ)*(r-l)*(sampleHeight X l r - ShapeResidual.avg f l r)^2 ≤
      C*log L*U := by
    rw [ShapeResidual.score_eq hf hs hb ready.size hl he hr]
    exact mul_le_mul hZ ((div_le_iff₀ hw).mpr (hs _ _ hl he.le hr).2)
      hm.le ((sq_nonneg _).trans hZ)
  have h₂ : (n:ℝ)*(r-l)*(ShapeResidual.avg f l r - v - slopeMean D y l r)^2 ≤
      2*R*M^2*log L := by
    have ha := average hf.cont he ht
    rw [← sq_abs (ShapeResidual.avg .. - _ - _)]
    calc
      _ ≤ (n:ℝ)*(2*R*h)*(M*h^(1+β))^2 := by gcongr
      _ = 2*R*M^2*(L*(h^β)^2) := by rw [← ready.cube,rpow_add hh,rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ready.remainder.trans ready.large) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left
    (sq_nonneg ((sampleHeight X l r - ShapeResidual.avg f l r) -
      (ShapeResidual.avg f l r - v - slopeMean D y l r)))
    (show 0 ≤ (n:ℝ)*(r-l) by positivity)
  unfold errorCoeff
  linarith only [h₁,h₂,h₃]

theorem coeff_nonneg (hb : 0 < b) (hU : 0 ≤ U) (hC : 0 ≤ C) (hR : 0 ≤ R) (M S : ℝ) :
    0 ≤ coeff b U C R M S := by
  unfold coeff errorCoeff
  positivity

/-- A deterministic comparison in physical coordinates. -/
theorem physical (ready : Ready n L h β)
    (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b) (hv : b ≤ v)
    (hl : 0 ≤ l) (he : l < r) (hr : r ≤ 1)
    (hR : 0 ≤ R) (h₁ : |l-y| ≤ R*h) (h₂ : |r-y| ≤ R*h) (hD : |D| ≤ S)
    (ht : ∀ z ∈ Icc l r, |f z - v - D*(z-y)| ≤ M*h^(1+β))
    (hZ : score (densLaw f) (Ico l r) X ^ 2 ≤ C * log L) :
    |increment v X l r ^ 2 - (n:ℝ)*(r-l)*slopeMean D y l r ^ 2/v| ≤
      coeff b U C R M S * √(L*log L) := by
  have hv' := hb.trans_le hv
  have hL := ready.level
  have hp := zero_lt_one.trans_le hL
  have hlog := zero_lt_one.trans_le ready.large
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hZ) hlog
  have hU : 0 ≤ U := by
    have hh := hs 0 1 le_rfl zero_le_one le_rfl
    linarith [hh.1,hh.2]
  have ha : 0 ≤ errorCoeff U C R M := by unfold errorCoeff; positivity
  have hd : 0 ≤ trendCoeff R S := by unfold trendCoeff; positivity
  have hw := sub_pos.mpr he
  have hx : r-l ≤ 2*R*h := by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]
  have hc := compare (by positivity) hL ha hd
    (residual ready hf hs hb hl he hr hR hx ht hZ)
    (deterministic ready he hR h₁ h₂ hD)
  rw [ShapeResidual.increment_eq ready.size he hv' X] at hc
  rw [coeff,div_mul_eq_mul_div]
  rw [show increment v X l r ^ 2 = increment v X l r ^ 2 * v / v by
    rw [mul_div_cancel_right₀ _ hv'.ne'],← sub_div,abs_div,abs_of_pos hv']
  exact div_le_div₀ (by positivity) hc hb hv

/-- In local coordinates the reference term is the common integral of
the squared trend minus the cubic cost of the bin. -/
theorem approximation (ready : Ready n L h β)
    (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b) (hv : b ≤ v)
    (hl : 0 ≤ l) (he : l < r) (hr : r ≤ 1)
    (hl' : l = y+h*t) (hr' : r = y+h*u) (h₁ : |t| ≤ R) (h₂ : |u| ≤ R) (hD : |D| ≤ S)
    (ht : ∀ z ∈ Icc l r, |f z - v - D*(z-y)| ≤ M*h^(1+β))
    (hZ : score (densLaw f) (Ico l r) X ^ 2 ≤ C * log L) :
    |increment v X l r ^ 2 - D^2/v*L*profile t u| ≤
      coeff b U C R M S * √(L*log L) := by
  have hR := (abs_nonneg _).trans h₁
  have h₃ : |l-y| ≤ R*h := by
    rw [hl',add_sub_cancel_left,abs_mul,abs_of_pos ready.pos,mul_comm]
    exact mul_le_mul_of_nonneg_right h₁ ready.pos.le
  have h₄ : |r-y| ≤ R*h := by
    rw [hr',add_sub_cancel_left,abs_mul,abs_of_pos ready.pos,mul_comm]
    exact mul_le_mul_of_nonneg_right h₂ ready.pos.le
  have hh := physical ready hf hs hb hv hl he hr hR h₃ h₄ hD ht hZ
  rwa [trend_eq ready.cube hl' hr',show D^2*L*profile t u/v = D^2/v*L*profile t u by ring] at hh

/-- Inverse coordinate version for bins presented by their physical
endpoints rather than their local parameters. -/
theorem coordinates (ready : Ready n L h β)
    (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b) (hv : b ≤ v)
    (hl : 0 ≤ l) (he : l < r) (hr : r ≤ 1)
    (h₁ : |l-y| ≤ R*h) (h₂ : |r-y| ≤ R*h) (hD : |D| ≤ S)
    (ht : ∀ z ∈ Icc l r, |f z - v - D*(z-y)| ≤ M*h^(1+β))
    (hZ : score (densLaw f) (Ico l r) X ^ 2 ≤ C * log L) :
    |increment v X l r ^ 2 - D^2/v*L*profile ((l-y)/h) ((r-y)/h)| ≤
      coeff b U C R M S * √(L*log L) := by
  apply approximation ready hf hs hb hv hl he hr _ _ _ _ hD ht hZ
  · rw [mul_div_cancel₀ _ ready.pos.ne',add_sub_cancel]
  · rw [mul_div_cancel₀ _ ready.pos.ne',add_sub_cancel]
  · rw [abs_div,abs_of_pos ready.pos,div_le_iff₀ ready.pos]; exact h₁
  · rw [abs_div,abs_of_pos ready.pos,div_le_iff₀ ready.pos]; exact h₂

/-- Uniform O(L) bound for use with a Taylor expansion of the criterion. -/
theorem cap (ready : Ready n L h β)
    (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b) (hv : b ≤ v)
    (hl : 0 ≤ l) (he : l < r) (hr : r ≤ 1)
    (hR : 0 ≤ R) (h₁ : |l-y| ≤ R*h) (h₂ : |r-y| ≤ R*h) (hD : |D| ≤ S)
    (ht : ∀ z ∈ Icc l r, |f z - v - D*(z-y)| ≤ M*h^(1+β))
    (hZ : score (densLaw f) (Ico l r) X ^ 2 ≤ C * log L) :
    increment v X l r ^ 2 ≤ (trendCoeff R S / b + coeff b U C R M S) * L := by
  have hc := physical ready hf hs hb hv hl he hr hR h₁ h₂ hD ht hZ
  have hp := zero_lt_one.trans_le ready.level
  have he' : 0 ≤ coeff b U C R M S := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans hc) (sqrt_pos.mpr (mul_pos hp (zero_lt_one.trans_le ready.large)))
  have hk : √(L*log L) ≤ L := by
    rw [sqrt_le_iff,sq]
    exact ⟨hp.le,mul_le_mul_of_nonneg_left
      ((log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)) hp.le⟩
  have hh := (abs_le.mp hc).2.trans (mul_le_mul_of_nonneg_left hk he')
  rw [add_mul,div_mul_eq_mul_div]
  exact (sub_le_iff_le_add'.mp hh).trans (add_le_add
    (div_le_div₀ (by unfold trendCoeff; positivity)
      (deterministic ready he hR h₁ h₂ hD) hb hv) le_rfl)

/-- The dimensionless error used by the spacing comparison tends to zero. -/
theorem normalised_limit {ι : Type*} {a : Filter ι} {V : ι → ℝ}
    (hV : Tendsto V a atTop) (K : ℝ) :
    Tendsto (fun i => K * √(V i * log (V i)) / V i) a (𝓝 0) := by
  have hlog : Tendsto (fun i => log (V i)/V i) a (𝓝 0) := by
    simpa only [Function.comp_def,id_eq] using
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hV)
  have hx := hlog.sqrt.const_mul K
  rw [sqrt_zero,mul_zero] at hx
  refine hx.congr' ?_
  filter_upwards [hV.eventually (eventually_gt_atTop 0)] with i hi
  rw [show log (V i)/V i = V i*log (V i)/(V i)^2 by field_simp,
    sqrt_div' _ (sq_nonneg _),sqrt_sq hi.le,mul_div_assoc]

/-- A Hölder bound on the derivative relative to its value at y yields
the required Taylor bound on both sides of y. -/
theorem taylor {F : ℝ → ℝ} {p q : ℝ}
    (hc : ContinuousOn f (Icc p q))
    (hd : ∀ z ∈ Ioo p q, HasDerivAt f (F z) z)
    (ho : ∀ z ∈ Ioo p q, |F z - D| ≤ M * |z-y| ^ β)
    (hy : y ∈ Icc p q) (hM : 0 ≤ M) (hβ : 0 < β) (hh : 0 < h)
    (h₁ : |l-y| ≤ R*h) (h₂ : |r-y| ≤ R*h) (hl : p ≤ l) (hr : r ≤ q) :
    ∀ z ∈ Icc l r, |f z - f y - D*(z-y)| ≤ (M * R^(1+β)) * h^(1+β) := by
  have hR := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h₁) hh
  let G := fun x => f x - D*(x-y)
  have hG : ContinuousOn G (Icc p q) := hc.sub (by fun_prop)
  have hdG (z) (hz : z ∈ Ioo p q) : HasDerivAt G (F z-D) z := by
    convert (hd z hz).sub (((hasDerivAt_id' z).sub_const y).const_mul D) using 1
    ring
  have hp {a b : ℝ} (hab : a < b) (ha : p ≤ a) (hb : b ≤ q)
      (ha' : y-R*h ≤ a) (hb' : b ≤ y+R*h) (hlen : b-a ≤ R*h) :
      |G b-G a| ≤ (M*R^(1+β))*h^(1+β) := by
    have sub := Ioo_subset_Ioo ha hb
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope G (fun z => F z-D) hab
      (hG.mono (Icc_subset_Icc ha hb)) (fun _ ht => hdG _ (sub ht))
    have hx' : |x-y| ≤ R*h := by
      rw [abs_le]; constructor <;> linarith [hx.1,hx.2]
    rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp he,abs_mul,abs_of_pos (sub_pos.mpr hab)]
    have hx'' := (ho _ (sub hx)).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (abs_nonneg _) hx' hβ.le) hM)
    refine (mul_le_mul hx'' hlen (sub_nonneg.mpr hab.le) (by positivity)).trans_eq ?_
    rw [mul_rpow hR hh.le,rpow_add' hR (by linarith : (1:ℝ)+β ≠ 0),
      rpow_add hh,rpow_one,rpow_one]
    ring
  intro z hz
  have hleft : y-R*h ≤ z := by linarith [hz.1,(abs_le.mp h₁).1]
  have hright : z ≤ y+R*h := by linarith [hz.2,(abs_le.mp h₂).2]
  have hp' := mul_nonneg hR hh.le
  rw [show f z-f y-D*(z-y) = G z-G y by unfold G; ring]
  rcases lt_trichotomy z y with h|h|h
  · rw [abs_sub_comm]
    exact hp h (hl.trans hz.1) hy.2 hleft (by linarith) (by linarith)
  · rw [h,sub_self,abs_zero]
    positivity
  exact hp h hy.1 (hz.2.trans hr) (by linarith) hright (by linarith)

/-- Estimate needed for the relative height in the power expansion. -/
theorem mean_shift (ready : Ready n L h β) (hf : Continuous f) (he : l < r)
    (h₁ : |l-y| ≤ R*h) (h₂ : |r-y| ≤ R*h) (hD : |D| ≤ S)
    (ht : ∀ z ∈ Icc l r, |f z - v - D*(z-y)| ≤ M*h^(1+β)) :
    |ShapeResidual.avg f l r - v| ≤ (S*R + M)*h := by
  have hh := ready.pos
  have hm := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (ht l (left_mem_Icc.mpr he.le))) (rpow_pos_of_pos hh _)
  have hu : h^β ≤ 1 := by
    have hx := (le_mul_of_one_le_left (sq_nonneg _) ready.level).trans ready.remainder
    nlinarith
  have hd := slopeMean_bound h₁ h₂ hD
  have ha := average hf he ht
  rw [rpow_add hh,rpow_one] at ha
  have hc := ha.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh.le hu) hm)
  linarith only [hd,hc,abs_sub_abs_le_abs_sub
    (ShapeResidual.avg f l r-v) (slopeMean D y l r)]

end OracleCount.Penalised.Extreme.Fast.ShapeLinear
