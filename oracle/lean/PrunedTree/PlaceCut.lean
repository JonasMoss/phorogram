import PrunedTree.PointTree
import TameRate.Near

/-! # A cut near a special place

Let I be a dyadic interval of length 1/q that the tree of g cuts, and x a point in it. Here are bounds for
s g(x) q + s² q² with s = log n / n ≤ t. In `cut_smooth` and `cut_zone` I is short against the distance y of x from p, and
in `cut_wide` it is not. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good
open TameRisk (L2Dens)

variable {f g : ℝ → ℝ} {n j k : ℕ} {s t a q D F Y x y K p : ℝ}

theorem le_two_thirds {X A : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) (h : X^3 ≤ A^2) : X ≤ A^(2/3:ℝ) := by
  calc X = (X^3)^(1/3:ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num
    _ ≤ (A^2)^(1/3:ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hA]; norm_num

/-- The numbers for a short interval on which g is smooth. -/
theorem smooth_num (hs : 0 < s) (hst : s ≤ t) (ha : 0 ≤ a) (hq : 0 < q) (hy : 0 < y) (hF : 0 < F) (haF : a ≤ F)
    (hqy : 2 ≤ q*y) (h1 : s^2*q ≤ (F/y)^2/q^3) (h2 : s*(a-F/y/q) ≤ (F/y)^2/q^3) :
    s*a*q + (s*q)^2 ≤ 3*(t*(F^2/y))^(2/3:ℝ) := by
  set D := F/y with hD
  have hD0 : 0 < D := by positivity
  have hFD : F = D*y := by rw [hD]; field_simp
  have ht : 0 < t := hs.trans_le hst
  have h3 : s*q^2 ≤ D := by
    rw [le_div_iff₀ (by positivity)] at h1
    exact le_of_sq_le_sq (by nlinarith) hD0.le
  have h4 : s ≤ y*F := by
    have : 4 ≤ (q*y)^2 := by nlinarith
    have a1 : s*(q*y)^2 ≤ D*y^2 := by nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg y)]
    rw [hFD]; nlinarith
  have h5 : s*a*q^3 ≤ 2*D^2 := by
    have a1 : s*a ≤ D^2/q^3 + s*D/q := by rw [mul_sub] at h2; rw [mul_div_assoc]; linarith
    have a2 : s*a*q^3 ≤ (D^2/q^3 + s*D/q)*q^3 := mul_le_mul_of_nonneg_right a1 (by positivity)
    have e : (D^2/q^3 + s*D/q)*q^3 = D^2 + s*q^2*D := by field_simp
    rw [e] at a2; nlinarith
  have e2 : t*(F^2/y) = t*D*F := by rw [hD]; field_simp
  rw [e2]
  have b1 : s*D ≤ (t*D*F)^(2/3:ℝ) := by
    refine le_two_thirds (by positivity) (by positivity) ?_
    calc (s*D)^3 = s^2*D^3*s := by ring
      _ ≤ t^2*D^3*(y*F) := by gcongr
      _ = _ := by rw [hFD]; ring
  have b2 : s*a*q/2 ≤ (t*D*F)^(2/3:ℝ) := by
    refine le_two_thirds (by positivity) (by positivity) ?_
    calc (s*a*q/2)^3 = (s*a)^2*(s*a*q^3)/8 := by ring
      _ ≤ (t*F)^2*(2*D^2)/8 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (t*D*F)]
  have b3 : (s*q)^2 ≤ s*D := by nlinarith
  linarith

/-- The numbers for g(x) at a wide interval. -/
theorem wide_num (hs : 0 < s) (hst : s ≤ t) (ha : 0 ≤ a) (hq : 0 < q) (hy : 0 < y) (haF : a ≤ F)
    (hqy : q*y ≤ 2) : s*a*q ≤ (s*q)^2 + 2*(t*(F^2/y))^(2/3:ℝ) := by
  have ht : 0 < t := hs.trans_le hst
  have hF := ha.trans haF
  have hA : 0 ≤ (t*(F^2/y))^(2/3:ℝ) := by positivity
  rcases le_total s (y*F) with h | h
  · have b1 : s*F/y ≤ (t*(F^2/y))^(2/3:ℝ) := by
      refine le_two_thirds (by positivity) (by positivity) ?_
      calc (s*F/y)^3 = s^2*F^3/y^3*s := by ring
        _ ≤ t^2*F^3/y^3*(y*F) := by gcongr
        _ = _ := by field_simp
    have b2 : s*a*q ≤ 2*(s*F/y) := by
      rw [mul_div_assoc', le_div_iff₀ hy]
      calc s*a*q*y = s*a*(q*y) := by ring
        _ ≤ s*F*2 := by gcongr
        _ = _ := by ring
    nlinarith [sq_nonneg (s*q)]
  · have b1 : F^2 ≤ (t*(F^2/y))^(2/3:ℝ) := by
      refine TameRate.two_thirds' hF ?_
      rw [mul_div_assoc', le_div_iff₀ hy]
      nlinarith [mul_le_mul_of_nonneg_right (h.trans hst) (sq_nonneg F)]
    have b2 : a^2 ≤ F^2 := by gcongr
    nlinarith [sq_nonneg (s*q-a)]

/-- The numbers for the length of a wide interval. -/
theorem length_num (ht : 0 < t) (hs : 0 < s) (hst : s ≤ t) (hq : 0 < q) (hy : 0 < y) (hY : 0 < Y) (hK : 1 ≤ K)
    (hqy : q*y ≤ 2) (h : (s*q)^2 ≤ t^2/Y^2 + 5*K^2*q^(2/5:ℝ)) :
    (s*q)^2 ≤ 8*(t^2/(max y Y)^2) + 40*K^2*(t^(2/3:ℝ)*y^(-(14/15):ℝ)) := by
  have hq2 : q ≤ 2/y := (le_div_iff₀ hy).mpr hqy
  set P := 4*(t^2/y^2) with hP
  set R := 10*K^2*y^(-(2/5):ℝ) with hR
  have h1 : (s*q)^2 ≤ P := by
    calc (s*q)^2 ≤ (t*(2/y))^2 := by gcongr
      _ = _ := by rw [hP]; field_simp; ring
  have h2 : (s*q)^2 ≤ t^2/Y^2 + R := by
    refine h.trans (add_le_add le_rfl ?_)
    have a1 : q^(2/5:ℝ) ≤ 2*y^(-(2/5):ℝ) := by
      calc _ ≤ (2/y)^(2/5:ℝ) := Real.rpow_le_rpow hq.le hq2 (by norm_num)
        _ = 2^(2/5:ℝ)*y^(-(2/5):ℝ) := by rw [Real.div_rpow (by norm_num) hy.le, Real.rpow_neg hy.le]; rfl
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (2:ℝ)^(2/5:ℝ) ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
    calc _ ≤ 5*K^2*(2*y^(-(2/5):ℝ)) := by gcongr
      _ = _ := by rw [hR]; ring
  have h3 : min P (t^2/Y^2) ≤ 4*(t^2/(max y Y)^2) := by
    rcases max_choice y Y with e | e <;> rw [e]
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hP0 : 0 < P := by positivity
  have hR0 : 0 < R := by positivity
  have h4 : min P R ≤ 20*K^2*(t^(2/3:ℝ)*y^(-(14/15):ℝ)) := by
    have hm : 0 < min P R := lt_min hP0 hR0
    calc min P R = (min P R)^(1/3:ℝ)*(min P R)^(2/3:ℝ) := by rw [← Real.rpow_add hm]; norm_num
      _ ≤ P^(1/3:ℝ)*R^(2/3:ℝ) := by
          gcongr
          exacts [min_le_left _ _, min_le_right _ _]
      _ = 4^(1/3:ℝ)*(10*K^2)^(2/3:ℝ)*(t^(2/3:ℝ)*y^(-(14/15):ℝ)) := by
          have e1 : t^2/y^2 = (t/y)^(2:ℝ) := by rw [← div_pow]; norm_num
          rw [hP, hR, Real.mul_rpow (by norm_num) (by positivity), e1, ← Real.rpow_mul (by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy.le, Real.div_rpow ht.le hy.le]
          have e2 : y^(-(14/15):ℝ) = y^(-(2/5)*(2/3):ℝ)/y^(2*(1/3):ℝ) := by rw [← Real.rpow_sub hy]; norm_num
          rw [e2, show (2*(1/3):ℝ) = 2/3 by norm_num]; ring
      _ ≤ 2*(10*K^2)*(t^(2/3:ℝ)*y^(-(14/15):ℝ)) := by
          have a1 : (4:ℝ)^(1/3:ℝ) ≤ 2 := by
            calc _ ≤ (2^(3:ℝ):ℝ)^(1/3:ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
              _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          have a2 : (10*K^2)^(2/3:ℝ) ≤ 10*K^2 := by
            nth_rewrite 2 [← Real.rpow_one (10*K^2)]
            exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
          gcongr
      _ = _ := by ring
  have h5 : (s*q)^2 ≤ 2*min P (t^2/Y^2) + 2*min P R := by
    have b1 : 0 ≤ min P (t^2/Y^2) := by positivity
    have b2 : 0 < min P R := lt_min hP0 hR0
    rcases min_choice P (t^2/Y^2) with e | e <;> rcases min_choice P R with e' | e' <;> rw [e, e'] at * <;>
      linarith [show 0 ≤ t^2/Y^2 by positivity]
  linarith

/-! ### The integral of |x|^r -/

theorem abs_int {r : ℝ} (hr : -1 < r) (a b : ℝ) : IntervalIntegrable (fun x : ℝ => |x|^r) volume a b := by
  have h0 {c : ℝ} (hc : 0 ≤ c) : IntervalIntegrable (fun x : ℝ => |x|^r) volume 0 c :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) hr).congr fun x hx => by
      rw [Set.uIoc_of_le hc] at hx; simp only [abs_of_pos hx.1]
  have h1 (c : ℝ) : IntervalIntegrable (fun x : ℝ => |x|^r) volume 0 c := by
    rcases le_total 0 c with hc | hc
    · exact h0 hc
    · have := (h0 (neg_nonneg.mpr hc)).comp_sub_left 0
      simpa using this
  exact (h1 a).symm.trans (h1 b)

theorem abs_integral {r d : ℝ} (hr : -1 < r) (hd : 0 ≤ d) : ∫ x in -d..d, |x|^r = 2*(d^(r+1)/(r+1)) := by
  have h0 : ∫ x in (0:ℝ)..d, |x|^r = d^(r+1)/(r+1) := by
    rw [intervalIntegral.integral_congr (g := fun x : ℝ => x^r) fun x hx => by
      rw [Set.uIcc_of_le hd] at hx; simp only [abs_of_nonneg hx.1], integral_rpow (Or.inl hr),
      Real.zero_rpow (by linarith), sub_zero]
  have h1 : ∫ x in -d..0, |x|^r = ∫ x in (0:ℝ)..d, |x|^r := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := d) fun x : ℝ => |x|^r
    simpa using this.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (abs_int hr (-d) 0) (abs_int hr 0 d), h1, h0]; ring

theorem abs_shift {r : ℝ} (hr : -1 < r) (p a b : ℝ) : IntervalIntegrable (fun x : ℝ => |x-p|^r) volume a b := by
  simpa using (abs_int hr (a-p) (b-p)).comp_sub_right p

/-- The integral over a cell. -/
theorem abs_mass (hk : k < 2^j) (p : ℝ) : mass (fun z => |z-p|^(-(2/5):ℝ)) (j,k) ≤ 5*(2^j:ℝ)^(2/5:ℝ)/2^j := by
  set d : ℝ := (2^j)⁻¹ with hd
  have hd0 : 0 < d := by positivity
  have hr : (-1:ℝ) < -(2/5) := by norm_num
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (abs_shift hr p 0 1)
  set v : ℝ → ℝ := (Set.Ioc (p-d) (p+d)).indicator fun z => |z-p|^(-(2/5):ℝ)
  have hpd : p-d ≤ p+d := by linarith
  have hv' : Integrable v := (integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpd).mp (abs_shift hr p _ _))
  have hv0 (z) : 0 ≤ v z := Set.indicator_nonneg (fun _ _ => by positivity) _
  have h1 : mass v (j,k) ≤ 2*(d^(3/5:ℝ)/(3/5)) := by
    calc _ ≤ ∫ z, v z := setIntegral_le_integral hv' (Filter.Eventually.of_forall hv0)
      _ = ∫ z in (p-d)..(p+d), |z-p|^(-(2/5):ℝ) := by
          rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hpd]
      _ = ∫ z in -d..d, |z|^(-(2/5):ℝ) := by
          rw [intervalIntegral.integral_comp_sub_right (fun z : ℝ => |z|^(-(2/5):ℝ)) p]; simp
      _ = _ := by rw [abs_integral hr hd0.le]; norm_num
  have h2 : mass (fun z => |z-p|^(-(2/5):ℝ)) (j,k) ≤ mass (fun z => d^(-(2/5):ℝ) + v z) (j,k) := by
    refine mass_mono hi ((integrableOn_const (by simp)).add hv'.integrableOn) hk fun z _ => ?_
    by_cases hz : z ∈ Set.Ioc (p-d) (p+d)
    · have : v z = |z-p|^(-(2/5):ℝ) := Set.indicator_of_mem hz _
      change _ ≤ d^(-(2/5):ℝ) + v z
      rw [this]; exact le_add_of_nonneg_left (by positivity)
    · have h3 : d ≤ |z-p| := by
        by_contra! hc
        have := abs_lt.mp hc
        exact hz ⟨by linarith, by linarith⟩
      exact (Real.rpow_le_rpow_of_nonpos hd0 h3 (by norm_num)).trans (le_add_of_nonneg_right (hv0 z))
  rw [mass_add (integrableOn_const (by simp)) hv'.integrableOn hk, mass_const] at h2
  have e1 : (2^j)⁻¹*d^(-(2/5):ℝ) = d^(3/5:ℝ) := by
    rw [← hd]; nth_rewrite 1 [← Real.rpow_one d]; rw [← Real.rpow_add hd0]; norm_num
  have e2 : (2^j:ℝ)^(2/5:ℝ)/2^j = d^(3/5:ℝ) := by
    rw [← e1, div_eq_inv_mul, hd, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
  rw [e1] at h2
  rw [mul_div_assoc, e2]
  have : 0 < d^(3/5:ℝ) := by positivity
  linarith

/-! ### The cells -/

theorem near_cell {z : ℝ} (hx : x ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) (hz : z ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) :
    |z-x| ≤ 1/2^j := by
  have := cell_len j k
  rw [inv_eq_one_div] at this
  exact abs_le.mpr ⟨by linarith [hx.2, hz.1], by linarith [hx.1, hz.2]⟩

/-- The two halves of the condition for a cut. -/
theorem cut_two (hn : 2 ≤ n) (h0 : 0 ≤ mass g (j,k)) (hc : price g n (j,k) < rest g (j,k)) :
    (Real.log n / n)^2*2^j ≤ rest g (j,k) ∧ Real.log n / n*(2^j*mass g (j,k)) ≤ rest g (j,k) := by
  obtain ⟨-, hs, -⟩ := rate_facts hn
  rw [price_eq] at hc
  have : 0 ≤ Real.log n / n*(2^j*mass g (j,k)) := by positivity
  have : 0 ≤ (Real.log n / n)^2*2^j := by positivity
  constructor <;> linarith

variable (i1 : IntegrableOn g (Set.Ioc 0 1)) (i2 : IntegrableOn (fun x => g x ^ 2) (Set.Ioc 0 1))
  (g0 : ∀ x ∈ Set.Ioc (0:ℝ) 1, 0 ≤ g x)
include i1 i2 g0

omit i1 g0 in
theorem rest_le_sq (hk : k < 2^j) (b : ℝ) (hb : ∀ z ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j), g z ^ 2 ≤ b) :
    rest g (j,k) ≤ b/2^j := by
  calc _ ≤ mass (fun x => g x ^ 2) (j,k) := sub_le_self _ (by positivity)
    _ ≤ mass (fun _ => b) (j,k) := mass_mono i2 (integrableOn_const (by simp)) hk hb
    _ = _ := by rw [mass_const]; field_simp

omit i1 i2 in
theorem mass_nn (hk : k < 2^j) : 0 ≤ mass g (j,k) :=
  setIntegral_nonneg (cell_meas _) fun _ hx => g0 _ (cell_sub hk hx)

/-- **A short interval.** -/
theorem cut_smooth (hn : 2 ≤ n) (hst : Real.log n / n ≤ t) (hk : k < 2^j) (hc : price g n (j,k) < rest g (j,k))
    (hx : x ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) (hy : 0 < y) (hqy : 2 ≤ 2^j*y) (hF : 0 < F)
    (hb : ∀ z ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j), g z ≤ F)
    (h : (∀ z ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j), DifferentiableAt ℝ g z ∧ y * |deriv g z| ≤ F) ∨ y*F ≤ 16*t) :
    Real.log n / n * g x * 2^j + (Real.log n / n * 2^j)^2 ≤ 32*(t*(F^2/y))^(2/3:ℝ) := by
  obtain ⟨-, hs, -⟩ := rate_facts hn
  set s := Real.log n / n with hsd
  have hq : (0:ℝ) < 2^j := by positivity
  have hx0 := g0 x (in_unit hk hx)
  have ht : 0 < t := hs.trans_le hst
  have hA : 0 ≤ (t*(F^2/y))^(2/3:ℝ) := by positivity
  obtain ⟨c1, c2⟩ := cut_two hn (mass_nn g0 hk) hc
  rcases h with h | h
  · have osc (z) (hz : z ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) : |g z - g x| ≤ F/y/2^j := by
      have h1 := (convex_Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)).norm_image_sub_le_of_norm_deriv_le (f := g) (C := F/y)
        (fun z hz => (h z hz).1) (fun z hz => by
          rw [Real.norm_eq_abs, le_div_iff₀ hy]; linarith [(h z hz).2]) hx hz
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
      calc _ ≤ F/y*|z-x| := h1
        _ ≤ F/y*(1/2^j) := by gcongr; exact near_cell hx hz
        _ = _ := by ring
    have r1 : rest g (j,k) ≤ (F/y)^2/(2^j)^3 := by
      calc _ ≤ mass (fun z => (g z - g x)^2) (j,k) := rest_le_const i1 i2 hk _
        _ ≤ mass (fun _ => (F/y/2^j)^2) (j,k) := mass_mono (sub_sq_int i1 i2 _) (integrableOn_const (by simp)) hk
            fun z hz => by rw [← sq_abs]; gcongr; exact osc z hz
        _ = _ := by rw [mass_const]; field_simp
    have r2 : g x - F/y/2^j ≤ 2^j*mass g (j,k) := by
      have : mass (fun _ => g x - F/y/2^j) (j,k) ≤ mass g (j,k) := mass_mono (integrableOn_const (by simp)) i1 hk
        fun z hz => by linarith [(abs_le.mp (osc z hz)).1]
      rw [mass_const] at this
      calc _ = 2^j*((2^j)⁻¹*(g x - F/y/2^j)) := by field_simp
        _ ≤ _ := by gcongr
    have := smooth_num hs hst hx0 hq hy hF (hb x hx) hqy (c1.trans r1)
      ((mul_le_mul_of_nonneg_left r2 hs.le).trans (c2.trans r1))
    linarith
  · have r1 : rest g (j,k) ≤ F^2/2^j := rest_le_sq i2 hk _ fun z hz => by
      have := g0 z (in_unit hk hz); gcongr; exact hb z hz
    have r2 : (s*2^j)^2 ≤ F^2 := by
      have := c1.trans r1
      rw [le_div_iff₀ hq] at this; linarith
    have r3 : s*2^j ≤ F := le_of_sq_le_sq r2 hF.le
    have r4 : s*g x*2^j ≤ F^2 := by nlinarith [hb x hx]
    have r5 : F^2 ≤ 16*(t*(F^2/y))^(2/3:ℝ) := by
      have a1 : F^2 ≤ (16*(t*(F^2/y)))^(2/3:ℝ) := by
        refine TameRate.two_thirds' hF.le ?_
        rw [mul_div_assoc', mul_div_assoc', le_div_iff₀ hy]
        nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg F)]
      refine a1.trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      gcongr
      nth_rewrite 2 [← Real.rpow_one 16]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith

omit i1 i2 in
/-- The length of an interval that is cut. -/
theorem cut_length (hn : 2 ≤ n) (hk : k < 2^j) (hc : price g n (j,k) < rest g (j,k)) {b : ℝ}
    (hb : rest g (j,k) ≤ b/2^j) : (Real.log n / n * 2^j)^2 ≤ b := by
  obtain ⟨c1, -⟩ := cut_two hn (mass_nn g0 hk) hc
  have hq : (0:ℝ) < 2^j := by positivity
  have := c1.trans hb
  rw [le_div_iff₀ hq] at this; linarith

omit i1 in
/-- **A wide interval near p.** -/
theorem cut_wide (hn : 2 ≤ n) (hst : Real.log n / n ≤ t) (hk : k < 2^j) (hc : price g n (j,k) < rest g (j,k))
    (hy : 0 < y) (hqy : 2^j*y ≤ 2) (hY : 0 < Y) (hK : 1 ≤ K)
    (hb : ∀ z ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j), g z ^ 2 ≤ t^2/Y^2 + K^2*|z-p|^(-(2/5):ℝ)) :
    (Real.log n / n * 2^j)^2 ≤ 8*(t^2/(max y Y)^2) + 40*K^2*(t^(2/3:ℝ)*y^(-(14/15):ℝ)) := by
  obtain ⟨-, hs, -⟩ := rate_facts hn
  have hq : (0:ℝ) < 2^j := by positivity
  have hw := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (abs_shift (r := -(2/5)) (by norm_num) p 0 1)
  have hr : rest g (j,k) ≤ (t^2/Y^2 + 5*K^2*(2^j:ℝ)^(2/5:ℝ))/2^j := by
    calc rest g (j,k) ≤ mass (fun x => g x ^ 2) (j,k) := sub_le_self _ (by positivity)
      _ ≤ mass (fun z => t^2/Y^2 + K^2*|z-p|^(-(2/5):ℝ)) (j,k) :=
          mass_mono i2 ((integrableOn_const (by simp)).add (hw.const_mul _)) hk hb
      _ = (2^j)⁻¹*(t^2/Y^2) + K^2*mass (fun z => |z-p|^(-(2/5):ℝ)) (j,k) := by
          rw [mass_add (integrableOn_const (by simp)) (hw.const_mul _) hk, mass_const, mass_mul]
      _ ≤ (2^j)⁻¹*(t^2/Y^2) + K^2*(5*(2^j:ℝ)^(2/5:ℝ)/2^j) := by gcongr; exact abs_mass hk p
      _ = _ := by ring
  exact length_num (hs.trans_le hst) hs hst hq hy hY hK hqy (cut_length g0 hn hk hc hr)

end OracleCount.PrunedTree.Good
