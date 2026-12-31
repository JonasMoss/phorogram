module
public import RegularSecond.AIC.LogDecide

/-! # Scores and losses follow the risk curve on the whole menu
See oracle/notes/regular-ranking.md section 15.15. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n : ℕ} {c C F A : ℝ} {X : Fin n → ℝ}

/-- The leading size of the expected hindsight gain. -/
def gain (f f' : ℝ → ℝ) (n : ℕ) := gainScale (optimum f f') n
def level (f f' : ℝ → ℝ) (n : ℕ) := floorValue (optimum f f') n
/-- The count nearest above the minimizer of the leading risk. -/
def best (f f' : ℝ → ℝ) (n : ℕ) := ⌈optimum f f' n⌉₊

theorem best_band (h : 0 < fisher f f') :
    ∀ᶠ n in atTop, best f f' n ∈ band (optimum f f') (3/4) n :=
  rounded_mem (optimum_top h) (by norm_num)

theorem best_menu (h : 0 < fisher f f') : ∀ᶠ n in atTop, best f f' n ∈ menu n := by
  filter_upwards [best_band h,band_menu h (p := 3/4) (by norm_num) (by norm_num)] with n a b
  exact b _ a

theorem scale_compare (hf : UnitH1 f f') (h : 0 < fisher f f') :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, unitScale f f' n ≤ K * gain f f' n ∧
      tiltRate f f' n * (optimum f f' n/n) ≤ K * gain f f' n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  set α := (fisher f f'/6)^(1/3:ℝ)
  set β := (slopeEnergy f'/6)^(1/3:ℝ)
  have ap : 0 < α := by unfold α; positivity
  have bp : 0 < β := by unfold β; positivity
  set z := √(∫ x in (0:ℝ)..1, f x ^ 2)
  have hz : 0 < z := norm_pos_of hf
  set κ := β/α
  have kp : 0 < κ := by unfold κ; positivity
  refine ⟨2*z*√(2*κ)*(1+1/κ),by positivity,?_⟩
  filter_upwards [(optimum_top h).eventually_ge_atTop (max 1 κ),
    (tendsto_bestCount hA).eventually_ge_atTop 1,unitScale_pos hf,eventually_gt_atTop 0]
    with n ho hb1 hg hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have o1 := (le_max_left _ _).trans ho
  have o2 := (le_max_right _ _).trans ho
  have op : 0 < optimum f f' n := by linarith
  have eo : optimum f f' n = α*(n:ℝ)^(1/3:ℝ) := by
    unfold optimum α
    rw [← mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  have eb : bestCount f' n = κ*optimum f f' n := by
    rw [bestCount_eq hA,eo]
    unfold κ
    change β*_ = _
    field_simp
  have lo : 0 ≤ log (optimum f f' n) := log_nonneg o1
  have ll : log (bestCount f' n) ≤ 2*log (optimum f f' n) := by
    rw [eb,log_mul kp.ne' op.ne']
    linarith [log_le_log kp o2]
  have s : unitScale f f' n ≤ 2*z*√(2*κ)*gain f f' n := by
    unfold unitScale gain gainScale
    have : √(bestCount f' n*log (bestCount f' n)) ≤
        √(2*κ)*√(optimum f f' n*log (optimum f f' n)) := by
      rw [← sqrt_mul (by positivity)]
      apply sqrt_le_sqrt
      calc _ ≤ bestCount f' n*(2*log (optimum f f' n)) := by gcongr
        _ = _ := by rw [eb]; ring
    calc _ ≤ z*(√(2*κ)*√(optimum f f' n*log (optimum f f' n)))/n := by gcongr
      _ = _ := by field_simp
  have g0 : 0 ≤ gain f f' n := by unfold gain gainScale; positivity
  have k0 : 0 < 1/κ := by positivity
  have t0 : 0 ≤ 2*z*√(2*κ)*gain f f' n := by positivity
  constructor
  · refine s.trans ?_
    nlinarith
  · have e : tiltRate f f' n*(optimum f f' n/n) = 1/κ*unitScale f f' n := by
      unfold tiltRate
      rw [eb]
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left s k0.le
    nlinarith

/-- The risk curve is not materially below its floor anywhere on the menu. -/
theorem menu_floor (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m ∈ menu n, level f f' n - ε*gain f f' n ≤ curve f n m := by
  have h := fisher_pos hf.toUnitH1 hc hb
  have ha := optimum_top h
  obtain ⟨D,_,u⟩ := near_remainder hf hc hb
  obtain ⟨K,hK,v⟩ := bias_expansion hf hc hb
  have far : ∀ᶠ m : ℕ in atTop, |bias f m - fisher f f'/(24*(m:ℝ)^2)| ≤
      fisher f f'/(96*(m:ℝ)^2) := by
    have t := (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (96*K/fisher f f')
    filter_upwards [v,t,eventually_gt_atTop 0] with m a b hm
    have mp : (0:ℝ) < m := by exact_mod_cast hm
    refine a.trans ?_
    rw [Function.comp_apply,div_le_iff₀ h] at b
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc K*(96*(m:ℝ)^2) = 96*K*(m:ℝ)^2 := by ring
      _ ≤ √(m:ℝ)*fisher f f'*(m:ℝ)^2 := by gcongr
      _ = _ := by ring
  filter_upwards [u,menu_eventual far,small_price ha D he,ha.eventually_gt_atTop 0,
    eventually_gt_atTop 0,menu_pos,gain_pos ha] with n h1 h2 h3 ap hn pos gp m hm
  have hm0 := pos m hm
  have mp : (0:ℝ) < m := by exact_mod_cast hm0
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have eq := curve_eq h hn hm0
  set a := optimum f f' n
  have q0 : 0 ≤ ((m:ℝ)-a)^2*(2*m+a)/(4*(m:ℝ)^2*n) := by positivity
  change floorValue (optimum f f') n - ε*gainScale (optimum f f') n ≤ _
  by_cases l : a ≤ 2*m
  · have := (abs_le.mp ((h1 m l).trans h3)).1
    linarith
  · have w := (abs_le.mp (h2 m hm)).1
    have cu : fisher f f' = 6*a^3/n := by unfold a; rw [optimum_cube h]; field_simp
    have q : fisher f f'/(96*(m:ℝ)^2) ≤ ((m:ℝ)-a)^2*(2*m+a)/(4*(m:ℝ)^2*n) := by
      rw [cu,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
      have : a^2/4 ≤ ((m:ℝ)-a)^2 := by nlinarith
      have : a^2/4*a ≤ ((m:ℝ)-a)^2*(2*m+a) := by gcongr; linarith
      have w : 0 ≤ (m:ℝ)^2*n := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this w]
    have := mul_pos he gp
    linarith

/-- On the menu every score, up to a common shift, and the loss equal the curve
up to the gain and a vanishing share of the curve. -/
theorem follow (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ X : Fin n → ℝ, Quiet f f' C n X → ∀ m ∈ menu n,
      |kl f m X - curve f n m| ≤ K*(gain f f' n + tiltRate f f' n*curve f n m) ∧
      ∀ r : Option Bool, |observed f r 0 m X + entropic f X - curve f n m| ≤
        K*(gain f f' n + tiltRate f f' n*curve f n m) := by
  have hf1 := hf.toUnitH1
  obtain ⟨F,hF,hB⟩ := hf1.bounded
  have h := fisher_pos hf1 hc hb
  obtain ⟨S,hS,sc⟩ := scale_compare hf1 h
  set G := 4*F^2/c
  have Gp : 0 < G := by unfold G; positivity
  refine ⟨2*C*S+C*G+2*C+30,by positivity,?_⟩
  filter_upwards [sc,calibration hf1 hc hb,coupling_small 1 h one_pos,menu_pos,menu_le,
    rate_small hf1 one_pos,unitScale_pos hf1,eventually_ge_atTop 2,
    menu_ge (r := 0) (by norm_num) 1,gain_pos (optimum_top h),
    (tendsto_natCast_rpow (show (0:ℝ)<7/24 by norm_num)).eventually_ge_atTop 2]
    with n hs cal cs pos le ha hg hn _ gp big X hX m hm
  have n0 : 0 < n := by omega
  have np : (0:ℝ) < n := by exact_mod_cast n0
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast n0
  have hm0 := pos m hm
  have hm4 : m ≤ n^4 := (le m hm).trans (Nat.le_self_pow (by norm_num) n)
  have rel : relative n ≤ 1/2 := by
    unfold relative
    rw [rpow_neg np.le,one_div]
    exact inv_anti₀ (by norm_num) big
  obtain ⟨l1,l2⟩ := local_scores hf1 hc hb hm0 n0 rel hX.calm.inside (hX.calm.close m hm)
  obtain ⟨_,cal⟩ := cal m hm
  rw [one_mul,one_mul] at cs
  change _ ≤ gain f f' n at cs
  set s := (n:ℝ)^(-(7/8):ℝ)
  set g := gain f f' n
  have gp : 0 < g := gp
  set a := tiltRate f f' n
  set ρ := (m:ℝ)/n
  have ρ0 : 0 ≤ ρ := by unfold ρ; positivity
  have b0 := (mean_bias hf1 hc hb hm0).2.1
  have cv : curve f n m = bias f m + ρ/2 := by unfold curve ρ; ring
  have nb : 1/(n:ℝ) ≤ s := by
    unfold s
    rw [one_div,← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le n1 (by norm_num)
  have ch := hX.calm.spread m hm0 hm4
  have dr := hX.calm.drift m hm0 hm4
  have cq : chi f m X = 2*quadratic f m X := rfl
  have b2 : OracleCount.RegularSecond.bias f (1/m) 0 ≤ G*bias f m := by
    have := mul_le_mul_of_nonneg_left (bias_compare hf1 hc hb hF hB hm0) Gp.le
    refine le_trans (le_of_eq ?_) this
    unfold G; field_simp
  have e1 : C*(unitScale f f' n + a*ρ) ≤ C*S*g + 2*C*(a*curve f n m) := by
    rw [cv]
    have x := mul_le_mul_of_nonneg_left hs.1 hC.le
    have y : 0 ≤ C*(a*bias f m) := mul_nonneg hC.le (mul_nonneg ha.1.le b0)
    linarith
  have e2 : C*(unitScale f f' n + a*OracleCount.RegularSecond.bias f (1/m) 0) ≤
      C*S*g + C*G*(a*curve f n m) := by
    rw [cv]
    have x := mul_le_mul_of_nonneg_left hs.1 hC.le
    have y := mul_le_mul_of_nonneg_left b2 (mul_nonneg hC.le ha.1.le)
    have z : 0 ≤ C*G*(a*ρ) := mul_nonneg (by positivity) (mul_nonneg ha.1.le ρ0)
    linarith
  have t0 : 0 ≤ a*curve f n m := mul_nonneg ha.1.le (by rw [cv]; linarith)
  have g1 : 0 ≤ C*G*g := by positivity
  have g2 : 0 ≤ C*g := by positivity
  have g3 : 0 ≤ C*S*(a*curve f n m) := by positivity
  have g4 : 0 ≤ C*(a*curve f n m) := by positivity
  have g5 : 0 ≤ C*G*(a*curve f n m) := by positivity
  have g6 : 0 ≤ C*S*g := by positivity
  have ch := abs_le.mp (ch.trans e1)
  have dr := abs_le.mp (dr.trans e2)
  have l1 := abs_le.mp l1
  have ex : (2*C*S+C*G+2*C+30)*(g + a*curve f n m) =
      2*(C*S*g) + C*G*g + 2*(C*g) + 30*g + 2*(C*S*(a*curve f n m)) + C*G*(a*curve f n m) +
        2*(C*(a*curve f n m)) + 30*(a*curve f n m) := by ring
  constructor
  · have eq : kl f m X - curve f n m =
        (test f m X - base f m - quadratic f m X) + (chi f m X - ρ)/2 := by
      rw [cv,cq]; unfold kl bias; ring
    rw [ex,eq,abs_le]
    constructor <;> linarith
  · intro r
    have key (b : Bool) (p : ℝ) (hp : |p - (m-1:ℝ)/n| ≤ 20*s) :
        |train b m X + p + entropic f X - curve f n m| ≤
          (2*C*S+C*G+2*C+30)*(g + a*curve f n m) := by
      have eq : train b m X + p + entropic f X - curve f n m =
          slant f m X - (linear f m X - train b m X - quadratic f m X) - (chi f m X - ρ)/2 +
            (p - (m-1:ℝ)/n) - 1/n := by
        rw [cv,cq]; unfold slant ρ; ring
      have l2 := abs_le.mp (l2 b)
      have hp := abs_le.mp hp
      have : 0 ≤ 1/(n:ℝ) := by positivity
      rw [ex,eq,cq]
      rw [cq] at ch
      rw [abs_le]
      constructor <;> linarith
    rcases r with _|b
    · have := key false ((m-1:ℝ)/n) (by rw [sub_self,abs_zero]; positivity)
      simpa only [observed,classical,zero_mul,sub_zero] using this
    · have := key b _ (cal b)
      simpa only [observed,ideal,corrected,zero_mul,sub_zero] using this

/-- Fixed risks on the menu follow the curve to smaller order than the gain. -/
theorem follow_mean (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m ∈ menu n,
      |(∫ X, kl f m X ∂sampleLaw f n) - curve f n m| ≤ ε*gain f f' n := by
  have h := fisher_pos hf hc hb
  filter_upwards [calibration hf hc hb,coupling_small 11 h he,eventually_ge_atTop 1]
    with n cal cs hn m hm
  have := hf.isProbability_sample n
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have nb : 1/(n:ℝ) ≤ (n:ℝ)^(-(7/8):ℝ) := by
    rw [one_div,← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le n1 (by norm_num)
  have a := abs_le.mp (cal m hm).1
  refine le_trans ?_ cs
  have e : (∫ X, kl f m X ∂sampleLaw f n) = entropyInt f + ∫ X, test f m X ∂sampleLaw f n := by
    rw [mean_kl hf,mean_test hf]; unfold bias entropyInt; ring
  have eq : (∫ X, kl f m X ∂sampleLaw f n) - curve f n m =
      ((∫ X, test f m X ∂sampleLaw f n) - base f m - (m-1:ℝ)/(2*n)) - 1/n/2 := by
    rw [e]; unfold curve bias entropyInt; field_simp; ring
  have : 0 ≤ 1/(n:ℝ) := by positivity
  rw [eq,abs_le]
  constructor <;> linarith

/-- All near minimizers of a common event lie within a constant times the gain. -/
theorem near (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ X : Fin n → ℝ, Quiet f f' C n X → ∀ m,
      (menuWin n (losses f X) m ∨ ∃ r, menuWin n (scores f r X) m) →
        |kl f m X - kl f (best f f' n) X| ≤ K*gain f f' n := by
  have hf1 := hf.toUnitH1
  have h := fisher_pos hf1 hc hb
  obtain ⟨K,hK,fo⟩ := follow hf hc hb hC
  obtain ⟨S,hS,sc⟩ := scale_compare hf1 h
  refine ⟨20*K+20*K*S+10,by positivity,?_⟩
  filter_upwards [fo,sc,menu_floor hf hc hb one_pos,critical_flat hf hc hb one_pos,
    best_band h,best_menu h,rate_small hf1 (show 0 < min 1 (1/(4*K)) by positivity),
    gain_pos (optimum_top h),(optimum_top h).eventually_gt_atTop 0,eventually_gt_atTop 0]
    with n fo sc low flat bb bm ha gp op hn X hX m hm
  have np : (0:ℝ) < n := by exact_mod_cast hn
  change 0 < gain f f' n at gp
  set k := best f f' n
  set g := gain f f' n
  set a := tiltRate f f' n
  have a1 : a ≤ 1 := ha.2.trans (min_le_left _ _)
  have a2 : K*a ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left (ha.2.trans (min_le_right _ _)) hK.le).trans_eq ?_
    field_simp
  have mm : m ∈ menu n := by rcases hm with h|⟨r,h⟩ <;> exact h.1
  obtain ⟨p,p'⟩ := fo X hX m mm
  obtain ⟨q,q'⟩ := fo X hX k bm
  have fl := (abs_le.mp (flat k bb)).2
  change curve f n k - level f f' n ≤ 1*g at fl
  have lo := low m mm
  set x := curve f n m
  set y := curve f n k
  have ylev : a*y ≤ (S+1)*g := by
    have e : level f f' n = 3/4*(optimum f f' n/n) := by unfold level floorValue; ring
    have : y ≤ 3/4*(optimum f f' n/n) + g := by rw [e] at fl; linarith
    have := mul_le_mul_of_nonneg_left this ha.1.le
    have o : 0 ≤ a*(optimum f f' n/n) := by have := ha.1; positivity
    have ag : a*g ≤ g := mul_le_of_le_one_left gp.le a1
    linarith [sc.2]
  have xy : x ≤ y + K*(g+a*x) + K*(g+a*y) := by
    have p := abs_le.mp p
    have q := abs_le.mp q
    rcases hm with h|⟨r,h⟩
    · have := h.2 k bm
      unfold losses at this
      linarith
    · have := h.2 k bm
      unfold scores at this
      have p := abs_le.mp (p' r)
      have q := abs_le.mp (q' r)
      linarith
  have Ky : K*(a*y) ≤ K*((S+1)*g) := mul_le_mul_of_nonneg_left ylev hK.le
  have xa : K*(a*x) = K*a*x := by ring
  have ya : K*(a*y) = K*a*y := by ring
  have d : x - y ≤ 4*K*g + 4*K*((S+1)*g) := by
    have : K*a*(x-y) ≤ 1/4*(x-y) ∨ x - y ≤ 0 := by
      rcases le_total (x-y) 0 with h|h
      · exact .inr h
      · exact .inl (mul_le_mul_of_nonneg_right a2 h)
    have z1 : 0 ≤ K*g := by positivity
    have z2 : 0 ≤ K*((S+1)*g) := by positivity
    rcases this with h|h
    · linarith
    · linarith
  have d' : -(2*g) ≤ x - y := by linarith
  have ax : a*x ≤ a*y + a*(4*K*g + 4*K*((S+1)*g)) := by
    have := mul_le_mul_of_nonneg_left d ha.1.le
    linarith
  have Kx : K*(a*x) ≤ K*((S+1)*g) + 1/4*(4*K*g + 4*K*((S+1)*g)) := by
    have := mul_le_mul_of_nonneg_left ax hK.le
    have z : 0 ≤ 4*K*g + 4*K*((S+1)*g) := by positivity
    have := mul_le_mul_of_nonneg_right a2 z
    linarith
  have z1 : 0 ≤ K*g := by positivity
  have z2 : 0 ≤ K*S*g := by positivity
  have p := abs_le.mp p
  have q := abs_le.mp q
  rw [abs_le]
  constructor <;> linarith

end OracleCount.RegularSecond.AIC.LogScore
