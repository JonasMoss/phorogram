module

public import CountClt.LimitUnits
public import CountClt.LimitStep
public import SharpCount.ContactGain
public import SharpRisk.BlockBias
import Mathlib.Tactic

/-! # The mesh model of a window

For step 3 of section 10.3 of `oracle/notes/clt-lean.md`. For a fixed number of cells and a large
sample, the cost and the tube mass of a mesh step are those of the model with the path of
`winNoise`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot SharpRisk SharpCount SharpCount.Mesh OracleCount.AlmostSure

variable {f g : ℝ → ℝ} {n k : ℕ} {X : Fin n → ℝ} {L : ℝ} {u v : ℕ → ℝ}

theorem le_pt {u D : ℝ} (hD : 0 < D) (i : ℕ) : u ≤ pt u D i := by
  unfold pt; have : 0 ≤ i*D := by positivity
  linarith

/-- The path of the model is the path of the count errors, up to one factor. -/
theorem path_winNoise (hf : Continuous f) (hn : 0 < n) (hk : 0 < k) (hL : 0 < L) {u v : ℝ}
    (huv : u < v) (X : Fin n → ℝ) (i : ℕ) :
    path (L/k) (winNoise f g n u v k (draw n X)) i =
      SignType.sign (g u) * (√(L/(n*∫ x in u..v, f x)) *
        (n*massErr f X u (pt u ((v-u)/k) i))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hD : 0 < (v-u)/k := div_pos (sub_pos.mpr huv) hk'
  have h1 : √(L/k)/√(n*(∫ x in u..v, f x)/k) = √(L/(n*∫ x in u..v, f x)) := by
    rw [← Real.sqrt_div (by positivity), div_div_div_cancel_right₀ hk'.ne']
  have h2 (l : ℕ) : winNoise f g n u v k (draw n X) l = SignType.sign (g u) *
      (n*massErr f X u (pt u ((v-u)/k) (l+1)) - n*massErr f X u (pt u ((v-u)/k) l))/
        √(n*(∫ x in u..v, f x)/k) := by
    have h3 := sampleMass_eq_cnt (draw n X) (pt u ((v-u)/k) l) (pt u ((v-u)/k) (l+1))
    change sampleMass X _ _ = _/(n:ℝ) at h3
    rw [eq_div_iff hn'.ne'] at h3
    have h4 := massErr_join (f := f) (X := X) (a := u) (b := pt u ((v-u)/k) l)
      (c := pt u ((v-u)/k) (l+1)) (le_pt hD l)
      (pt_mono hD (Nat.le_succ l))
    rw [← mul_sub, ← h4, add_sub_cancel_left, massErr, mul_sub, mul_comm (n:ℝ) (sampleMass _ _ _),
      h3, prim_sub hf]
    simp only [winNoise, pt, Nat.cast_add, Nat.cast_one]
  have h5 : massErr f X u (pt u ((v-u)/k) 0) = 0 := by simp [pt, massErr, sampleMass]
  rw [path, Finset.sum_congr rfl fun l _ => h2 l, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_range_sub fun l => (n:ℝ)*massErr f X u (pt u ((v-u)/k) l), h5, ← h1]
  ring

/-- On the window f is close to a line. -/
theorem Smooth.line (h : Smooth f g) {u v ε : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (hε : ∀ x ∈ Icc u v, |g x - g u| ≤ ε) {l y : ℝ} (hl : u ≤ l) (hy : l ≤ y) (hyv : y ≤ v) :
    |f y - ((f l - g u*l) + g u*y)| ≤ ε*(y-l) := by
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := h.deriv_cont.intervalIntegrable a b
  have h1 : f y - ((f l - g u*l) + g u*y) = ∫ z in l..y, (g z - g u) := by
    rw [intervalIntegral.integral_sub (hi l y) (intervalIntegrable_const (c := g u)),
      intervalIntegral.integral_const, smul_eq_mul, h.prim y ⟨by linarith, by linarith⟩,
      h.prim l ⟨by linarith, by linarith⟩,
      ← intervalIntegral.integral_interval_sub_left (hi 0 y) (hi 0 l)]
    ring
  rw [h1, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hy)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le hy] at hx
  exact hε x ⟨hl.trans hx.1.le, hx.2.trans hyv⟩

/-- The bias of a mesh step in local units. -/
theorem mesh_bias (h : Smooth f g) (hs : WinSeq f g L u v) (hL : 0 < L) (hk : 0 < k) {τ : ℝ}
    (hτ : 0 < τ) : ∀ᶠ n : ℕ in atTop, ∀ i j, i < j → j ≤ k →
      |n*bias f (pt (u n) ((v n - u n)/k) i) (pt (u n) ((v n - u n)/k) j)/f (u n) -
        wid (L/k) i j^3/12| ≤ τ*(wid (L/k) i j^3/12) := by
  obtain ⟨s, c, C, hss, hc, hC, hb⟩ := h.bounds
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let ε := min 1 (τ/1000)
  have hε : 0 < ε := by positivity
  have h1 : Tendsto (fun n => ((v n - u n)/unitLen f g n (u n)/L)^3) atTop (𝓝 1) := by
    have := (hs.len.div_const L).pow 3
    rwa [div_self hL.ne', one_pow] at this
  have h2 := Metric.tendsto_nhds.mp h1 (min 1 (τ/2)) (by positivity)
  filter_upwards [h2, hs.near_deriv h (show 0 < ε*c by positivity), eventually_gt_atTop 0]
    with n h2 hg hn i j hij hj
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have huv := hs.lt n
  have hm := hs.mem_left n
  obtain ⟨b1, -, b3, -⟩ := hb _ hm
  have hf0 : 0 < f (u n) := by linarith
  have hga : c ≤ |g (u n)| := b3.trans ((le_abs_self _).trans_eq (by
    rcases hss with rfl | rfl <;> simp))
  have hℓ := h.unitLen_pos hn hm
  have hcube := h.unit_cube hn hm
  set ℓ := unitLen f g n (u n)
  set D := (v n - u n)/k
  have hD : 0 < D := div_pos (sub_pos.mpr huv) hk'
  set l := pt (u n) D i
  set r := pt (u n) D j
  have hlr : l < r := pt_strict hD hij
  have hul : u n ≤ l := le_pt hD i
  have hrv : r ≤ v n := (pt_mono hD hj).trans_eq (by simp only [pt, D]; field_simp; ring)
  have hw := sub_pos.mpr hlr
  set γ := |g (u n)|
  have hγ : 0 < γ := hc.trans_le hga
  have h3 := bias_near h.cont hlr (a := g (u n)) (b := f l - g (u n)*l) (e := ε*γ*(r-l))
    fun y hy => by
      refine (h.line hm.1 (hs.high n) hg hul hy.1 (hy.2.trans hrv)).trans ?_
      have e1 : y - l ≤ r - l := by linarith [hy.2]
      exact mul_le_mul (by gcongr) e1 (sub_nonneg.mpr hy.1) (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ τ/1000 := min_le_right _ _
  have h4 : |bias f l r - g (u n)^2*(r-l)^3/12| ≤ 8*ε*(g (u n)^2*(r-l)^3) := by
    refine h3.trans ?_
    have e1 : (r-l)*(2*γ*(r-l)*(2*(ε*γ*(r-l))) + (2*(ε*γ*(r-l)))^2) =
      (4*ε + 4*ε^2)*(γ^2*(r-l)^3) := by ring
    rw [e1, ← sq_abs (g (u n))]
    have : 4*ε + 4*ε^2 ≤ 8*ε := by nlinarith
    change _ ≤ 8*ε*(γ^2*(r-l)^3)
    gcongr
  -- local units
  have hr : r - l = wid (L/k) i j * ((v n - u n)/ℓ/L) * ℓ := by
    simp only [r, l, pt, wid, D]; field_simp; ring
  set q := (v n - u n)/ℓ/L
  set w := wid (L/k) i j
  have hw0 : 0 < w := wid_pos (by positivity) hij
  have e2 : n*(g (u n)^2*(r-l)^3)/f (u n) = w^3*q^3 := by
    rw [hr, div_eq_iff hf0.ne', ← hcube]; ring
  rw [Real.dist_eq] at h2
  have h5 : |n*bias f l r/f (u n) - w^3*q^3/12| ≤ 8*ε*(w^3*q^3) := by
    have e3 : n*bias f l r/f (u n) - w^3*q^3/12 =
        n/f (u n)*(bias f l r - g (u n)^2*(r-l)^3/12) := by rw [← e2]; ring
    rw [e3, abs_mul, abs_of_pos (by positivity : 0 < (n:ℝ)/f (u n)), ← e2]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring)
  have q1 : |q^3 - 1| ≤ τ/2 := h2.le.trans (min_le_right _ _)
  have q2 : q^3 ≤ 2 := by linarith [(abs_le.mp (h2.le.trans (min_le_left _ _))).2]
  have w3 : 0 < w^3 := by positivity
  have h6 : |w^3*q^3/12 - w^3/12| ≤ w^3*(τ/24) := by
    have : w^3*q^3/12 - w^3/12 = w^3/12*(q^3-1) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ w^3/12*(τ/2) := by gcongr
      _ = _ := by ring
  have h7 : 8*ε*(w^3*q^3) ≤ w^3*(τ/50) := by
    calc _ ≤ 8*(τ/1000)*(w^3*2) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos w3 hτ]
  have h8 := abs_sub_le (n*bias f l r/f (u n)) (w^3*q^3/12) (w^3/12)
  nlinarith [mul_pos w3 hτ]

/-- **The cost of a mesh step.** -/
theorem mesh_cost (h : Smooth f g) (hs : WinSeq f g L u v) (hL : 0 < L) (hk : 0 < k) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) : ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, ∀ i j, i < j → j ≤ k →
      let W := path (L/k) (winNoise f g n (u n) (v n) k (draw n X))
      let c := cellCost f X (u n) ((v n - u n)/k) i j/f (u n)
      stepOf (cst (L/k) W) i j ≤ (1+τ)*c ∧ c ≤ (1+τ)*stepOf (cst (L/k) W) i j := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : Tendsto (fun n => f (u n)*(v n - u n)/∫ x in (u n)..(v n), f x) atTop (𝓝 1) := by
    have h2 := (hs.len.div (hs.mass_ratio h) hL.ne')
    rw [div_self hL.ne'] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h3 := (h.unitLen_pos hn (hs.mem_left n)).ne'
    have h4 := (h.pos (hs.mem_left n)).ne'
    have h6 : (n:ℝ) ≠ 0 := by positivity
    have h7 : 0 < ∫ x in (u n)..(v n), f x := intervalIntegral.intervalIntegral_pos_of_pos_on
      (h.cont.intervalIntegrable _ _)
      (fun x hx => h.pos (hs.sub n (Ioo_subset_Icc_self hx))) (hs.lt n)
    simp only [Pi.div_apply]
    unfold unitMass
    field_simp
  filter_upwards [mesh_bias h hs hL hk (show 0 < τ/2 by positivity),
    Metric.tendsto_nhds.mp h1 (τ/2) (by positivity), eventually_gt_atTop 0]
    with n hbias hq hn X i j hij hj
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have huv := hs.lt n
  have hf0 := h.pos (hs.mem_left n)
  have hI : 0 < ∫ x in (u n)..(v n), f x := intervalIntegral.intervalIntegral_pos_of_pos_on
    (h.cont.intervalIntegrable _ _)
    (fun x hx => h.pos (hs.sub n (Ioo_subset_Icc_self hx))) huv
  have hb := hbias i j hij hj
  rw [Real.dist_eq] at hq
  have hD : 0 < (v n - u n)/k := div_pos (sub_pos.mpr huv) hk'
  intro W c
  set D := (v n - u n)/k
  set l := pt (u n) D i
  set r := pt (u n) D j
  set I := ∫ x in (u n)..(v n), f x
  have hlr : l < r := pt_strict hD hij
  have hul : u n ≤ l := le_pt hD i
  have hij' : (0:ℝ) < (j:ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
  have hrl : r - l = ((j:ℝ)-i)*((v n - u n)/k) := by simp only [r, l, pt, D]; ring
  have hw := sub_pos.mpr hlr
  have hs2 : ((SignType.sign (g (u n)) : ℝ))^2 = 1 := by
    rcases lt_or_gt_of_ne (h.ne (hs.mem_left n)) with h3 | h3
    · simp [sign_neg h3]
    · simp [sign_pos h3]
  set A := n*massErr f X l r^2/(r-l)
  have hA : 0 ≤ A := by positivity
  have hW : (W j - W i)^2/wid (L/k) i j = A/f (u n)*(f (u n)*(v n - u n)/I) := by
    have e1 := massErr_join (f := f) (X := X) hul hlr.le
    have e2 : W j - W i = SignType.sign (g (u n)) * (√(L/(n*I))*(n*massErr f X l r)) := by
      simp only [W, path_winNoise h.cont hn hk hL huv]
      change SignType.sign (g (u n)) * (√(L/(n*I))*(n*massErr f X (u n) r)) -
        SignType.sign (g (u n)) * (√(L/(n*I))*(n*massErr f X (u n) l)) = _
      rw [← e1]; ring
    rw [e2, mul_pow, hs2, one_mul, mul_pow, Real.sq_sqrt (by positivity)]
    simp only [A, wid]
    rw [hrl]
    have := (sub_pos.mpr huv).ne'
    field_simp
  have hc : c = n*bias f l r/f (u n) + A/f (u n) := by
    simp only [c, A]
    rw [cellCost, binLossOf_bias h.cont X hlr]
    ring
  rw [stepOf_cst (by positivity) hij, hW, hc]
  set q := f (u n)*(v n - u n)/I
  set a := A/f (u n)
  have ha : 0 ≤ a := by positivity
  have hw3 : 0 ≤ wid (L/k) i j^3/12 := by
    have := wid_pos (δ := L/k) (by positivity) hij
    positivity
  set w := wid (L/k) i j^3/12
  set y := n*bias f l r/f (u n)
  obtain ⟨q1, q2⟩ := abs_lt.mp hq
  obtain ⟨y1, y2⟩ := abs_le.mp hb
  have a1 : a*q ≤ (1+τ)*a := by nlinarith
  have a2 : a ≤ (1+τ)*(a*q) := by
    have : 1 ≤ (1+τ)*q := by nlinarith
    nlinarith
  have w1 : w ≤ (1+τ)*y := by
    have h1 : (1-τ/2)*w ≤ y := by linarith
    have h2 : 1 ≤ (1+τ)*(1-τ/2) := by nlinarith
    calc w = 1*w := (one_mul _).symm
      _ ≤ (1+τ)*(1-τ/2)*w := by gcongr
      _ = (1+τ)*((1-τ/2)*w) := by ring
      _ ≤ _ := by gcongr
  have w2 : y ≤ (1+τ)*w := by nlinarith
  constructor <;> linarith

/-- The chord of the distribution function in the window. -/
theorem mesh_chord (h : Smooth f g) {u v ε : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (hε : ∀ x ∈ Icc u v, |g x - g u| ≤ ε) {p t r : ℝ} (hp : u ≤ p) (hpt : p ≤ t) (htr : t < r)
    (hr : r ≤ v) :
    |(prim f t - prim f p) - (t-p)/(r-p)*(prim f r - prim f p) + g u*((t-p)*(r-t))/2| ≤
      ε*((t-p)*(r-t)) := by
  rcases hpt.eq_or_lt with rfl | hpt
  · simp
  have hi (s t : ℝ) : IntervalIntegrable g volume s t := h.deriv_cont.intervalIntegrable s t
  let φ (y : ℝ) := f 0 + ∫ z in (0:ℝ)..y, g z
  have hφ : Continuous φ := continuous_const.add (intervalIntegral.continuous_primitive hi 0)
  have hF {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : prim φ y = prim f y := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le h0] at hz
    exact (h.prim z ⟨hz.1, hz.2.trans h1⟩).symm
  have h1 := chord_near hφ hi (fun s t => by
    simp only [φ]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)])
    (g u) hpt htr
  have hw : 0 < r - p := by linarith
  have h2 : (∫ z in p..r, |g z - g u|) ≤ ε*(r-p) := by
    calc _ ≤ ∫ z in p..r, ε := by
          refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const
            fun z hz => hε z ⟨hp.trans hz.1, hz.2.trans hr⟩
          exact ((h.deriv_cont.sub continuous_const).abs).intervalIntegrable _ _
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hP : 0 ≤ (t-p)*(r-t) := mul_nonneg (by linarith) (by linarith)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg hP hw.le))
  have e1 : (t-p)*(r-t)/(r-p)*(ε*(r-p)) = ε*((t-p)*(r-t)) := by field_simp
  rw [e1, ← abs_neg] at h3
  refine le_trans (le_of_eq ?_) h3
  congr 1
  rw [chordDev, hF (by linarith) (by linarith), hF (by linarith) (by linarith),
    hF (by linarith) (by linarith)]
  ring

/-- **The gap of a mesh step**, for paths of bounded size. -/
theorem mesh_gap (h : Smooth f g) (hs : WinSeq f g L u v) (hL : 0 < L) (hk : 0 < k) {τ R : ℝ}
    (hτ : 0 < τ) (hR : 0 ≤ R) : ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ,
      let D := (v n - u n)/k
      let W := path (L/k) (winNoise f g n (u n) (v n) k (draw n X))
      (∀ i ≤ k, |n*massErr f X (u n) (pt (u n) D i)| ≤ R*√(unitMass f g n (u n))) →
      ∀ i l j, i ≤ l → l < j → j ≤ k →
      |(SignType.sign (g (u n)) : ℝ)*(n*(sampleMass X (pt (u n) D i) (pt (u n) D l) -
          (pt (u n) D l - pt (u n) D i)*sampleHeight X (pt (u n) D i) (pt (u n) D j)))/
            √(unitMass f g n (u n)) -
        (W l - itp (L/k) W i j l - wid (L/k) i l*wid (L/k) l j/2)| ≤ τ := by
  obtain ⟨s, c, C, hss, hc, hC, hb⟩ := h.bounds
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let ε := τ/(3*(L+1)^2)
  have hε : 0 < ε := by positivity
  have h1 : Tendsto (fun n : ℕ => √(L/(n*(∫ x in (u n)..(v n), f x)/unitMass f g n (u n)))) atTop
      (𝓝 1) := by
    have h2 := ((tendsto_const_nhds (x := L)).div (hs.mass_ratio h) hL.ne').sqrt
    rwa [div_self hL.ne', Real.sqrt_one] at h2
  have h2 : Tendsto (fun n => ((v n - u n)/unitLen f g n (u n))^2) atTop (𝓝 (L^2)) := hs.len.pow 2
  filter_upwards [Metric.tendsto_nhds.mp h1 (τ/(12*(R+1))) (by positivity),
    Metric.tendsto_nhds.mp h2 (2*τ/3) (by positivity),
    hs.len.eventually_lt_const (show L < L+1 by linarith),
    hs.near_deriv h (show 0 < ε*c by positivity), eventually_gt_atTop 0]
    with n hq hL2 hL1 hg hn X
  intro D W hX i l j hil hlj hj
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have huv := hs.lt n
  have hm := hs.mem_left n
  obtain ⟨b1, -, b3, -⟩ := hb _ hm
  have hf0 : 0 < f (u n) := by linarith
  have hga : c ≤ |g (u n)| := b3.trans ((le_abs_self _).trans_eq (by
    rcases hss with rfl | rfl <;> simp))
  have hℓ := h.unitLen_pos hn hm
  have hN := h.unitMass_pos hn hm
  have hslope := h.unit_slope hn hm
  have hNdef : unitMass f g n (u n) = n*f (u n)*unitLen f g n (u n) := rfl
  have hI : 0 < ∫ x in (u n)..(v n), f x := intervalIntegral.intervalIntegral_pos_of_pos_on
    (h.cont.intervalIntegrable _ _)
    (fun x hx => h.pos (hs.sub n (Ioo_subset_Icc_self hx))) huv
  have hD : 0 < D := div_pos (sub_pos.mpr huv) hk'
  rw [Real.dist_eq] at hq hL2
  have hWx (i : ℕ) := path_winNoise (g := g) h.cont hn hk hL huv X i
  set ℓ := unitLen f g n (u n)
  set N := unitMass f g n (u n)
  set I := ∫ x in (u n)..(v n), f x
  set σ : ℝ := (SignType.sign (g (u n)) : ℝ)
  have hσ : |σ| = 1 := by
    rcases lt_or_gt_of_ne (h.ne hm) with h3 | h3
    · simp [σ, sign_neg h3]
    · simp [σ, sign_pos h3]
  have hσg : σ*g (u n) = |g (u n)| := by
    rcases lt_or_gt_of_ne (h.ne hm) with h3 | h3
    · simp [σ, sign_neg h3, abs_of_neg h3]
    · simp [σ, sign_pos h3, abs_of_pos h3]
  set γ := |g (u n)|
  have hγ : 0 < γ := hc.trans_le hga
  have hs0 : 0 < √N := Real.sqrt_pos.mpr hN
  -- the unit of the parabola
  have hpar : n*γ*ℓ^2 = √N := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq hN.le (by positivity)]
    have e1 : γ^2 = g (u n)^2 := sq_abs _
    have e2 : n*γ*ℓ^2*(n*γ*ℓ^2) = γ^2*ℓ^2*(n*ℓ)^2 := by ring
    have e3 : g (u n)^2*ℓ^2*N*(n*ℓ)^2 = N*N := by
      rw [hslope]; nth_rewrite 1 [hNdef]; nth_rewrite 1 [hNdef]; ring
    rw [e2, e1]
    exact (mul_left_cancel₀ hN.ne' (by linarith)).symm
  -- the path
  let x (i : ℕ) : ℝ := σ*(n*massErr f X (u n) (pt (u n) D i))/√N
  set q := √(L/(n*I/N))
  have hW (i : ℕ) : W i = q*x i := by
    have e1 : √(L/(n*I))= q/√N := by
      simp only [q]
      rw [← Real.sqrt_div (by positivity)]
      congr 1; field_simp
    simp only [W, x]
    rw [hWx i, e1]; ring
  have hx (i : ℕ) (hi : i ≤ k) : |x i| ≤ R := by
    simp only [x]
    rw [abs_div, abs_mul, hσ, one_mul, abs_of_pos hs0, div_le_iff₀ hs0]
    exact hX i hi
  have hij : i < j := hil.trans_lt hlj
  have hij' : (0:ℝ) < (j:ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
  have hil' : (0:ℝ) ≤ (l:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hil)
  have hlj' : (0:ℝ) < (j:ℝ)-l := sub_pos.mpr (by exact_mod_cast hlj)
  set lam : ℝ := ((l:ℝ)-i)/((j:ℝ)-i)
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := (div_le_one hij').mpr (by linarith)
  have hjk : (j:ℝ) ≤ k := by exact_mod_cast hj
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  -- the chord
  have hpl := pt_mono (u := u n) hD hil
  have hlr := pt_strict (u := u n) hD hlj
  have hch := mesh_chord h hm.1 (hs.high n) hg (le_pt hD i) hpl hlr
    ((pt_mono hD hj).trans_eq (by simp only [pt, D]; field_simp; ring))
  have d1 : pt (u n) D l - pt (u n) D i = ((l:ℝ)-i)*D := by unfold pt; ring
  have d2 : pt (u n) D j - pt (u n) D l = ((j:ℝ)-l)*D := by unfold pt; ring
  have d3 : pt (u n) D j - pt (u n) D i = ((j:ℝ)-i)*D := by unfold pt; ring
  have d4 : ((l:ℝ)-i)*D/(((j:ℝ)-i)*D) = lam := mul_div_mul_right _ _ hD.ne'
  rw [d1, d2, d3, d4] at hch
  set Q := (prim f (pt (u n) D l) - prim f (pt (u n) D i)) -
    lam*(prim f (pt (u n) D j) - prim f (pt (u n) D i))
  set P := ((l:ℝ)-i)*((j:ℝ)-l)
  have hP0 : 0 ≤ P := by positivity
  have hPk : P ≤ k^2 := by
    calc P ≤ k*k := mul_le_mul (by linarith) (by linarith) hlj'.le hk'.le
      _ = _ := by ring
  have eP : ((l:ℝ)-i)*D*(((j:ℝ)-l)*D) = P*D^2 := by ring
  rw [eP] at hch
  -- the two parts
  have m1 := massErr_join (f := f) (X := X) (le_pt (u := u n) hD i) hpl
  have m2 := massErr_join (f := f) (X := X) (le_pt (u := u n) hD i) (hpl.trans hlr.le)
  have split : σ*(n*(sampleMass X (pt (u n) D i) (pt (u n) D l) -
      (pt (u n) D l - pt (u n) D i)*sampleHeight X (pt (u n) D i) (pt (u n) D j)))/√N =
      (x l - x i - lam*(x j - x i)) + σ*(n*Q)/√N := by
    have e1 : sampleMass X (pt (u n) D i) (pt (u n) D l) =
        massErr f X (pt (u n) D i) (pt (u n) D l) +
          (prim f (pt (u n) D l) - prim f (pt (u n) D i)) := by rw [massErr]; ring
    have e2 : (pt (u n) D l - pt (u n) D i)*sampleHeight X (pt (u n) D i) (pt (u n) D j) =
        lam*(massErr f X (pt (u n) D i) (pt (u n) D j) +
          (prim f (pt (u n) D j) - prim f (pt (u n) D i))) := by
      rw [sampleHeight, d1, d3, mul_div_assoc', mul_div_right_comm, d4, massErr]; ring
    rw [e1, e2]
    simp only [x, Q]
    rw [← m1, ← m2]
    ring
  have model : W l - itp (L/k) W i j l = q*(x l - x i - lam*(x j - x i)) := by
    rw [itp, slp, hW, hW, hW]
    have : wid (L/k) i l/wid (L/k) i j = lam := by
      unfold wid; exact mul_div_mul_right _ _ (by positivity)
    rw [div_mul_eq_mul_div, mul_div_assoc, this]; ring
  rw [split, model]
  have t1 : |(x l - x i - lam*(x j - x i)) - q*(x l - x i - lam*(x j - x i))| ≤ τ/3 := by
    have e1 : (x l - x i - lam*(x j - x i)) - q*(x l - x i - lam*(x j - x i)) =
        -(q-1)*(x l - x i - lam*(x j - x i)) := by ring
    have e2 : |x l - x i - lam*(x j - x i)| ≤ 4*(R+1) := by
      have a1 := hx l (hlj.le.trans hj)
      have a2 := hx i (hij.le.trans hj)
      have a3 := hx j hj
      have a4 := abs_sub (x l - x i) (lam*(x j - x i))
      have a5 := abs_sub (x l) (x i)
      have a6 := abs_sub (x j) (x i)
      rw [abs_mul, abs_of_nonneg hlam0] at a4
      have a7 : lam*|x j - x i| ≤ 1*|x j - x i| := by gcongr
      linarith
    rw [e1, abs_mul, abs_neg]
    calc _ ≤ τ/(12*(R+1))*(4*(R+1)) := mul_le_mul hq.le e2 (abs_nonneg _) (by positivity)
      _ = _ := by field_simp; norm_num
  have hkD : (k*(D/ℓ))^2 = ((v n - u n)/ℓ)^2 := by simp only [D]; congr 1; field_simp
  have hL' : 0 < (v n - u n)/ℓ := div_pos (sub_pos.mpr huv) hℓ
  have t2 : |σ*(n*Q)/√N + P*(D/ℓ)^2/2| ≤ τ/3 := by
    have e1 : σ*(n*Q)/√N + P*(D/ℓ)^2/2 = σ*n/√N*(Q + g (u n)*(P*D^2)/2) := by
      have e3 : (D/ℓ)^2 = n*γ*D^2/√N := by rw [← hpar]; field_simp
      rw [e3, ← hσg]; ring
    rw [e1, abs_mul, abs_div, abs_mul, hσ, one_mul, abs_of_pos hn', abs_of_pos hs0]
    calc n/√N*|Q + g (u n)*(P*D^2)/2| ≤ n/√N*(ε*c*(P*D^2)) := by gcongr
      _ ≤ n/√N*(ε*γ*(k^2*D^2)) := by gcongr
      _ = ε*(k*(D/ℓ))^2 := by rw [← hpar]; field_simp
      _ ≤ ε*(L+1)^2 := by rw [hkD]; gcongr
      _ = _ := by simp only [ε]; field_simp
  have t3 : |P*(D/ℓ)^2/2 - wid (L/k) i l*wid (L/k) l j/2| ≤ τ/3 := by
    have e1 : P*(D/ℓ)^2/2 - wid (L/k) i l*wid (L/k) l j/2 =
        P/k^2/2*(((v n - u n)/ℓ)^2 - L^2) := by
      rw [← hkD]; simp only [wid, P]; field_simp
    have hP1 : P/k^2 ≤ 1 := (div_le_one (by positivity)).mpr hPk
    rw [e1, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 1/2*(2*τ/3) := by gcongr
      _ = _ := by ring
  have e0 : x l - x i - lam*(x j - x i) + σ*(n*Q)/√N -
      (q*(x l - x i - lam*(x j - x i)) - wid (L/k) i l*wid (L/k) l j/2) =
      ((x l - x i - lam*(x j - x i)) - q*(x l - x i - lam*(x j - x i))) +
        (σ*(n*Q)/√N + P*(D/ℓ)^2/2) - (P*(D/ℓ)^2/2 - wid (L/k) i l*wid (L/k) l j/2) := by ring
  rw [e0]
  refine (abs_sub _ _).trans ?_
  have := abs_add_le ((x l - x i - lam*(x j - x i)) - q*(x l - x i - lam*(x j - x i)))
    (σ*(n*Q)/√N + P*(D/ℓ)^2/2)
  linarith

/-- **Tube mass of one cell.** -/
theorem mesh_tube {a δ ℓ D T M σ : ℝ} {w : ℝ → ℝ} (ha : 0 < a) (hℓ : 0 < ℓ) (hD : 0 < D) (p : ℝ)
    (hw : Measurable w) (hT : |T| = 1) (h : ∀ x ∈ Icc p (p+D), |T*w x - M| ≤ σ) :
    |δ*tri a M - (∫ x in p..(p+D), tri a (w x))/ℓ| ≤ |δ - D/ℓ|/a + D/ℓ*(σ/a^2) := by
  have hTw (y : ℝ) : tri a (T*y) = tri a y := by unfold tri; rw [abs_mul, hT, one_mul]
  have hi : IntervalIntegrable (fun x => tri a (w x)) volume p (p+D) := by
    refine (intervalIntegrable_const (c := 1/a)).mono_fun
      ((tri_continuous a).measurable.comp hw).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (tri_nonneg ha _), Real.norm_of_nonneg (by positivity)]
    exact tri_le ha _
  have h1 : |(∫ x in p..(p+D), tri a (w x)) - D*tri a M| ≤ σ/a^2*D := by
    have e1 : (∫ x in p..(p+D), tri a (w x)) - D*tri a M =
        ∫ x in p..(p+D), (tri a (w x) - tri a M) := by
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have e2 : D = |p + D - p| := by rw [add_sub_cancel_left, abs_of_pos hD]
    rw [e1, ← Real.norm_eq_abs]
    nth_rewrite 2 [e2]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by linarith)] at hx
    rw [Real.norm_eq_abs, ← hTw (w x)]
    exact (tri_lip ha _ _).trans
      (div_le_div_of_nonneg_right (h x (Ioc_subset_Icc_self hx)) (sq_nonneg a))
  have e2 : δ*tri a M - (∫ x in p..(p+D), tri a (w x))/ℓ = (δ - D/ℓ)*tri a M -
      ((∫ x in p..(p+D), tri a (w x)) - D*tri a M)/ℓ := by field_simp; ring
  rw [e2]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (tri_nonneg ha _)]
    exact (mul_le_mul_of_nonneg_left (tri_le ha _) (abs_nonneg _)).trans_eq (by ring)
  · rw [abs_div, abs_of_pos hℓ]
    calc _ ≤ σ/a^2*D/ℓ := by gcongr
      _ = _ := by ring

end OracleCount.CLT
