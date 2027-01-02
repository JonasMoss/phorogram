module

public import RegularSecond.Aggregate.PhasePaper

/-! # A shrinking coefficient on curvature in the all-menu score bound

Keep the spare powers in the displacement, Fourier and diagonal estimates.
The remaining random envelope only needs a first moment. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases.Excess
open Anchored LineSpline Moving
open Spline (menu_ord ord_small)

variable {f v : ℝ → ℝ} {C c : ℝ} {k : ℕ → ℝ → ℝ → ℝ}

def decay (n : ℕ) := (n:ℝ)^(-(1/1000):ℝ)
def unitRate (n : ℕ) := (n:ℝ)^(-(5/6):ℝ)

private theorem rest_scale {A R D t : ℝ} {J : ℝ} (hJ : 0 < J) {m : ℕ} (hr : 1 ≤ R) (hd : D ≤ R*t) :
    rest A C J m D ≤ R * rest A C J m t := by
  have hs : D + √(2*C*J) ≤ R * (t + √(2*C*J)) := by
    linarith only [hd, mul_le_mul_of_nonneg_right hr (sqrt_nonneg (2*C*J))]
  unfold rest
  linarith only [mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ √(2*C*J) + 1 / m / J * √A), mul_le_mul_of_nonneg_left hs (sqrt_nonneg (2*C*(1/m)))]

/-- The linear displacement of the common slope correction is paid for
by part of the risk gap and a quadratic remainder. -/
private theorem drift_cost (D : LineSpline.Dens univ f v C) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, ∀ R x : ℝ, 1 ≤ R →
      x ≤ R * (n:ℝ)^(-(1/8)+1/200:ℝ) →
      let M := bestCount (LineSpline.pr v) n
      let J := gap4 c n
      2 * (rest (∫ x, v x ^ 2) C J m x * (m:ℝ)⁻¹ ^ 2) +
        √(∫ x, v x ^ 2) * (2 * (x + √(2*C*J))) *
          (|(m:ℝ) - M| * ((m:ℝ)⁻¹ * M⁻¹ ^ 2 + (m:ℝ)⁻¹ ^ 2 * M⁻¹)) ≤
      decay n / 2 * gap (LineSpline.pr v) n m + 3 * decay n * (R^2 * unitRate n) := by
  obtain ⟨Kr,h1⟩ := rest_ord (c := c) D
  obtain ⟨Ks,h2⟩ := sg_ord (c := c) D
  have hA := D.energy_pos
  let a := ((slopeEnergy (LineSpline.pr v)/6)^(1/3:ℝ))⁻¹
  let K := Ks * (1 * a^2 + 1^2 * a)
  filter_upwards [nums D hc, menu_ord,
    ord_small (Kr * 1^2) (a := -(19/100) + (-(1/3-1/100))*2) (b := -(1/1000) + -(5/6)) (by norm_num) one_pos,
    ord_small (K^2*(1*1)) (a := (-(12/100) + -(98/100))*2 + (1/3+1/100+1))
      (b := 2 * -(1/1000) + -(5/6)) (by norm_num) one_pos] with n O ho h3 h4 m hm R x hr hd
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hr0 : 0 ≤ R := zero_le_one.trans hr
  obtain ⟨hm0,hmu,hmi⟩ := ho m hm
  let t := (n:ℝ)^(-(1/8)+1/200:ℝ)
  let s := decay n * unitRate n
  let M := bestCount (LineSpline.pr v) n
  let J := gap4 c n
  let u := (m:ℝ)⁻¹ * M⁻¹ ^ 2 + (m:ℝ)⁻¹ ^ 2 * M⁻¹
  let p := √(∫ x, v x ^ 2) * (2*(t + √(2*C*J))) * u
  have ht : Spline.Ord n t 1 (-(1/8)+1/200) := ⟨by unfold t; positivity, by rw [one_mul]⟩
  have hrst := (h1 O hmi ht).mul hn (hmi.pow hn 2)
  push_cast at hrst
  have hr1 := h3 _ hrst
  rw [one_mul,rpow_add hn] at hr1
  have hr2 : rest (∫ x, v x ^ 2) C J m x * (m:ℝ)⁻¹^2 ≤ R^2*s := by
    calc
      _ ≤ R * rest (∫ x, v x ^ 2) C J m t * (m:ℝ)⁻¹^2 :=
        mul_le_mul_of_nonneg_right (rest_scale O.pos hr hd) (sq_nonneg _)
      _ ≤ R*s := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr1 hr0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by unfold s decay unitRate; positivity)
  have ou : Spline.Ord n u (1*a^2 + 1^2*a) (-(98/100)) :=
    (hmi.mul hn (O.Mi.pow hn 2)).add hn1 ((hmi.pow hn 2).mul hn O.Mi) (by norm_num) (by norm_num)
  have on' : Spline.Ord n n 1 1 := ⟨hn.le, by simp⟩
  have op := (((h2 O ht).mul hn ou).pow hn 2).mul hn (hmu.mul hn on')
  push_cast at op
  have he : 0 < decay n := by unfold decay; positivity
  have hp : p^2*(m*n:ℝ) ≤ decay n * s := by
    have hh := h4 _ op
    rw [one_mul,rpow_add hn, two_mul (-(1/1000):ℝ),rpow_add hn,mul_assoc ((n:ℝ)^(-(1/1000):ℝ))] at hh
    exact hh
  have hy := young_gap (R := R) he (by positivity : 0 < (m*n:ℝ))
    (displacement hA O.one hm0) hp
  have hs : x + √(2*C*J) ≤ R * (t + √(2*C*J)) := by
    change x ≤ R*t at hd
    linarith only [hd, mul_le_mul_of_nonneg_right hr (sqrt_nonneg (2*C*J))]
  have hmpos : 0 < M := O.Mpos
  have hu : 0 ≤ u := by unfold u; positivity
  have hv := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ √(∫ x, v x ^ 2) * (|(m:ℝ)-M| * u) by positivity)
  dsimp only
  rw [show 1 / (2 * decay n) * (R ^ 2 * (decay n * s)) = R^2*s/2 by field_simp] at hy
  have hz : 0 ≤ R^2*s := by unfold s unitRate; positivity
  unfold p u M J s at *
  linarith only [hr2,hy,hv,hz]

private theorem wave_cost (D : LineSpline.Dens univ f v C)
    (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, ∀ b,
      2 * (|Moving.wave b v (gap4 c n) m| * (m:ℝ)⁻¹^2) ≤
        decay n / 2 * gap (LineSpline.pr v) n m + K * (n:ℝ)^(-(5/6):ℝ) := by
  have hA := D.energy_pos
  let a := (slopeEnergy (LineSpline.pr v)/6)^(1/3:ℝ)
  obtain ⟨B,hb⟩ := Moving.wave_ord (c := c) D (2*a⁻¹) (p := 1/3) le_rfl
  obtain ⟨L,hl⟩ := Moving.wave_ord (c := c) D 1 (p := 1/3-1/100) (by norm_num)
  let K := 2 * |B * (2*a⁻¹)^2|
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  filter_upwards [nums D hc,ord_small L (a := -((1/3-1/100)/2)) (b := -(1/1000))
    (ε := slopeEnergy (LineSpline.pr v)/480) (by norm_num) (by positivity)] with n O hs m hm b
  have he : 0 < decay n := by unfold decay; have := O.one; positivity
  have hn : (0:ℝ) < n := by exact_mod_cast O.one
  obtain ⟨hm0,hi⟩ := O.menu m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hg := gap_nonneg hA O.one hm'
  by_cases hnear : CloseTo (LineSpline.pr v) n m
  · have hu := (O.close m hnear).2
    have hw := ((hb O hm hu b).mul hn (hu.pow hn 2)).2
    norm_num at hw
    rw [← inv_pow] at hw
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) hg))
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right
      (le_abs_self _) (by positivity))) (by norm_num)
  · have hw := hs _ (hl O hm hi b)
    change _ ≤ _ * decay n at hw
    have hf := gap_far hA O.one hm' (not_le.mp hnear)
    have hu : slopeEnergy (LineSpline.pr v) / (12 * (m:ℝ)^2) ≤ 10 * gap (LineSpline.pr v) n m := by
      unfold smoothRisk at hf
      linarith [show 0 ≤ (m:ℝ)/n by positivity]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hk (by positivity)))
    calc
      _ ≤ 2 * (slopeEnergy (LineSpline.pr v)/480 * decay n * (m:ℝ)⁻¹^2) := by gcongr
      _ = decay n / 20 * (slopeEnergy (LineSpline.pr v) / (12 * (m:ℝ)^2)) := by field_simp; ring
      _ ≤ decay n / 20 * (10 * gap (LineSpline.pr v) n m) := by gcongr
      _ = _ := by ring

private theorem diagonal_cost (D : LineSpline.Dens univ f v C) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n,
      4 * fac c n m ≤ decay n * gap (LineSpline.pr v) n m + K * (n:ℝ)^(-(5/6):ℝ) := by
  have ha := D.energy_pos
  let a := (slopeEnergy (LineSpline.pr v)/6)^(1/3:ℝ)
  let K := 4*(7*(2*a⁻¹)*c⁻¹^2)
  have hk : 0 ≤ K := by unfold K a; positivity
  refine ⟨K,hk,?_⟩
  filter_upwards [nums D hc,ord_small (7*1*c⁻¹^2*1) (a := -(1/3-1/100)-1/2+(-(1/3-1/100))+1)
    (b := -(1/1000)) (ε := 1/40) (by norm_num) (by positivity)] with n O hs m hm
  have he : 0 < decay n := by unfold decay; have := O.one; positivity
  have hn : (0:ℝ) < n := by exact_mod_cast O.one
  obtain ⟨hm0,hi⟩ := O.menu m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  by_cases hnear : CloseTo (LineSpline.pr v) n m
  · have hu := (fac_ord (p := 1/3) O (O.close m hnear).2).2
    rw [show -(1/3:ℝ)-1/2 = -(5/6) by norm_num] at hu
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg he.le (gap_nonneg ha O.one hm')))
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  · have hu := ((fac_ord (p := 1/3-1/100) O hi).mul hn hi).mul hn
      (show Spline.Ord n n 1 1 from ⟨hn.le, by simp⟩)
    rw [mul_one] at hu
    have hb := hs _ hu
    rw [show (1:ℝ)/40 * (n:ℝ)^(-(1/1000):ℝ) = decay n/40 by unfold decay; ring] at hb
    have hq : fac c n m ≤ decay n/40 * (m/n) := by
      rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ hm'] at hb
      rw [← mul_div_assoc, le_div_iff₀ hn]
      exact hb
    have hg := gap_far ha O.one hm' (not_le.mp hnear)
    unfold smoothRisk at hg
    have ht : (m:ℝ)/n ≤ 10 * gap (LineSpline.pr v) n m := by
      linarith [show 0 ≤ slopeEnergy (LineSpline.pr v) / (12 * (m:ℝ)^2) by positivity]
    linarith only [hq,mul_le_mul_of_nonneg_left ht he.le,
      mul_nonneg hk (by positivity : 0 ≤ (n:ℝ)^(-(5/6):ℝ))]

private theorem off_cost (D : LineSpline.Dens univ f v C) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) (p : Fin 8) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n,
      |Shift.rhoOut (edge m p) f (1/m) (k n) X| ≤ decay n * Y ⟨n,X⟩ := by
  obtain ⟨L,hL⟩ := Shift.rho_menu_scaled_at (fun m => edge m p) D hc K
  let Q := fun (n m : ℕ) (z : ℝ) (X : Fin n → ℝ) => |Shift.rhoOut (edge m p) f (1/m) (k n) X| ≤
    z * (n:ℝ) ^ (-(5/6+1/100):ℝ)
  have ht := menu_tail (A := Q) (K := L) (f := f) (hL.mono fun _ h m hm z hz => (h m hm z hz).1)
  let P := fun (d : Draw) (z : ℝ) => ∀ m ∈ menu d.n, Q d.n m z d.X
  have hb : ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, 1 ≤ z →
      sampleLaw f n {X | ¬ P ⟨n,X⟩ z} ≤ ENNReal.ofReal (|L| / z^4) := by
    filter_upwards [ht,eventually_ge_atTop 1] with n hn h1 z hz
    refine (hn z hz).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
    exact mul_le_of_le_one_right (abs_nonneg _) (rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast h1) (by norm_num))
  obtain ⟨Y,hy,hY⟩ := tail_envelope D.weak.isProbability_sample P (abs_nonneg _) hb
  refine ⟨Y,hy,?_⟩
  filter_upwards [hY,eventually_ge_atTop 1] with n hn h1
  filter_upwards [hn] with X hX m hm
  obtain ⟨z,hz,hp,he⟩ := hX
  have h : (1:ℝ) ≤ n := by exact_mod_cast h1
  unfold decay
  refine (hp m hm).trans (le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity)))
  rw [mul_left_comm,← rpow_add (by linarith : (0:ℝ) < n)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h (by norm_num)) (by linarith)

private theorem one_cost (D : LineSpline.Dens univ f v C) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop,
      ∀ᵐ X ∂sampleLaw f n, ∃ t : ℝ, ∀ m ∈ menu n, ∀ p,
      |residual (fun x => linePilot (k n) X x - f x) (1/m) (edge m p) X - t| ≤
        A * unitRate n + decay n * (2 * gap (LineSpline.pr v) n m + Y ⟨n,X⟩) := by
  obtain ⟨Y,hy,hY⟩ := Anchored.slope_remainder D (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hc K
  choose Z hz hZ using off_cost D hc K
  obtain ⟨A,ha,hw⟩ := wave_cost D hc
  obtain ⟨B,hb,hb'⟩ := diagonal_cost D hc
  have hsum := sum_remainders Finset.univ Z (fun p _ => hz p)
  refine ⟨A+B,by positivity,_,(hy.scale (by norm_num : (0:ℝ) ≤ 3)).add
    (hsum.scale (by norm_num : (0:ℝ) ≤ 2)),?_⟩
  filter_upwards [hY,eventually_all.mpr hZ,hw,hb',drift_cost D hc,nums D hc]
    with n hu hv hw hb' hd O
  filter_upwards [eventually_all.mpr hv] with X hx
  obtain ⟨d,E,R,hr,hu,hd'⟩ := hu X
  refine ⟨sig v d (gap4 c n)/(6 * bestCount (LineSpline.pr v) n ^ 2),?_⟩
  intro m hm p
  have hm0 := (O.menu m hm).1
  have hdec : 0 ≤ decay n := by unfold decay; positivity
  have h1 := (hx p m hm).trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun i => Z i ⟨n,X⟩) (fun i _ => (hz i).1 _) (Finset.mem_univ p)) hdec)
  have h2 := diagonal_le hc O.one hm0 (K n O.one) (edge m p) X
  rw [Shift.rhoOut] at h1
  let r := fun j => Shift.rho (edge j p) f (1/j) (fun x => linePilot (k n) X x - f x) X
  have h3 : |r m| ≤ decay n * (∑ i, Z i ⟨n,X⟩) + fac c n m := by
    have aux (a b : ℝ) : |a| ≤ |a-b| + |b| := by simpa using abs_add_le (a-b) b
    exact (aux _ _).trans (add_le_add h1 h2)
  have h4 := hd m hm R _ hr hd'
  dsimp only at h4 ⊢
  rw [show residual (fun x => linePilot (k n) X x - f x) (1/m) (edge m p) X -
        sig v d (gap4 c n)/(6 * bestCount (LineSpline.pr v) n ^ 2) =
        Moving.exc (fun j => edge j p) f v d c (fun x => linePilot (k n) X x - f x) r n m by
      unfold Moving.exc Moving.crossAt r Shift.rho residual Shift.dev; ring]
  apply (Moving.exc_residual D E O.pos O.le hm0 O.Mpos r).trans
  have hf : 0 ≤ fac c n m := by unfold fac; positivity
  unfold unitRate at *
  linarith only [h3,h4,hw m hm (edge m p),hb' m hm,hf,mul_le_mul_of_nonneg_left hu hdec]

/-- One envelope covers all ten pilots, including the component witnessing
the empirical ordering of any two candidates. -/
theorem frozen_cost (D : LineSpline.Dens univ f v C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop,
      ∀ᵐ X ∂sampleLaw f n, ∀ a ∈ lineMultipliers, ∃ t : ℝ, ∀ m ∈ menu n, ∀ p,
      |errorAt f a X m p - t| ≤
        A * unitRate n + decay n * (2 * gap (LineSpline.pr v) n m + Y ⟨n,X⟩) := by
  classical
  have single (a : ℝ) (ha : a ∈ lineMultipliers) :
      ∃ A : ℝ, 0 ≤ A ∧ ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop,
        ∀ᵐ X ∂sampleLaw f n, ∃ t : ℝ, ∀ m ∈ menu n, ∀ p,
        |errorAt f a X m p - t| ≤
          A * unitRate n + decay n * (2 * gap (LineSpline.pr v) n m + Y ⟨n,X⟩) := by
    obtain ⟨c,hc,h⟩ := lineKernels_valid domain a ha
    apply one_cost (k := lineKernels domain a) D hc
    intro n hn
    have hk := ker_cut (Or.inl ⟨rfl,rfl⟩ : Pair univ univ)
      (by unfold gap4; positivity) (h n hn)
    rwa [show cut univ (lineKernels domain a n) = lineKernels domain a n by
      ext x y; simp [cut]] at hk
  choose! A hA Y hy h using single
  refine ⟨_,Finset.sum_nonneg hA,_,sum_remainders lineMultipliers Y hy,?_⟩
  filter_upwards [(eventually_all_finset lineMultipliers).mpr h] with n hn
  filter_upwards [(eventually_all_finset lineMultipliers).mpr hn] with X hx a ha
  obtain ⟨t,ht⟩ := hx a ha
  refine ⟨t,fun m hm p => (ht m hm p).trans ?_⟩
  have : 0 ≤ unitRate n := by unfold unitRate; positivity
  have : 0 ≤ decay n := by unfold decay; positivity
  gcongr
  · exact Finset.single_le_sum hA ha
  · exact Finset.single_le_sum (f := fun i => Y i ⟨n,X⟩) (fun i hi => (hy i hi).1 _) ha

end OracleCount.RegularSecond.Aggregate.Phases.Excess
