module

public import RegularSecond.Aggregate.PhaseAttainment

/-! # Polynomial control of the two local pilot comparisons -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineSpline
open Spline (Ord)

variable {f v f' : ℝ → ℝ} {C c : ℝ}

/-- The paper's rₙ on the central part of the search menu. -/
def spreadRadius (f f' : ℝ → ℝ) (n : ℕ) : ℝ :=
  sSup (insert 0 {y | ∃ m ∈ menu n, ∃ p : Fin 8,
    |(m:ℝ) - lineCount f' n| ≤ lineCount f' n / 2 ∧
    y = Shift.spread (edge m p) f (1/m)})

theorem radius_le (D : LineSpline.Dens univ f v C) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ spreadRadius f f' n ∧
      ∀ m ∈ menu n, ∀ p, |(m:ℝ) - lineCount f' n| ≤ lineCount f' n / 2 →
        Shift.spread (edge m p) f (1/m) ≤ spreadRadius f f' n := by
  filter_upwards [menu_pos] with n hp
  unfold spreadRadius
  have hb : BddAbove (insert 0 {y | ∃ m ∈ menu n, ∃ p : Fin 8,
      |(m:ℝ) - lineCount f' n| ≤ lineCount f' n / 2 ∧
      y = Shift.spread (edge m p) f (1/m)}) := by
    refine ⟨2,?_⟩
    rintro _ (rfl | ⟨m,hm,p,_,rfl⟩)
    · norm_num
    · have := hp m hm
      exact Shift.spread_le _ D (by positivity)
  exact ⟨le_csSup hb (.inl rfl),fun m hm p h => le_csSup hb (.inr ⟨m,hm,p,h,rfl⟩)⟩

def scoreBound (f f' : ℝ → ℝ) (n : ℕ) (L : ℝ) :=
  2 * (n:ℝ)^(-(5/6+1/200):ℝ) + L * (n:ℝ)^(-(5/6):ℝ) * spreadRadius f f' n

namespace Moving

/-- Even at an exceptional count the uniform wave bound costs only a
constant times the fluctuation scale, absorbed by the logarithm in γ. -/
theorem exc_coarse (D : LineSpline.Dens univ f v C) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (b : ℕ → ℝ) g d r, Fine b f v c 1 n g d r →
      ∀ m ∈ window (LineSpline.pr v) (1/20) n,
        2 * |exc b f v d c (fun x => g x - f x) r n m| ≤ 1/100 * lineScale f v n := by
  have hA := D.energy_pos
  set a := (slopeEnergy (LineSpline.pr v) / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  obtain ⟨Kr,h1⟩ := rest_ord (c := c) D
  obtain ⟨Ks,h3⟩ := sg_ord (c := c) D
  set k := 2 * a⁻¹
  obtain ⟨Kw,hw⟩ := wave_ord (c := c) D k (p := 1/3) le_rfl
  let Kf := 7 * k * c⁻¹ ^ 2
  let L := 2 * (Kr * k ^ 2) + 2 * (Kw * k ^ 2) +
    Ks * (a ^ (4/5 : ℝ) * (k * a⁻¹ ^ 2 + k ^ 2 * a⁻¹)) + 2 * 2
  filter_upwards [nums D hc, window_near hA (by norm_num : (1/20:ℝ) < 1/4),
    line_small D (2 * (L + 4*Kf) * (√a)⁻¹) (by norm_num : (0:ℝ) < 1/100)]
    with n O h4 h5 b g d r F m hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  obtain ⟨hmm,hmi⟩ := O.close m (h4 m hm)
  obtain ⟨hm0,hmi1⟩ := O.menu m hmm
  have hd : Ord n |(m:ℝ) - bestCount (LineSpline.pr v) n| (a ^ (4/5 : ℝ)) (4 / 15) := by
    refine ⟨abs_nonneg _, (mem_window.mp hm).trans_eq ?_⟩
    rw [bestCount_eq hA, mul_rpow ha.le (by positivity), ← rpow_mul hn.le]; norm_num
  have b4 : Ord n (2 * (n:ℝ) ^ (-(5/6 + 1/100) : ℝ)) 2 (-(5/6)) :=
    ⟨by positivity,mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)⟩
  have h8 := exc_ord D O F hmm (h1 O hmi1 F.nrm_ord) (hw O hmm hmi (b m))
    (h3 O F.nrm_ord) hd hmi le_rfl b4 (a := a⁻¹) rfl
    (by norm_num) (by norm_num) (by norm_num)
  have h9 := F.rand m hmm
  have o := fac_ord O hmi
  rw [show (-(1 / 3) - 1 / 2 : ℝ) = -(5 / 6) by norm_num] at o
  have hb := mul_le_mul o.2 (Shift.spread_le (b m) D (by positivity : 0 < 1/(m:ℝ)))
    (Shift.spread_nonneg _ _ _) (o.1.trans o.2)
  have hl : 2 * (L + 4*Kf) * (n:ℝ)^(-(5/6):ℝ) ≤ 1/100 * lineScale f v n := by
    rw [Spline.five_sixths hA O.one,← mul_assoc]
    exact h5
  unfold L Kf k at hl
  linarith only [h8,h9,hb,hl]

end Moving

private def centeredWindow (f v f' : ℝ → ℝ) (C a L : ℝ) (n : ℕ) (X : Fin n → ℝ) :=
  ∃ t : ℝ, ∀ m ∈ menu n, m ∈ window (LineSpline.pr v) (1/100) n → ∀ p : Fin 8,
    2 * |errorAt f a X m p - t| ≤ 1/100 * lineScale f v n ∧
    (¬ exceptional v C n m → 2 * |errorAt f a X m p - t| ≤ scoreBound f f' n L)

private theorem centered_rate (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f')
    (a : ℝ) (ha : a ∈ lineMultipliers) :
    ∃ L > (0:ℝ), PolyLikely f (centeredWindow f v f' C a L) := by
  obtain ⟨hc,h⟩ := lineKernels_spacing domain a ha
  have K : ∀ n, 0 < n → Ker univ (gap4 a⁻¹ n) (lineKernels domain a n) := by
    intro n hn
    have hk := ker_cut (Or.inl ⟨rfl,rfl⟩ : Pair univ univ)
      (by unfold gap4; positivity) (h n hn)
    rwa [show cut univ (lineKernels domain a n) = lineKernels domain a n by
      ext x y; simp [cut]] at hk
  choose L hL hu using fun p : Fin 8 =>
    Moving.exc_rate (fun m => edge m p) D hc (τ := 1) ⟨zero_le_one,le_rfl⟩ (thr C a⁻¹)
  refine ⟨∑ p, L p,Finset.sum_pos (fun p _ => hL p) Finset.univ_nonempty,?_⟩
  apply (split_rate D hc K).mono
  filter_upwards [Moving.exc_coarse D hc,eventually_all.mpr hu,radius_le (f' := f') D,
    window_near D.energy_pos (by norm_num : (1/20:ℝ) < 1/4),
    (tendsto_bestCount D.energy_pos).eventually_ge_atTop 1] with n hco hfi hr hw hM X hx
  obtain ⟨t,ht⟩ := hx
  refine ⟨t,fun m hm hwin p => ?_⟩
  have hwide : m ∈ window (LineSpline.pr v) (1/20) n :=
    mem_window.mpr ((mem_window.mp hwin).trans (rpow_le_rpow_of_exponent_le hM (by norm_num)))
  obtain ⟨d,r,F,hF⟩ := ht p
  unfold errorAt Origins.errorAt
  rw [hF m hm]
  refine ⟨hco _ _ _ _ F m hwide, fun hgood => ?_⟩
  have he := hfi p _ _ _ F m hwide (not_lt.mp fun hbad =>
    hgood ⟨a,ha,p,(Moving.mem_bad _).mpr ⟨hwide,hbad⟩⟩)
  have hcl := hw m hwide
  rw [CloseTo,pr_count,LineSpline.count_congr hv] at hcl
  rw [one_mul] at he
  refine he.trans ?_
  unfold scoreBound
  have hpos := Shift.spread_nonneg (edge m p) f (1/m)
  have hsum : L p ≤ ∑ q, L q :=
    Finset.single_le_sum (fun i _ => (hL i).le) (Finset.mem_univ p)
  have hrad := hr.2 m hm p hcl
  have hnonneg := (hL p).trans_le hsum
  gcongr

private theorem diff_center {x y t u : ℝ} (hx : 2 * |x-t| ≤ u) (hy : 2 * |y-t| ≤ u) :
    x-y ≤ u := by linarith only [hx,hy,le_abs_self (x-t),neg_le_abs (y-t)]

/-- Simultaneous coarse and fine error bounds for all frozen pilots. -/
theorem window_error_rate (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f') :
    ∃ L > (0:ℝ), PolyLikely f fun n X =>
      windowError f v (fun _ => True) (1/100 * lineScale f v n) X ∧
      windowError f v (fun m => ¬ exceptional v C n m) (scoreBound f f' n L) X := by
  classical
  choose! L hL hu using centered_rate D hv
  refine ⟨∑ a ∈ lineMultipliers, L a,Finset.sum_pos hL lineMultipliers_nonempty,?_⟩
  apply (poly_finset lineMultipliers (fun a => centeredWindow f v f' C a (L a)) hu).mono
  filter_upwards [radius_le (f' := f') D] with n hr X h
  constructor
  · intro j hj jw _ q m hm mw _ p a ha
    obtain ⟨t,ht⟩ := h a ha
    exact diff_center (ht j hj jw q).1 (ht m hm mw p).1
  · intro j hj jw jg q m hm mw mg p a ha
    obtain ⟨t,ht⟩ := h a ha
    refine (diff_center ((ht j hj jw q).2 jg) ((ht m hm mw p).2 mg)).trans ?_
    unfold scoreBound
    have := hr.1
    gcongr
    exact Finset.single_le_sum (fun i hi => (hL i hi).le) ha

/-- Polynomial failure at the spread-dependent fine tolerance under (S). -/
theorem pilot_polynomial (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    ∃ L > (0:ℝ), PolyLikely f fun n X => accurate f (scoreBound f f' n L) X := by
  obtain ⟨v,C,D,hv⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at D
  obtain ⟨L,hL,hw⟩ := window_error_rate D hv
  have ha : PolyLikely f fun _ X => menuAttainment f f' X :=
    poly_of_power (by norm_num : (0:ℝ) < 1/400) (attainment_rate hf)
  refine ⟨L,hL,?_⟩
  apply ((ha.and (local_comparison hf hs D hv)).and hw).mono
  exact .of_forall fun n X h => h.1.2 h.1.1.1 h.2.1 _ h.2.2

end OracleCount.RegularSecond.Aggregate.Phases
