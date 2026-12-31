import FixedLink.Target
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-! # For likelihood every height of a best partition is positive

If the density is zero on a bin of a best partition, it is zero at the ends of the bin. By the H¹
bound the mass that lies within h outside is O(h^(3/2)). So the bin can be made longer by h at a
cost of order h^(3/2) log(1/h), and this gains order h in the next bin. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.FactorFour.FixedLink
open GeneralPilot
variable {k : ℕ} {f g : ℝ → ℝ} {t : Fin (k+1) → ℝ}

/-- The function x log x of the likelihood score. -/
def ent (x : ℝ) : ℝ := x * Real.log x

theorem ent_convex : StrictConvexOn ℝ (Ici 0) ent := Real.strictConvexOn_mul_log

/-- The tangent of x log x at a. -/
theorem ent_tangent {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) : y * Real.log a + y - a ≤ ent y := by
  unfold ent
  rcases hy.eq_or_lt with rfl | hy
  · simp [ha.le]
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hy)
  rw [Real.log_div ha.ne' hy.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hy.le
  have e : y * (a/y - 1) = a - y := by field_simp
  rw [e] at h2
  linarith

/-- A function in H¹ is Hölder continuous with exponent 1/2. -/
theorem holder (hD : Dens f g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
    |f y - f x| ≤ C * √(y - x) := by
  let E := ∫ z in (0:ℝ)..1, g z^2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  refine ⟨1 + E, by positivity, fun x hx y hy hxy => ?_⟩
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hs : 0 < √(y-x) := Real.sqrt_pos.2 (sub_pos.2 hlt)
  have hs2 : √(y-x)^2 = y - x := Real.sq_sqrt (sub_pos.2 hlt).le
  rw [hD.ftc]
  have hi : IntervalIntegrable (fun z => 1/√(y-x) + √(y-x) * g z^2) volume x y :=
    intervalIntegrable_const.add ((hD.sq x y).const_mul _)
  have h1 : |∫ z in x..y, g z| ≤ ∫ z in x..y, (1/√(y-x) + √(y-x) * g z^2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans
      (intervalIntegral.integral_mono_on hxy (hD.int x y).abs hi fun z _ => ?_)
    have h2 : 0 ≤ (1/√(y-x)) * ((√(y-x) * |g z| - 1)^2 + √(y-x) * |g z|) := by positivity
    have e : (1/√(y-x)) * ((√(y-x) * |g z| - 1)^2 + √(y-x) * |g z|) =
        1/√(y-x) + √(y-x) * g z^2 - |g z| := by
      rw [← sq_abs (g z)]; field_simp; ring
    rw [e] at h2; linarith
  have h3 : ∫ z in x..y, g z^2 ≤ E := by
    have a := intervalIntegral.integral_add_adjacent_intervals (hD.sq 0 x) (hD.sq x y)
    have c := intervalIntegral.integral_add_adjacent_intervals (hD.sq 0 y) (hD.sq y 1)
    have p1 : 0 ≤ ∫ z in (0:ℝ)..x, g z^2 :=
      intervalIntegral.integral_nonneg_of_forall hx.1 fun _ => sq_nonneg _
    have p2 : 0 ≤ ∫ z in y..1, g z^2 :=
      intervalIntegral.integral_nonneg_of_forall hy.2 fun _ => sq_nonneg _
    change _ ≤ ∫ z in (0:ℝ)..1, g z^2
    linarith
  refine h1.trans ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hD.sq x y).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  have h4 := mul_le_mul_of_nonneg_left h3 hs.le
  have e : (y-x) * (1/√(y-x)) = √(y-x) := by
    rw [mul_one_div, div_eq_iff hs.ne', ← sq, hs2]
  rw [e]; linarith

/-- **Making an empty bin longer gains.** The empty bin has width W, the next bin width R and
height b. The mass m within h is at most C h^(3/2). -/
theorem empty_gain {W R C b δ : ℝ} (hW : 0 ≤ W) (hR : 0 < R) (hb : 0 < b) (hδ : 0 < δ)
    {m : ℝ → ℝ} (h0 : ∀ h ∈ Ioo 0 δ, 0 ≤ m h) (h1 : ∀ h ∈ Ioo 0 δ, m h ≤ C * (h * √h))
    (h2 : ∀ h ∈ Ioo 0 δ, m h ≤ R*b) :
    ∃ h ∈ Ioo 0 δ, h < R ∧
      R * ent b < (W+h) * ent (m h/(W+h)) + (R-h) * ent ((R*b - m h)/(R-h)) := by
  have hl : Tendsto (fun h : ℝ => b - (W+h)*h - C*(√h*|Real.log b| + 2*|Real.log h * h^(1/2:ℝ)|))
      (𝓝[>] 0) (𝓝 b) := by
    have a1 : Tendsto (fun h : ℝ => (W+h)*h) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun h : ℝ => (W+h)*h := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have a2 : Tendsto (fun h : ℝ => √h*|Real.log b|) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun h : ℝ => √h*|Real.log b| := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have a3 := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1/2) (by norm_num)).abs.const_mul 2
    have a4 := ((tendsto_const_nhds (x := b)).sub a1).sub ((a2.add a3).const_mul C)
    simpa using a4
  obtain ⟨h, hh, hhδ, hhR⟩ := ((hl.eventually (lt_mem_nhds hb)).and
    ((Ioo_mem_nhdsGT hδ : Ioo 0 δ ∈ 𝓝[>] (0:ℝ)) |> fun h => (eventually_mem_set.2 h).and
      (eventually_mem_set.2 (Ioo_mem_nhdsGT hR)))).exists
  refine ⟨h, hhδ, hhR.2, ?_⟩
  have hp : 0 < h := hhδ.1
  have hw1 : 0 < W + h := by linarith
  have hw2 : 0 < R - h := sub_pos.2 hhR.2
  have m0 := h0 h hhδ
  have m1 := h1 h hhδ
  have m2 := h2 h hhδ
  have g1 := mul_le_mul_of_nonneg_left (ent_tangent (sq_pos_of_pos hp) (div_nonneg m0 hw1.le)) hw1.le
  have g2 := mul_le_mul_of_nonneg_left (ent_tangent hb (div_nonneg (sub_nonneg.2 m2) hw2.le)) hw2.le
  have e1 : (W+h) * (m h/(W+h) * Real.log (h^2) + m h/(W+h) - h^2) =
      m h * (2 * Real.log h) + m h - (W+h)*h^2 := by
    rw [Real.log_pow]; push_cast; field_simp
  have e2 : (R-h) * ((R*b - m h)/(R-h) * Real.log b + (R*b - m h)/(R-h) - b) =
      (R*b - m h) * Real.log b + (R*b - m h) - (R-h)*b := by field_simp
  rw [e1] at g1
  rw [e2] at g2
  have h3 : m h * (Real.log b - 2*Real.log h) ≤ C*(h*√h) * (|Real.log b| + 2*|Real.log h|) := by
    have a := le_abs_self (Real.log b)
    have c := neg_abs_le (Real.log h)
    exact (mul_le_mul_of_nonneg_left (by linarith) m0).trans
      (mul_le_mul_of_nonneg_right m1 (by positivity))
  have h4 := mul_pos hp hh
  have e3 : h * (b - (W+h)*h - C*(√h*|Real.log b| + 2*|Real.log h * h^(1/2:ℝ)|)) =
      h*b - (W+h)*h^2 - C*(h*√h) * (|Real.log b| + 2*|Real.log h|) := by
    rw [abs_mul, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg h)]; ring
  rw [e3] at h4
  unfold ent at *
  linarith

theorem small_mass (h : H1Density f) {C : ℝ}
    (hC : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → |ext f y - ext f x| ≤ C * √(y - x))
    (hC0 : 0 ≤ C) {a b s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hs : s = a ∨ s = b)
    (h0 : ext f s = 0) : prim (ext f) b - prim (ext f) a ≤ C * ((b-a) * √(b-a)) := by
  rw [prim_sub h.dens.cont]
  have h1 : ∫ x in a..b, ext f x ≤ ∫ _ in a..b, C * √(b-a) := by
    refine intervalIntegral.integral_mono_on hab (h.dens.cont.intervalIntegrable _ _)
      intervalIntegrable_const fun x hx => ?_
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨ha.trans hx.1, hx.2.trans hb⟩
    rcases hs with rfl | rfl
    · have := (abs_le.1 (hC s ⟨ha, hab.trans hb⟩ x hx' hx.1)).2
      rw [h0, sub_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hx.2])) hC0)
    · have := (abs_le.1 (hC x hx' s ⟨ha.trans hab, hb⟩ hx.2)).1
      rw [h0] at this
      have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show s - x ≤ s - a by linarith [hx.1])) hC0
      linarith
  refine h1.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

theorem zero_bin (h : H1Density f) {l r : ℝ} (hlr : l < r) (h0 : avg f l r = 0) :
    ext f l = 0 ∧ ext f r = 0 := by
  have hz : ∫ x in l..r, ext f x = 0 := by
    rw [← prim_sub h.dens.cont]
    have := (div_eq_zero_iff.1 h0).resolve_right (sub_pos.2 hlr).ne'
    exact this
  by_contra hne
  have hp : 0 < ∫ x in l..r, ext f x := by
    refine intervalIntegral.integral_pos hlr h.dens.cont.continuousOn (fun x _ => h.dens.nonneg x) ?_
    by_cases h1 : ext f l = 0
    · exact ⟨r, right_mem_Icc.2 hlr.le, (h.dens.nonneg r).lt_of_ne fun h2 => hne ⟨h1, h2.symm⟩⟩
    · exact ⟨l, left_mem_Icc.2 hlr.le, (h.dens.nonneg l).lt_of_ne (Ne.symm h1)⟩
  exact hp.ne' hz

/-- A bin of height zero next to a bin of positive height is not best for likelihood. -/
theorem Target.not_zero (hT : Target ent f t) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {i i' : Fin k} (hi : i'.castSucc = i.succ) :
    0 < height f t i ∧ 0 < height f t i' := by
  have hw := hT.wide ent_convex h hne i
  have hw' := hT.wide ent_convex h hne i'
  have hd := hT.differ ent_convex h hne hi
  rw [hT.height_avg h, hT.height_avg h, hi] at hd ⊢
  rw [hi] at hw'
  have hl := (mem01 le_rfl hT.mem i.castSucc).1
  have hr := (mem01 le_rfl hT.mem i'.succ).2
  have hm := fun y hy => hT.local_max h hi (x := y) hy
  generalize t i.castSucc = l at *
  generalize t i.succ = s at *
  generalize t i'.succ = r at *
  obtain ⟨C, hC0, hC⟩ := holder h.dens
  have hmon := h.dens.mono
  have em (a b : ℝ) (hab : a < b) : prim (ext f) b - prim (ext f) a = (b-a) * avg f a b := by
    have := (sub_pos.2 hab).ne'
    unfold avg; field_simp
  constructor
  · refine (avg_nonneg h hw.le).lt_of_ne fun h0 => ?_
    have hb : 0 < avg f s r := (avg_nonneg h hw'.le).lt_of_ne fun h1 => hd (h0.symm.trans h1)
    have hs := (zero_bin h hw h0.symm).2
    have hz : prim (ext f) s = prim (ext f) l := by have := em l s hw; rw [← h0] at this; linarith
    obtain ⟨x, hx, hxR, hlt⟩ := empty_gain (W := s-l) (R := r-s) (C := C) (δ := r-s)
      (sub_pos.2 hw).le (sub_pos.2 hw') hb (sub_pos.2 hw')
      (m := fun x => prim (ext f) (s+x) - prim (ext f) s)
      (fun x hx => sub_nonneg.2 (hmon (by linarith [hx.1])))
      (fun x hx => by
        have := small_mass h hC hC0 (a := s) (b := s+x) (by linarith) (by linarith [hx.1])
          (by linarith [hx.2]) (Or.inl rfl) hs
        rwa [add_sub_cancel_left] at this)
      (fun x hx => by
        rw [← em s r hw']
        exact sub_le_sub_right (hmon (by linarith [hx.2])) _)
    have h3 := hm (s+x) ⟨by linarith [hx.1], by linarith⟩
    refine absurd h3 (not_le.2 ?_)
    have e1 : cell ent f l s = 0 := by
      change (s-l) * ent (avg f l s) = 0
      rw [← h0]; simp [ent]
    have e2 : cell ent f l (s+x) = (s-l+x) * ent ((prim (ext f) (s+x) - prim (ext f) s)/(s-l+x)) := by
      unfold cell; rw [hz, show s + x - l = s - l + x by ring]
    have e3 : cell ent f (s+x) r = (r-s-x) * ent (((r-s) * avg f s r -
        (prim (ext f) (s+x) - prim (ext f) s))/(r-s-x)) := by
      rw [← em s r hw', cell]
      rw [show r - (s+x) = r - s - x by ring]; congr 3; ring
    rw [e1, zero_add, e2, e3]
    exact hlt
  · refine (avg_nonneg h hw'.le).lt_of_ne fun h0 => ?_
    have hb : 0 < avg f l s := (avg_nonneg h hw.le).lt_of_ne fun h1 => hd (h1.symm.trans h0)
    have hs := (zero_bin h hw' h0.symm).1
    have hz : prim (ext f) r = prim (ext f) s := by have := em s r hw'; rw [← h0] at this; linarith
    obtain ⟨x, hx, hxR, hlt⟩ := empty_gain (W := r-s) (R := s-l) (C := C) (δ := s-l)
      (sub_pos.2 hw').le (sub_pos.2 hw) hb (sub_pos.2 hw)
      (m := fun x => prim (ext f) s - prim (ext f) (s-x))
      (fun x hx => sub_nonneg.2 (hmon (by linarith [hx.1])))
      (fun x hx => by
        have := small_mass h hC hC0 (a := s-x) (b := s) (by linarith [hx.2]) (by linarith [hx.1])
          (by linarith) (Or.inr rfl) hs
        rwa [sub_sub_cancel] at this)
      (fun x hx => by
        rw [← em l s hw]
        exact sub_le_sub_left (hmon (by linarith [hx.2])) _)
    have h3 := hm (s-x) ⟨by linarith, by linarith [hx.1]⟩
    refine absurd h3 (not_le.2 ?_)
    have e1 : cell ent f s r = 0 := by
      change (r-s) * ent (avg f s r) = 0
      rw [← h0]; simp [ent]
    have e2 : cell ent f (s-x) r = (r-s+x) * ent ((prim (ext f) s - prim (ext f) (s-x))/(r-s+x)) := by
      unfold cell; rw [hz, show r - (s-x) = r - s + x by ring]
    have e3 : cell ent f l (s-x) = (s-l-x) * ent (((s-l) * avg f l s -
        (prim (ext f) s - prim (ext f) (s-x)))/(s-l-x)) := by
      rw [← em l s hw, cell]
      rw [show s - x - l = s - l - x by ring]; congr 3; ring
    rw [e1, add_zero, e2, e3, add_comm (_ * ent _)]
    exact hlt

end OracleCount.FactorFour.FixedLink
