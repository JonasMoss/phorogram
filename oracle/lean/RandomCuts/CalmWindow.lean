import RandomCuts.Limit
import Mathlib.Tactic

/-! # The movement of the path in a window

`move W x s` is the largest movement of the path in a window of length 4s around x, and
J(a,c) adds up move²/s³ over the points x of (a,c) and the lengths s from 1/2 to c - a. When a bin is cut,
the sum over the two parts is smaller by at least a share of O²/(c-a), where O is the movement on (a,c). The
mean of J(0,l) is at most a constant times l. The bins do not occur here, so nothing is said about how
they were chosen. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener osc)
open Penalised.Extreme.Fast (WienerClock.look WienerClock.law)

/-- The left end of the window. -/
def foot (x s : ℝ) : ℝ := max (x-2*s) 0

/-- The movement in the window, from its left end. The supremum runs over the rationals. -/
def move (W : Path) (x s : ℝ) : ℝ≥0∞ := ⨆ q : ℚ, ENNReal.ofReal |W (foot x s + 4*s*max (min (q:ℝ) 1) 0) - W (foot x s)|

theorem move_meas : Measurable fun p : Path × ℝ × ℝ => move p.1 p.2.1 p.2.2 := by
  refine Measurable.iSup fun q => ?_
  have b : Measurable fun p : Path × ℝ × ℝ => foot p.2.1 p.2.2 := by unfold foot; fun_prop
  have b2 : Measurable fun p : Path × ℝ × ℝ => foot p.2.1 p.2.2 + 4*p.2.2*max (min (q:ℝ) 1) 0 := by fun_prop
  have h1 : Measurable fun p : Path × ℝ × ℝ => p.1 (foot p.2.1 p.2.2 + 4*p.2.2*max (min (q:ℝ) 1) 0) :=
    BrownianRange.eval_joint.comp (b2.prodMk measurable_fst)
  have h2 : Measurable fun p : Path × ℝ × ℝ => p.1 (foot p.2.1 p.2.2) := BrownianRange.eval_joint.comp (b.prodMk measurable_fst)
  exact (continuous_abs.measurable.comp (h1.sub h2)).ennreal_ofReal

variable {W : Path} {x s t a c O β : ℝ}

theorem move_ge (hs : 0 < s) (h1 : foot x s ≤ t) (h2 : t ≤ foot x s + 4*s) : ENNReal.ofReal |W t - W (foot x s)| ≤ move W x s := by
  have key : ∀ q : ℝ, ENNReal.ofReal |W (foot x s + 4*s*max (min q 1) 0) - W (foot x s)| ≤ move W x s := by
    have cl : IsClosed {q : ℝ | ENNReal.ofReal |W (foot x s + 4*s*max (min q 1) 0) - W (foot x s)| ≤ move W x s} := by
      refine isClosed_le (ENNReal.continuous_ofReal.comp ?_) continuous_const
      have : Continuous fun q : ℝ => W (foot x s + 4*s*max (min q 1) 0) := W.continuous.comp (by fun_prop)
      fun_prop
    intro q
    have := closure_minimal (s := range ((↑) : ℚ → ℝ)) (by
      rintro _ ⟨q, rfl⟩
      exact le_iSup (fun q : ℚ => ENNReal.ofReal |W (foot x s + 4*s*max (min (q:ℝ) 1) 0) - W (foot x s)|) q) cl
    exact this (Rat.denseRange_cast q)
  have := key ((t - foot x s)/(4*s))
  have e1 : (t - foot x s)/(4*s) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have e0 : 0 ≤ (t - foot x s)/(4*s) := div_nonneg (by linarith) (by positivity)
  rw [min_eq_left e1, max_eq_left e0, mul_div_cancel₀ _ (by positivity), add_sub_cancel] at this
  exact this

/-- The window around a point of a bin covers the bin. -/
theorem move_bin (ha : 0 ≤ a) (hx : x ∈ Ioc a c) (hs : 0 < s) (hr : c-a ≤ 2*s) (hO : ∃ u ∈ Icc a c, ∃ v ∈ Icc a c, O = |W u - W v|) :
    ENNReal.ofReal (O/2) ≤ move W x s := by
  obtain ⟨u, hu, v, hv, rfl⟩ := hO
  have b1 : foot x s ≤ a := max_le (by linarith [hx.2]) ha
  have b2 : c ≤ foot x s + 4*s := by have := le_max_left (x-2*s) 0; unfold foot; linarith [hx.1]
  have m1 := move_ge (W := W) hs (b1.trans hu.1) (hu.2.trans b2)
  have m2 := move_ge (W := W) hs (b1.trans hv.1) (hv.2.trans b2)
  set y := W (foot x s)
  have tri : |W u - W v| ≤ |W u - y| + |W v - y| := by
    have := abs_sub_le (W u) y (W v); rwa [abs_sub_comm y] at this
  rcases le_total |W u - y| |W v - y| with h | h
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans m2
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans m1

/-- The charge of a point at a length. -/
def rate (W : Path) (x s : ℝ) : ℝ≥0∞ := move W x s^2 * ENNReal.ofReal (1/s^3)

theorem rate_meas : Measurable fun p : Path × ℝ × ℝ => rate p.1 p.2.1 p.2.2 := by
  have : Measurable fun p : Path × ℝ × ℝ => ENNReal.ofReal (1/p.2.2^3) := by fun_prop
  exact (move_meas.pow_const 2).mul this

/-- All charges on (a,c) for lengths up to r. -/
def upTo (W : Path) (a c r : ℝ) : ℝ≥0∞ := ∫⁻ x in Ioc a c, ∫⁻ s in Ioc (1/2) r, rate W x s

theorem upTo_mono {r r' : ℝ} (h : r ≤ r') : upTo W a c r ≤ upTo W a c r' :=
  lintegral_mono fun _ => lintegral_mono_set (Ioc_subset_Ioc_right h)

theorem upTo_split {u r : ℝ} (h1 : a ≤ u) (h2 : u ≤ c) : upTo W a u r + upTo W u c r = upTo W a c r := by
  unfold upTo
  rw [← Ioc_union_Ioc_eq_Ioc h1 h2, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- **What a round uses up.** -/
theorem upTo_drop (ha : 0 ≤ a) (hr : 1 ≤ c-a) (hβ : 0 < β) (hβ' : β ≤ 1/4) (hO : ∃ u ∈ Icc a c, ∃ v ∈ Icc a c, O = |W u - W v|) :
    ENNReal.ofReal (β/8*(O^2/(c-a))) + upTo W a c ((1-β/2)*(c-a)) ≤ upTo W a c (c-a) := by
  set r := c-a
  have r0 : 0 < r := by linarith
  have O0 : 0 ≤ O := by obtain ⟨u, _, v, _, rfl⟩ := hO; exact abs_nonneg _
  have low : 1/2 ≤ (1-β/2)*r := by nlinarith
  have up : (1-β/2)*r ≤ r := by nlinarith
  have inner : ∀ x ∈ Ioc a c, ENNReal.ofReal (β/8*(O^2/r)/r) + ∫⁻ s in Ioc (1/2) ((1-β/2)*r), rate W x s ≤
      ∫⁻ s in Ioc (1/2) r, rate W x s := by
    intro x hx
    rw [← Ioc_union_Ioc_eq_Ioc low up, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), add_comm]
    refine add_le_add_right ?_ _
    have pt : ∀ s ∈ Ioc ((1-β/2)*r) r, ENNReal.ofReal ((O/2)^2*(1/r^3)) ≤ rate W x s := by
      intro s hs
      have s0 : 0 < s := by nlinarith [hs.1]
      have m := move_bin (W := W) ha hx s0 (by change r ≤ _; nlinarith [hs.1]) hO
      rw [rate, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le m 2) (ENNReal.ofReal_le_ofReal
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ s0.le hs.2 3)))
    calc ENNReal.ofReal (β/8*(O^2/r)/r) = ∫⁻ _ in Ioc ((1-β/2)*r) r, ENNReal.ofReal ((O/2)^2*(1/r^3)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp; ring
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioc pt
  calc _ = ∫⁻ x in Ioc a c, (ENNReal.ofReal (β/8*(O^2/r)/r) + ∫⁻ s in Ioc (1/2) ((1-β/2)*r), rate W x s) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity), upTo]
        congr 2; change _ = _*r; field_simp
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc inner

theorem move_le (hs : 0 < s) : move W x s ≤ ENNReal.ofReal (√(4*s)*osc (WienerClock.look (foot x s) (4*s) W)) := by
  refine iSup_le fun q => ENNReal.ofReal_le_ofReal ?_
  set V := WienerClock.look (foot x s) (4*s) W
  set p := max (min (q:ℝ) 1) 0
  have hp : p ∈ Icc (0:ℝ) 1 := ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  have r := Real.sqrt_pos.2 (show 0 < 4*s by positivity)
  have bdd : BddAbove (range fun x : Icc (0:ℝ) 1 => |V x - V 0|) := by
    have : Continuous fun x : Icc (0:ℝ) 1 => |V x - V 0| := by fun_prop
    exact isCompact_range this |>.bddAbove
  have h := le_ciSup bdd ⟨p, hp⟩
  have e : V p - V 0 = (W (foot x s + 4*s*p) - W (foot x s))/√(4*s) := by
    simp [V, WienerClock.look, max_eq_left hp.1]
  simp only at h
  rw [e, abs_div, abs_of_pos r, div_le_iff₀ r] at h
  exact h.trans_eq (mul_comm _ _)

/-- The mean square of the largest movement on [0,1]. -/
def wave : ℝ := ∫ W, osc W^2 ∂wiener

theorem wave_nonneg : 0 ≤ wave := integral_nonneg fun _ => sq_nonneg _

theorem rate_mean (hs : 0 < s) : ∫⁻ W, rate W x s ∂wiener ≤ ENNReal.ofReal (4*wave*(s^(-2:ℝ))) := by
  have b0 : 0 ≤ foot x s := le_max_right _ _
  have mp := WienerClock.law b0 (show 0 < 4*s by positivity)
  have i := Penalised.Local.sq_integrable
  have i2 : Integrable (fun W => osc (WienerClock.look (foot x s) (4*s) W)^2) wiener := mp.integrable_comp_of_integrable i
  have e := Penalised.Extreme.Fast.WienerClock.avg mp i
  calc _ ≤ ∫⁻ W, ENNReal.ofReal (4*(s^(-2:ℝ))*osc (WienerClock.look (foot x s) (4*s) W)^2) ∂wiener := by
        refine lintegral_mono fun W => ?_
        have o0 : 0 ≤ osc (WienerClock.look (foot x s) (4*s) W) := Real.iSup_nonneg fun _ => abs_nonneg _
        refine (mul_le_mul_left (pow_le_pow_left₀ zero_le (move_le hs) 2) _).trans_eq ?_
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        congr 1
        rw [Real.rpow_neg hs.le, show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast]
        field_simp
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (i2.const_mul _) (ae_of_all _ fun W => by positivity), integral_const_mul]
        congr 1
        have : ∫ W, osc (WienerClock.look (foot x s) (4*s) W)^2 ∂wiener = wave := e
        rw [this]; ring

theorem rate_meas' : Measurable fun q : (Path × ℝ) × ℝ => rate q.1.1 q.1.2 q.2 :=
  rate_meas.comp (g := fun p : Path × ℝ × ℝ => rate p.1 p.2.1 p.2.2) (f := fun q : (Path × ℝ) × ℝ => (q.1.1, q.1.2, q.2))
    MeasurableEquiv.prodAssoc.measurable

/-- **The mean charge per length is bounded.** -/
theorem upTo_mean {l : ℝ} (r : ℝ) : ∫⁻ W, upTo W 0 l r ∂wiener ≤ ENNReal.ofReal (8*wave) * ENNReal.ofReal l := by
  have m1 : Measurable fun q : (Path × ℝ) × ℝ => rate q.1.1 q.1.2 q.2 := rate_meas'
  have w0 := wave_nonneg
  have pt (x : ℝ) : ∫⁻ W, (∫⁻ s in Ioc (1/2) r, rate W x s) ∂wiener ≤ ENNReal.ofReal (8*wave) := by
    have mx : Measurable fun q : Path × ℝ => rate q.1 x q.2 :=
      rate_meas'.comp (g := fun q : (Path × ℝ) × ℝ => rate q.1.1 q.1.2 q.2) (f := fun q : Path × ℝ => ((q.1, x), q.2))
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    rw [lintegral_lintegral_swap mx.aemeasurable]
    have i := (integrableOn_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num) (show (0:ℝ) < 1/2 by norm_num)).const_mul (4*wave)
    calc _ ≤ ∫⁻ s in Ioc (1/2) r, ENNReal.ofReal (4*wave*(s^(-2:ℝ))) :=
          setLIntegral_mono' measurableSet_Ioc fun s hs => rate_mean (by linarith [hs.1])
      _ ≤ ∫⁻ s in Ioi (1/2), ENNReal.ofReal (4*wave*(s^(-2:ℝ))) := lintegral_mono_set Ioc_subset_Ioi_self
      _ = _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal i ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => by
              have : (0:ℝ) < s := lt_trans (show (0:ℝ) < 1/2 by norm_num) hs
              positivity)), integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
          congr 1
          have : (1/2:ℝ)^(-2+1:ℝ) = 2 := by
            rw [show (-2+1:ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
          rw [this]; ring
  unfold upTo
  have mi : Measurable fun q : Path × ℝ => ∫⁻ s : ℝ in Ioc (1/2) r, rate q.1 q.2 s := m1.lintegral_prod_right'
  have sw : ∫⁻ W : Path, (∫⁻ x : ℝ in Ioc 0 l, ∫⁻ s : ℝ in Ioc (1/2) r, rate W x s) ∂wiener =
      ∫⁻ x : ℝ in Ioc 0 l, ∫⁻ W : Path, (∫⁻ s : ℝ in Ioc (1/2) r, rate W x s) ∂wiener :=
    lintegral_lintegral_swap mi.aemeasurable
  rw [sw]
  refine (lintegral_mono fun x => pt x).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
end OracleCount.RandomCuts
