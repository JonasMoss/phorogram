import FloorTame.Const
import FloorTame.FiniteJ
import FloorTame.PolePeak
import TameRate.PowPlaces
import TameRate.PoleSize
import TameRate.Large

/-! # The tree with a constant price and a floor, for tame densities

This is the part of Theorem 14, parts 3 and 4, of `oracle/entries/roughness.md` that is about f alone. Let K > 0. For all
large n there is a tree whose intervals have length at least n^(-2) and mass at least 2K log n / n, with the following
cost ∫(f-f_T)² + (1/n) ∑ P(I)/|I|.

* At most C (Mₙ + peak(f, log n / n)), if f is tame, in L², and not piecewise constant (`tame_floor`).
* At most C n^(-2/3), if f is tame and J(f) is finite (`finite_floor`), and C log n / n, if f is piecewise constant.
* At the pole (1-β) x^(-β) the rate for each β < 1/2 (`pole_floor`). -/

open MeasureTheory Filter FirstOrder
noncomputable section
namespace OracleCount.PrunedTree.FloorTame
open TameRisk (L2Dens MonoPieces Pieces Shape.pow)
open TameRate (M PiecewiseConstant)
open GeneralPilot (unitVol)

variable {f : ℝ → ℝ} {K β : ℝ}

/-- For large n there is a tree with the floor and with a cost of at most C a(n). -/
def Reaches (f : ℝ → ℝ) (K : ℝ) (a : ℕ → ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ T, IsTree n T ∧
  (∀ i ∈ T, 2*K*Real.log n/n ≤ mass f i) ∧ flatCost f n T ≤ C*a n

theorem Reaches.trans {a b : ℕ → ℝ} (h : Reaches f K a) (hab : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, a n ≤ C*b n) :
    Reaches f K b := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, hab⟩ := hab
  refine ⟨C*D, by positivity, ?_⟩
  filter_upwards [h, hab] with n ⟨T, h1, h2, h3⟩ h4
  refine ⟨T, h1, h2, h3.trans ?_⟩
  rw [mul_assoc]; gcongr

universe u v
variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]

/-- **Tame densities.** -/
theorem tame_floor (hL : TameBins.OMinimal L) (hf : TameBins.DefinableFun L f) (h : L2Dens f)
    (hne : ¬ PiecewiseConstant f) (hK : 0 < K) : Reaches f K fun n => M f n + peak f (Real.log n/n) := by
  obtain ⟨E, hE⟩ := TameRate.places_tame hL hf h
  obtain ⟨-, hP, hp⟩ := TameRisk.tamePieces L hL f hf
  refine floor_tree h hE hp ?_ hK
  have := TameRate.M_one_pos (TameRisk.Infinite.cut_sDens h) (TameRate.pieces_cut hP) fun h => hne (TameRate.const_cut h)
  rwa [TameRate.M_cut] at this

/-- If J is finite, Mₙ ≤ J n^(-2/3). -/
theorem M_finite (h : L2Dens f) (hJ : IntegrableOn (TameRisk.rate f) (Set.Ioc 0 1)) (n : ℕ) :
    M f n ≤ TameRisk.J f * (n:ℝ)^(-(2/3):ℝ) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hJ
  have hl := TameRate.low_int (TameRisk.Infinite.cut_sDens h) n 0 1
  rw [← TameRate.M_cut, M, mul_comm, TameRisk.J, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hl (hi.const_mul _) fun x hx => ?_
  refine (min_le_right _ _).trans_eq ?_
  have h1 := TameRisk.Infinite.cut_near (f := f) hx
  rw [TameRisk.rate, TameRisk.rate, h1.deriv_eq, h1.eq_of_nhds]

/-- A tame density with finite J is in L². -/
theorem finite_l2 (hL : TameBins.OMinimal L) (hf : TameBins.DefinableFun L f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hJ : IntegrableOn (TameRisk.rate f) (Set.Ioc 0 1)) : L2Dens f := by
  have hm := (TameRisk.tamePieces L hL f hf).1
  refine ⟨hm, h0, ?_, h1⟩
  by_contra h2
  have h3 := TameRate.low_top hL hf h0 h1 one_pos h2
  have h4 : IntegrableOn (TameRate.low f 1) (Set.Ioc 0 1) := by
    refine hJ.mono' (TameRate.low_meas hm 1).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (TameRate.low_nonneg h0 1 x)]
    exact (min_le_right _ _).trans_eq (by simp)
  have h5 := h4.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (TameRate.low_nonneg h0 1))] at h5
  exact h5.ne h3

/-- **Finite J.** Here f may be piecewise constant, and ∫f² < ∞ is not assumed. -/
theorem finite_floor (hL : TameBins.OMinimal L) (hf : TameBins.DefinableFun L f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hJ : IntegrableOn (TameRisk.rate f) (Set.Ioc 0 1)) (hK : 0 < K) :
    Reaches f K fun n => (n:ℝ)^(-(2/3):ℝ) := by
  have h := finite_l2 hL hf h0 h1 hJ
  by_cases hc : PiecewiseConstant f
  · refine Reaches.trans (const_tree h hc hK) ⟨3, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have h2 := Real.log_le_rpow_div hn0.le (show (0:ℝ) < 1/3 by norm_num)
    calc _ ≤ (n:ℝ)^(1/3:ℝ)/(1/3)/n := by gcongr
      _ = 3*(n:ℝ)^(-(2/3):ℝ) := by
          rw [show (-(2/3):ℝ) = 1/3-1 by norm_num, Real.rpow_sub_one hn0.ne']; ring
  · obtain ⟨E, hE⟩ := TameRate.places_tame hL hf h
    have hJ' : IntegrableOn (TameRisk.rate (SquareRisk.Lower.cut f)) (Set.Ioc 0 1) := by
      refine hJ.congr ?_
      have h1 : ∀ᵐ x : ℝ, x ∉ ({1} : Finset ℝ) := measure_eq_zero_iff_ae_notMem.mp ((Finset.finite_toSet _).measure_zero _)
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Ioc] with x hx hx1
      have h1 := TameRisk.Infinite.cut_near (f := f) ⟨hx1.1, lt_of_le_of_ne hx1.2 (by simpa using hx)⟩
      rw [TameRisk.rate, TameRisk.rate, h1.deriv_eq, h1.eq_of_nhds]
    obtain ⟨C, hC, hp⟩ := peak_finite h hE (turns_tame hL hf E) hJ'
    refine (tame_floor hL hf h hc hK).trans ⟨|TameRisk.J f| + C, by positivity, hp.mono fun n hp => ?_⟩
    have a1 := M_finite h hJ n
    have a2 : TameRisk.J f * (n:ℝ)^(-(2/3):ℝ) ≤ |TameRisk.J f| * (n:ℝ)^(-(2/3):ℝ) := by gcongr; exact le_abs_self _
    linarith

/-! ### The pole, without an o-minimal structure -/

theorem pole_tree (h0 : 0 < β) (h1 : β < 1/2) (hK : 0 < K) :
    Reaches (Shape.pow β) K fun n => M (Shape.pow β) n + (Real.log n/n)^((1-2*β)/(1-β)) := by
  have h := TameRisk.Shape.pow_dens h1
  have hM : 0 < M (Shape.pow β) 1 := by
    have := TameRate.M_one_pos (TameRisk.Infinite.cut_sDens h) (TameRate.pieces_cut (TameRisk.Shape.pow_pieces h0))
      fun h => TameRate.pow_not_const h0 h1 (TameRate.const_cut h)
    rwa [TameRate.M_cut] at this
  have hp : MonoPieces (Shape.pow β) := by
    obtain ⟨E, hE⟩ := TameRisk.Shape.pow_pieces h0
    refine ⟨E, fun a b ha hab hb hj => (hE a b ha hab hb hj).2.1.imp (fun h x hx y hy hxy => ?_) fun h x hx y hy hxy => ?_⟩
    · exact (pow_le_pow_iff_left₀ (TameRisk.Shape.pow_dens h1 |>.nonneg _) (TameRisk.Shape.pow_dens h1 |>.nonneg _)
        two_ne_zero).mp (h hx hy hxy)
    · exact (pow_le_pow_iff_left₀ (TameRisk.Shape.pow_dens h1 |>.nonneg _) (TameRisk.Shape.pow_dens h1 |>.nonneg _)
        two_ne_zero).mp (h hx hy hxy)
  have hb : 0 < 1-2*β := by linarith
  have ht : Reaches (Shape.pow β) K fun n => M (Shape.pow β) n + peak (Shape.pow β) (Real.log n/n) :=
    floor_tree h (TameRate.places_pow h0 h1) hp hM hK
  refine ht.trans ⟨2/(1-2*β)+1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hL := (Good.rate_facts hn).2.1
  have h2 := peak_pole h0 h1 hL
  have h3 : 0 ≤ M (Shape.pow β) n := TameRate.M_nonneg h1 n
  have h4 : 0 ≤ 2/(1-2*β) := div_nonneg (by norm_num) (by linarith)
  nlinarith [mul_nonneg h4 h3]

/-- **The pole (1-β) x^(-β).** -/
theorem pole_floor (h0 : 0 < β) (h1 : β < 1/2) (hK : 0 < K) :
    (β < 1/4 → Reaches (Shape.pow β) K fun n => (n:ℝ)^(-(2/3):ℝ)) ∧
    (β = 1/4 → Reaches (Shape.pow β) K fun n => (n:ℝ)^(-(2/3):ℝ) * Real.log n) ∧
    (1/4 < β → Reaches (Shape.pow β) K fun n => (Real.log n/n)^((1-2*β)/(1-β))) := by
  have h := pole_tree h0 h1 hK
  refine ⟨fun hb => ?_, fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨c, A, -, hM⟩ := TameRate.M_weak h0 hb
    obtain ⟨C, hC, hF⟩ := floor_weak hb
    refine h.trans ⟨|A|+C, by positivity, ?_⟩
    filter_upwards [hM, eventually_gt_atTop 0] with n h2 hn
    have a2 : A * (n:ℝ)^(-(2/3):ℝ) ≤ |A| * (n:ℝ)^(-(2/3):ℝ) := by gcongr; exact le_abs_self _
    linarith [hF n hn, h2.2]
  · subst hb
    obtain ⟨c, A, -, hM⟩ := TameRate.M_log
    refine h.trans ⟨|A|+1, by positivity, ?_⟩
    filter_upwards [hM, eventually_ge_atTop 3] with n h2 hn
    have hL := Survey.one_le_log hn
    have hn0 : (0:ℝ) < n := by positivity
    have a2 : A * ((n:ℝ)^(-(2/3):ℝ) * Real.log n) ≤ |A| * ((n:ℝ)^(-(2/3):ℝ) * Real.log n) := by
      gcongr; exact le_abs_self _
    have a3 : (Real.log n/n)^((1-2*(1/4))/(1-1/4):ℝ) ≤ (n:ℝ)^(-(2/3):ℝ) * Real.log n := by
      rw [show ((1-2*(1/4))/(1-1/4):ℝ) = 2/3 by norm_num, Real.div_rpow (by linarith) hn0.le, div_eq_inv_mul,
        ← Real.rpow_neg hn0.le]
      gcongr
      calc _ ≤ Real.log n^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
        _ = _ := Real.rpow_one _
    linarith [h2.2]
  · obtain ⟨c, A, -, hM⟩ := TameRate.M_strong hb h1
    refine h.trans ⟨|A|+1, by positivity, ?_⟩
    filter_upwards [hM, eventually_ge_atTop 3] with n h2 hn
    have hL := Survey.one_le_log hn
    have hn0 : (0:ℝ) < n := by positivity
    have he : 0 ≤ (1-2*β)/(1-β) := div_nonneg (by linarith) (by linarith)
    have a2 : A * (n:ℝ)^(-((1-2*β)/(1-β))) ≤ |A| * (n:ℝ)^(-((1-2*β)/(1-β))) := by gcongr; exact le_abs_self _
    have a3 : (n:ℝ)^(-((1-2*β)/(1-β))) ≤ (Real.log n/n)^((1-2*β)/(1-β)) := by
      rw [Real.rpow_neg hn0.le, ← Real.inv_rpow hn0.le, ← one_div]
      gcongr
    have a4 := mul_le_mul_of_nonneg_left a3 (abs_nonneg A)
    linarith [h2.2]

/-- **From an oracle inequality to a rate.** Let R(n) be the mean loss of a rule with R(n) ≤ A cost(T) + B/n for all trees with
the floor. If a(n) is at least a multiple of 1/n, the rule has the rate a(n). -/
theorem Reaches.risk {a R : ℕ → ℝ} {A B c : ℝ} (h : Reaches f K a) (hA : 0 ≤ A) (hc : 0 < c)
    (ha : ∀ᶠ n : ℕ in atTop, c*(1/(n:ℝ)) ≤ a n)
    (hR : ∀ᶠ n : ℕ in atTop, ∀ T, IsTree n T → (∀ i ∈ T, 2*K*Real.log n/n ≤ mass f i) →
      R n ≤ A*flatCost f n T + B/n) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, R n ≤ C*a n := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨A*C + (|B|+1)/c, by positivity, ?_⟩
  filter_upwards [h, hR, ha] with n ⟨T, h1, h2, h3⟩ h4 h5
  have a1 := mul_le_mul_of_nonneg_left h3 hA
  have a2 : B/n ≤ (|B|+1)/c*(c*(1/(n:ℝ))) := by
    have : (|B|+1)/c*(c*(1/(n:ℝ))) = (|B|+1)/n := by field_simp
    rw [this]; gcongr; linarith [le_abs_self B]
  have a3 : (|B|+1)/c*(c*(1/(n:ℝ))) ≤ (|B|+1)/c*a n := by gcongr
  linarith [h4 T h1 h2]

end OracleCount.PrunedTree.FloorTame
