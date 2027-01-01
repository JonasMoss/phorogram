module

public import SquareRisk.Facts.Bound

/-! # Only the values on [0,1] matter

`cut f` is f on (0,1] and 0 elsewhere. For a density f in `QDens`, `cut f` and its square have
locally integrable squares. Biases, roughness and slopes inside the unit interval are the same. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Facts
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

variable {f g : ℝ → ℝ} {l r x d p V : ℝ}

/-- f on (0,1], and 0 elsewhere. -/
def cut (f : ℝ → ℝ) : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator f

theorem cut_eqOn (f : ℝ → ℝ) : EqOn (cut f) f (Ioc 0 1) := fun _ hx => indicator_of_mem hx f

theorem sq_eqOn (h : EqOn f g (Ioc 0 1)) : EqOn (sq f) (sq g) (Ioc 0 1) := fun x hx => by
  simp only [sq, h hx]

/-! ### Equal functions on (0,1] -/

theorem int_congr (h : EqOn f g (Ioc 0 1)) (Φ : ℝ → ℝ → ℝ) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : ∫ y in l..r, Φ (f y) y = ∫ y in l..r, Φ (g y) y :=
  intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => by
    rw [uIoc_of_le hlr] at hy
    simp only [h ⟨hl.trans_lt hy.1, hy.2.trans hr⟩])

theorem prim_congr (h : EqOn f g (Ioc 0 1)) (hl : 0 ≤ l) (hr : l ≤ 1) : prim f l = prim g l :=
  int_congr h (fun a _ => a) le_rfl hl hr

theorem bias_congr (h : EqOn f g (Ioc 0 1)) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    bias f l r = bias g l r := by
  rw [bias, bias, prim_congr h hl (hlr.trans hr), prim_congr h (hl.trans hlr) hr]
  exact int_congr h (fun a _ => (a - _)^2) hl hlr hr

theorem roughLE_congr (h : EqOn f g (Ioc 0 1)) (hV : RoughLE g p V) : RoughLE f p V :=
  fun S hS => (Finset.sum_congr rfl fun I hI => by
    have := hS.sub I hI
    rw [bias_congr h this.1 this.2.1.le this.2.2]).trans_le (hV S hS)

theorem noGather_congr (h : EqOn f g (Ioc 0 1)) (hg : NoGather g) : NoGather f := fun ε hε => by
  obtain ⟨η, hη, h1⟩ := hg ε hε
  refine ⟨η, hη, fun S hS hl => (Finset.sum_congr rfl fun I hI => ?_).trans_le (h1 S hS hl)⟩
  have := hS.sub I hI
  rw [bias_congr h this.1 this.2.1.le this.2.2]

theorem slopeAt_congr (h : EqOn f g (Ioc 0 1)) (hx : x ∈ Ioo (0:ℝ) 1) (hs : SlopeAt g x d) :
    SlopeAt f x d := by
  refine Tendsto.congr' ?_ hs
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min x (1-x) from lt_min hx.1 (sub_pos.mpr hx.2))]
    with r ⟨(hr0 : 0 < r), hr⟩
  have h1 := hr.trans_le (min_le_left _ _)
  have h2 := hr.trans_le (min_le_right _ _)
  rw [h ⟨hx.1, hx.2.le⟩]
  rw [int_congr h (fun a y => (a - g x - d*(y-x))^2) (by linarith) (by linarith) (by linarith)]

/-! ### The density -/

/-- f ≥ 0, and f and f² have locally integrable squares. -/
structure Nice (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  one : Loc f
  two : Loc (sq f)

theorem sq_nonneg' (f : ℝ → ℝ) (x : ℝ) : 0 ≤ sq f x := sq_nonneg _

theorem four_int (h : QDens f) : Integrable (fun x => f x ^ 4) unitVol := by
  have := h.four.integrable_norm_pow (by norm_num)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp [Real.norm_of_nonneg (h.nonneg x)]

theorem two_int (h : QDens f) : Integrable (fun x => f x ^ 2) unitVol := by
  have : IsFiniteMeasure unitVol := by rw [unitVol]; infer_instance
  refine ((integrable_const (1:ℝ)).add (four_int h)).mono'
    (h.meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (f x ^ 2 - 1)]

theorem cut_pow {k : ℕ} (hk : k ≠ 0) (h : Integrable (fun x => f x ^ k) unitVol) (a b : ℝ) :
    IntervalIntegrable (fun x => cut f x ^ k) volume a b := by
  have h1 : Integrable ((Ioc (0:ℝ) 1).indicator fun x => f x ^ k) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr h
  refine (h1.congr (ae_of_all _ fun x => ?_)).intervalIntegrable
  by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [cut, hx, hk]

theorem nice_cut (h : QDens f) : Nice (cut f) where
  nonneg x := indicator_nonneg (fun x _ => h.nonneg x) x
  one := ⟨h.meas.indicator measurableSet_Ioc, cut_pow two_ne_zero (two_int h)⟩
  two := ⟨(h.meas.indicator measurableSet_Ioc).pow_const 2, fun a b =>
    (cut_pow four_ne_zero (four_int h) a b).congr fun x _ => by simp only [sq]; ring⟩

end OracleCount.SquareRisk.Facts
