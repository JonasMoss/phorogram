module

public import JumpRisk.Tree.Smooth
public import JumpRisk.Tree.Line

/-! # A tree of lines with small slopes

For a density h ≥ c the line of a piece is the least squares line, written as m(1+tu) with the mean
m of h and -1 ≤ u ≤ 1, and with t moved into [-1/2,1/2] (`tLeaf`, `piece`). `err` is the squared error
of all lines of a tree. `refine_exists`: from a tree with good lines one gets a tree of bounded depth
whose lines `piece` are nearly as good. Pieces with variation above c/6 are cut further, and pieces
at the largest depth are left alone. Both cost at most a multiple of the variation. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.Weights
set_option linter.unusedSectionVars false

variable {h U : ℝ → ℝ} {c M a w w₀ e Vt : ℝ}

/-- h has values in [c,M] on (0,1], and U controls its increments. -/
structure Shape (h U : ℝ → ℝ) (c M : ℝ) : Prop where
  meas : Measurable h
  ctrl : Ctrl h U
  c0 : 0 < c
  low : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ h x
  up : ∀ x ∈ Ioc (0:ℝ) 1, h x ≤ M

/-- The mean of h on (a,a+w]. -/
def mean (h : ℝ → ℝ) (a w : ℝ) : ℝ := (∫ x in a..(a+w), h x) / w

/-- The first moment of h on (a,a+w]. -/
def first (h : ℝ → ℝ) (a w : ℝ) : ℝ := ∫ x in a..(a+w), h x * (x - (a + w/2))

/-- The number t of the least squares line. -/
def tLine (h : ℝ → ℝ) (a w : ℝ) : ℝ := 6 * first h a w / (w ^ 2 * mean h a w)

/-- The number t of the line on a piece. -/
def tLeaf (h : ℝ → ℝ) (a w : ℝ) : ℝ := max (-(1/2)) (min (1/2) (tLine h a w))

/-- The number t of a split. -/
def tNode (h : ℝ → ℝ) (a w : ℝ) : ℝ :=
  (mean h a (w/2) - mean h (a + w/2) (w/2)) / (mean h a (w/2) + mean h (a + w/2) (w/2))

/-- The line on a piece. -/
def piece (h : ℝ → ℝ) (a w x : ℝ) : ℝ := mean h a w * (1 + tLeaf h a w * (2 * (x - a) / w - 1))

/-- The squared error of the lines of a tree. -/
def err (h : ℝ → ℝ) : Tree → ℝ → ℝ → ℝ
  | .leaf, a, w => ∫ x in a..(a+w), (piece h a w x - h x) ^ 2
  | .node l r, a, w => err h l a (w/2) + err h r (a + w/2) (w/2)

theorem tLeaf_abs (h : ℝ → ℝ) (a w : ℝ) : |tLeaf h a w| ≤ 1/2 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem tLeaf_le (h : ℝ → ℝ) (a w : ℝ) : |tLeaf h a w| ≤ |tLine h a w| := by
  have := neg_abs_le (tLine h a w)
  have := le_abs_self (tLine h a w)
  have := abs_nonneg (tLine h a w)
  exact abs_le.2 ⟨le_max_of_le_right (le_min (by linarith) (by linarith)),
    max_le (by linarith) ((min_le_right _ _).trans (by linarith))⟩

theorem tLeaf_eq (h1 : |tLine h a w| ≤ 1/2) : tLeaf h a w = tLine h a w := by
  have := abs_le.1 h1
  rw [tLeaf, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Clipping moves t towards zero. -/
theorem tLeaf_near (h : ℝ → ℝ) (a w : ℝ) :
    (tLeaf h a w - tLine h a w) ^ 2 ≤ tLine h a w ^ 2 := by
  rw [sq_le_sq, tLeaf]
  rcases le_total 0 (tLine h a w) with p | p
  · rw [max_eq_right (le_min (by linarith) (by linarith)), abs_of_nonneg p]
    have : 0 ≤ min (1/2) (tLine h a w) := le_min (by norm_num) p
    have := min_le_right (1/2) (tLine h a w)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [min_eq_right (by linarith), abs_of_nonpos p]
    have := le_max_right (-(1/2)) (tLine h a w)
    have : max (-(1/2)) (tLine h a w) ≤ 0 := max_le (by norm_num) p
    exact abs_le.2 ⟨by linarith, by linarith⟩

namespace Shape
variable (s : Shape h U c M) (ha : 0 ≤ a) (hw : 0 < w) (h1 : a + w ≤ 1)
include s ha hw h1

theorem mem {x : ℝ} (hx : x ∈ Ioc a (a+w)) : x ∈ Ioc (0:ℝ) 1 := Ioc_subset_Ioc ha h1 hx

theorem ii {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IntervalIntegrable (fun x => h x * φ x) volume a (a+w) := by
  have h0 : IntervalIntegrable h volume a (a+w) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine Measure.integrableOn_of_bounded (M := M) (by simp) s.meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have := s.mem ha hw h1 hx
    rw [Real.norm_of_nonneg (s.c0.le.trans (s.low x this))]; exact s.up x this
  exact h0.mul_continuousOn hφ.continuousOn

theorem ii0 : IntervalIntegrable h volume a (a+w) := by
  simpa using s.ii ha hw h1 (continuous_const (y := (1:ℝ)))

theorem mean_mem : c ≤ mean h a w ∧ mean h a w ≤ M := by
  have h2 := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : a ≤ a+w)
    (intervalIntegrable_const (c := c)) (s.ii0 ha hw h1) fun x hx =>
      s.low x (s.mem ha hw h1 (Ioo_subset_Ioc_self hx))
  have h3 := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : a ≤ a+w)
    (s.ii0 ha hw h1) (intervalIntegrable_const (c := M)) fun x hx =>
      s.up x (s.mem ha hw h1 (Ioo_subset_Ioc_self hx))
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h2 h3
  exact ⟨(le_div_iff₀ hw).2 (by linarith), (div_le_iff₀ hw).2 (by linarith)⟩

theorem mean_pos : 0 < mean h a w := s.c0.trans_le (s.mean_mem ha hw h1).1

theorem var_nonneg : 0 ≤ U (a+w) - U a := sub_nonneg.2 (s.ctrl.mono ha (by linarith) h1)

theorem osc {x y : ℝ} (hx : x ∈ Ioc a (a+w)) (hy : y ∈ Ioc a (a+w)) :
    |h x - h y| ≤ U (a+w) - U a := by
  have key : ∀ {x y : ℝ}, x ∈ Ioc a (a+w) → y ∈ Ioc a (a+w) → x ≤ y →
      |h y - h x| ≤ U (a+w) - U a := fun {x y} hx hy hxy => by
    have p1 := s.ctrl x y (ha.trans hx.1.le) hxy (hy.2.trans h1)
    have p2 := s.ctrl.mono ha hx.1.le (hx.2.trans h1)
    have p3 := s.ctrl.mono (ha.trans hy.1.le) hy.2 h1
    linarith
  rcases le_total x y with p | p
  · rw [abs_sub_comm]; exact key hx hy p
  · exact key hy hx p

/-- The mean of h on a part is close to the values of h. -/
theorem mean_near {a' w' q V : ℝ} (ha' : 0 ≤ a') (hw' : 0 < w') (h1' : a' + w' ≤ 1)
    (hq : ∀ x ∈ Ioc a' (a'+w'), |h x - q| ≤ V) : |mean h a' w' - q| ≤ V := by
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a') (b := a'+w')
    (f := fun x => h x - q) (C := V) fun x hx => hq x (by rwa [uIoc_of_le (by linarith)] at hx)
  rw [intervalIntegral.integral_sub (s.ii0 ha' hw' h1') intervalIntegrable_const] at h2
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
    abs_of_pos hw', Real.norm_eq_abs] at h2
  have e : mean h a' w' - q = ((∫ x in a'..(a'+w'), h x) - w' * q) / w' := by
    rw [mean]; field_simp
  rw [e, abs_div, abs_of_pos hw', div_le_iff₀ hw']; exact h2

theorem mean_osc {x : ℝ} (hx : x ∈ Ioc a (a+w)) : |mean h a w - h x| ≤ U (a+w) - U a :=
  s.mean_near ha hw h1 ha hw h1 fun _ hy => s.osc ha hw h1 hy hx

theorem tLine_abs : |tLine h a w| ≤ 3 / c * (U (a+w) - U a) := by
  have hV := s.var_nonneg ha hw h1
  set V := U (a+w) - U a
  have hm := s.mean_mem ha hw h1
  have e : first h a w = ∫ x in a..(a+w), (h x - mean h a w) * (x - (a + w/2)) := by
    have e1 : ∀ x, (h x - mean h a w) * (x - (a + w/2)) =
        h x * (x - (a + w/2)) - mean h a w * (x - (a + w/2)) := fun x => by ring
    simp only [e1]
    rw [intervalIntegral.integral_sub (s.ii ha hw h1 (by fun_prop))
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      moment0, mul_zero, sub_zero, first]
  have h2 : |first h a w| ≤ V * (w/2) * w := by
    rw [e]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a+w)
      (f := fun x => (h x - mean h a w) * (x - (a + w/2))) (C := V * (w/2)) fun x hx => by
        rw [uIoc_of_le (by linarith)] at hx
        rw [norm_mul]
        refine mul_le_mul ?_ ?_ (norm_nonneg _) hV
        · rw [Real.norm_eq_abs, abs_sub_comm]; exact s.mean_osc ha hw h1 hx
        · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]
    rwa [add_sub_cancel_left, abs_of_pos hw] at this
  have hc := s.c0
  have hm0 := s.mean_pos ha hw h1
  rw [tLine, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6),
    abs_of_pos (by positivity : 0 < w ^ 2 * mean h a w), div_le_iff₀ (by positivity)]
  calc 6 * |first h a w| ≤ 3 * V * w ^ 2 := by nlinarith
    _ = 3 / c * V * (w ^ 2 * c) := by field_simp
    _ ≤ _ := by gcongr; exact hm.1

/-- The error of a line, as a square in its coefficients. -/
theorem line_sq (p q : ℝ) : ∫ x in a..(a+w), (p + q * (x - (a + w/2)) - h x) ^ 2 =
    w * (p - mean h a w) ^ 2 + w ^ 3 / 12 * (q - 12 * first h a w / w ^ 3) ^ 2 +
      ((∫ x in a..(a+w), h x ^ 2) - w * mean h a w ^ 2 - 12 * first h a w ^ 2 / w ^ 3) := by
  have i0 := s.ii0 ha hw h1
  have i1 := s.ii ha hw h1 (φ := fun x => x - (a + w/2)) (by fun_prop)
  have i2 : IntervalIntegrable (fun x => h x ^ 2) volume a (a+w) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine Measure.integrableOn_of_bounded (M := M ^ 2) (by simp)
      (s.meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have := s.mem ha hw h1 hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (s.c0.le.trans (s.low x this)) (s.up x this) 2
  have c1 : IntervalIntegrable (fun x : ℝ => x - (a + w/2)) volume a (a+w) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have c2 : IntervalIntegrable (fun x : ℝ => (x - (a + w/2)) ^ 2) volume a (a+w) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have e : ∀ x, (p + q * (x - (a + w/2)) - h x) ^ 2 = p ^ 2 + 2 * p * q * (x - (a + w/2)) +
      q ^ 2 * (x - (a + w/2)) ^ 2 + h x ^ 2 - 2 * p * h x - 2 * q * (h x * (x - (a + w/2))) :=
    fun x => by ring
  have em : ∫ x in a..(a+w), h x = w * mean h a w := by rw [mean]; field_simp
  simp only [e]
  rw [intervalIntegral.integral_sub (((((intervalIntegrable_const.add (c1.const_mul _)).add
      (c2.const_mul _)).add i2).sub (i0.const_mul _))) (i1.const_mul _),
    intervalIntegral.integral_sub ((((intervalIntegrable_const.add (c1.const_mul _)).add
      (c2.const_mul _)).add i2)) (i0.const_mul _),
    intervalIntegral.integral_add (((intervalIntegrable_const.add (c1.const_mul _)).add
      (c2.const_mul _))) i2,
    intervalIntegral.integral_add ((intervalIntegrable_const.add (c1.const_mul _)))
      (c2.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (c1.const_mul _)]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  rw [moment0, moment2, em, ← first]
  field_simp
  ring

theorem piece_sq : ∫ x in a..(a+w), (piece h a w x - h x) ^ 2 =
    mean h a w ^ 2 * w / 3 * (tLeaf h a w - tLine h a w) ^ 2 +
      ((∫ x in a..(a+w), h x ^ 2) - w * mean h a w ^ 2 - 12 * first h a w ^ 2 / w ^ 3) := by
  have hm := s.mean_pos ha hw h1
  have e : ∀ x, piece h a w x =
      mean h a w + mean h a w * tLeaf h a w * 2 / w * (x - (a + w/2)) := fun x => by
    rw [piece]; field_simp; ring
  simp only [e]
  rw [s.line_sq ha hw h1]
  simp only [tLine]
  field_simp
  ring

/-- The line on a piece is as good as a constant. -/
theorem piece_const : ∫ x in a..(a+w), (piece h a w x - h x) ^ 2 ≤ w * (U (a+w) - U a) ^ 2 := by
  have hm := s.mean_pos ha hw h1
  have h2 := s.line_sq ha hw h1 (mean h a w) 0
  have h3 : ∫ x in a..(a+w), (mean h a w + 0 * (x - (a + w/2)) - h x) ^ 2 ≤
      w * (U (a+w) - U a) ^ 2 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a+w)
      (f := fun x => (mean h a w + 0 * (x - (a + w/2)) - h x) ^ 2) (C := (U (a+w) - U a) ^ 2)
      fun x hx => by
        rw [uIoc_of_le (by linarith)] at hx
        rw [zero_mul, add_zero, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (s.mean_osc ha hw h1 hx) 2
    rw [add_sub_cancel_left, abs_of_pos hw, mul_comm] at this
    exact (le_abs_self _).trans this
  rw [s.piece_sq ha hw h1]
  have h4 := mul_le_mul_of_nonneg_left (tLeaf_near h a w)
    (by positivity : 0 ≤ mean h a w ^ 2 * w / 3)
  have h5 : mean h a w ^ 2 * w / 3 * tLine h a w ^ 2 =
      w ^ 3 / 12 * (0 - 12 * first h a w / w ^ 3) ^ 2 := by
    rw [tLine]; field_simp; ring
  rw [sub_self] at h2
  linarith

/-- With little variation it is the best line. -/
theorem piece_best (hV : U (a+w) - U a ≤ c/6) (p q : ℝ) :
    ∫ x in a..(a+w), (piece h a w x - h x) ^ 2 ≤
      ∫ x in a..(a+w), (p + q * (x - (a + w/2)) - h x) ^ 2 := by
  have hc := s.c0
  have h2 : |tLine h a w| ≤ 1/2 := (s.tLine_abs ha hw h1).trans
    ((mul_le_mul_of_nonneg_left hV (by positivity)).trans_eq (by field_simp; norm_num))
  rw [s.piece_sq ha hw h1, tLeaf_eq h2, s.line_sq ha hw h1, sub_self]
  have : 0 ≤ w * (p - mean h a w) ^ 2 + w ^ 3 / 12 * (q - 12 * first h a w / w ^ 3) ^ 2 := by
    positivity
  linarith

theorem tNode_abs : |tNode h a w| ≤ 3 / c * (U (a+w) - U a) := by
  have hc := s.c0
  have hw' := half_pos hw
  have hV := s.var_nonneg ha hw h1
  have m1 := s.mean_mem ha hw' (by linarith)
  have m2 := s.mean_mem (by linarith : 0 ≤ a + w/2) hw' (by linarith)
  have h2 : |mean h a (w/2) - mean h (a + w/2) (w/2)| ≤ U (a+w) - U a :=
    s.mean_near ha hw h1 ha hw' (by linarith) fun x hx => by
      rw [abs_sub_comm]
      exact s.mean_near ha hw h1 (by linarith) hw' (by linarith) fun y hy =>
        s.osc ha hw h1 ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨hx.1, by linarith [hx.2]⟩
  rw [tNode, abs_div, abs_of_pos (by linarith : 0 < mean h a (w/2) + mean h (a + w/2) (w/2)),
    div_le_iff₀ (by linarith)]
  refine h2.trans ?_
  have h3 : 3 / c * (U (a+w) - U a) * (2 * c) = 6 * (U (a+w) - U a) := by
    field_simp; ring
  have h4 : 3 / c * (U (a+w) - U a) * (2 * c) ≤ 3 / c * (U (a+w) - U a) *
      (mean h a (w/2) + mean h (a + w/2) (w/2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- The shares of the halves. -/
theorem tNode_share : mean h a w * (1 + tNode h a w) = mean h a (w/2) ∧
    mean h a w * (1 - tNode h a w) = mean h (a + w/2) (w/2) := by
  have hw' := half_pos hw
  have m1 := s.mean_pos ha hw' (by linarith)
  have m2 := s.mean_pos (by linarith : 0 ≤ a + w/2) hw' (by linarith)
  have e : mean h a w = (mean h a (w/2) + mean h (a + w/2) (w/2)) / 2 := by
    have i := s.ii0 ha hw h1
    have h2 := intervalIntegral.integral_add_adjacent_intervals (s.ii0 ha hw' (by linarith))
      (s.ii0 (by linarith : 0 ≤ a + w/2) hw' (by linarith))
    rw [show a + w/2 + w/2 = a + w by ring] at h2
    simp only [mean]
    rw [show a + w/2 + w/2 = a + w by ring, ← h2]
    field_simp
  rw [e, tNode]
  generalize mean h a (w/2) = p at *
  generalize mean h (a + w/2) (w/2) = q at *
  constructor <;> field_simp <;> ring

end Shape

/-- T has depth at most d-1. -/
def Fits : ℕ → Tree → Prop
  | 0, _ => False
  | _+1, .leaf => True
  | d+1, .node l r => Fits d l ∧ Fits d r

theorem Fits.mono : ∀ {d d' : ℕ} {T : Tree}, Fits d T → d ≤ d' → Fits d' T
  | d+1, d'+1, .leaf, _, _ => trivial
  | d+1, d'+1, .node _ _, h, hd => ⟨h.1.mono (by omega), h.2.mono (by omega)⟩

/-- **A tree of bounded depth with small slopes.** -/
theorem refine_exists (s : Shape h U c M) (hw₀ : 0 < w₀) (hVt : U 1 - U 0 ≤ Vt) (d : ℕ) :
    ∀ (T : Tree) (a w e : ℝ), 0 ≤ a → a + w ≤ 1 → w = 2 ^ d * w₀ → Good h T a w e →
    ∃ T' : Tree, (T'.leaves : ℝ) ≤ T.leaves + 6 / c * (U (a+w) - U a) * d ∧ Fits (d+1) T' ∧
      err h T' a w ≤ e + w₀ * Vt * (U (a+w) - U a) := by
  have hc := s.c0
  have hd (a w : ℝ) (ha : 0 ≤ a) (hw : 0 < w) (h1 : a + w ≤ 1) : U (a+w) - U a ≤ Vt := by
    have := s.ctrl.mono le_rfl ha (by linarith)
    have := s.ctrl.mono (by linarith) h1 le_rfl
    linarith
  induction d with
  | zero =>
    intro T a w e ha h1 hw hg
    rw [pow_zero, one_mul] at hw
    subst hw
    have hV := s.var_nonneg ha hw₀ h1
    refine ⟨.leaf, ?_, trivial, ?_⟩
    · have : (1:ℝ) ≤ T.leaves := by exact_mod_cast T.leaves_pos
      simpa [Tree.leaves] using this
    · have h2 := s.piece_const ha hw₀ h1
      have h3 := mul_le_mul_of_nonneg_left (hd a _ ha hw₀ h1) (mul_nonneg hw₀.le hV)
      have := hg.nonneg hw₀.le
      simp only [err]; nlinarith
  | succ d ih =>
    intro T a w e ha h1 hw hg
    have hw0 : 0 < w := by rw [hw]; positivity
    have hV := s.var_nonneg ha hw0 h1
    have hw' : w/2 = 2 ^ d * w₀ := by rw [hw, pow_succ]; ring
    have hw2 := half_pos hw0
    obtain ⟨-, -, eU⟩ := s.ctrl.halves ha hw0.le h1
    have v1 := s.var_nonneg ha hw2 (by linarith)
    have v2 := s.var_nonneg (by linarith : 0 ≤ a + w/2) hw2 (by linarith)
    have hVt0 : 0 ≤ Vt := hV.trans (hd a w ha hw0 h1)
    -- both halves together
    have both : ∀ (l r : Tree) (e₁ e₂ : ℝ), e₁ + e₂ ≤ e → Good h l a (w/2) e₁ →
        Good h r (a + w/2) (w/2) e₂ →
        (l.leaves + r.leaves : ℝ) ≤ T.leaves + 6 / c * (U (a+w) - U a) →
        ∃ T' : Tree, (T'.leaves : ℝ) ≤ T.leaves + 6 / c * (U (a+w) - U a) * (d+1 : ℕ) ∧
          Fits (d+1+1) T' ∧ err h T' a w ≤ e + w₀ * Vt * (U (a+w) - U a) := by
      intro l r e₁ e₂ he hl hr hL
      obtain ⟨l', l1, l2, l3⟩ := ih l a (w/2) e₁ ha (by linarith) hw' hl
      obtain ⟨r', r1, r2, r3⟩ := ih r (a + w/2) (w/2) e₂ (by linarith) (by linarith) hw' hr
      rw [eU] at r1 r3
      refine ⟨.node l' r', ?_, ⟨l2, r2⟩, ?_⟩
      · simp only [Tree.leaves, Nat.cast_add, Nat.cast_one]
        have : 6 / c * (U (a + w/2) - U a) * d + 6 / c * (U (a+w) - U (a + w/2)) * d =
          6 / c * (U (a+w) - U a) * d := by ring
        linarith
      · simp only [err]
        have : w₀ * Vt * (U (a + w/2) - U a) + w₀ * Vt * (U (a+w) - U (a + w/2)) =
          w₀ * Vt * (U (a+w) - U a) := by ring
        linarith
    cases T with
    | node l r =>
      obtain ⟨e₁, e₂, he, hl, hr⟩ := hg
      refine both l r e₁ e₂ he hl hr ?_
      simp only [Tree.leaves, Nat.cast_add]
      linarith [mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 6) hc.le) hV]
    | leaf =>
      obtain ⟨p, q, hpq⟩ := hg
      rcases le_or_gt (U (a+w) - U a) (c/6) with h2 | h2
      · refine ⟨.leaf, le_add_of_nonneg_right (by positivity), trivial, ?_⟩
        have := s.piece_best ha hw0 h1 h2 p q
        have : 0 ≤ w₀ * Vt * (U (a+w) - U a) := by positivity
        simp only [err]; linarith
      · have hi (b : ℝ) (hb : a ≤ b) (hb' : b + w/2 ≤ a + w) : IntervalIntegrable
            (fun x => (p + q * (x - (a + w/2)) - h x) ^ 2) volume b (b + w/2) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
          refine Measure.integrableOn_of_bounded (M := (|p| + |q| * w + M) ^ 2) (by simp)
            ((by fun_prop : Measurable fun x : ℝ => p + q * (x - (a + w/2))).sub
              s.meas |>.pow_const 2).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hx' : x ∈ Ioc a (a+w) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hx1 := s.mem ha hw0 h1 hx'
          rw [norm_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
          · rw [norm_mul]
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx'.1, hx'.2]
          · rw [Real.norm_of_nonneg (hc.le.trans (s.low x hx1))]; exact s.up x hx1
        have h3 := intervalIntegral.integral_add_adjacent_intervals (hi a le_rfl (by linarith))
          (hi (a + w/2) (by linarith) (by linarith))
        rw [show a + w/2 + w/2 = a + w by ring] at h3
        refine both .leaf .leaf _ _ (h3.trans_le hpq) ⟨p - q * (w/4), q, le_of_eq ?_⟩
          ⟨p + q * (w/4), q, le_of_eq ?_⟩ ?_
        · exact intervalIntegral.integral_congr fun x _ => by ring
        · rw [show a + w/2 + w/2 = a + w by ring]
          exact intervalIntegral.integral_congr fun x _ => by ring
        · have : 1 ≤ 6 / c * (U (a+w) - U a) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
          simp only [Tree.leaves, Nat.cast_one]; linarith

end OracleCount.JumpRisk.Weights
