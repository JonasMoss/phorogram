module

public import NoUniform.Bump
public import SharpCount.LowerReplace
public import SharpRisk.Squares
import Mathlib.Tactic

/-! # The change of a partition in one window

The histogram of any partition is far from one of the two densities with a bump at x. If the count
errors around x are small, then new knots around x give a loss that is smaller by a fixed amount for
that density. The count errors far away may grow linearly. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open SharpCount

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {P C : Bins} {p q x l b y c : ℝ}

/-! ### Replacement between two knots -/

/-- The partition P with the bins between l and r replaced by C. -/
def swap (P : Bins) (l r : ℝ) (C : Bins) : Bins := insideBins P 0 l ∪ C ∪ insideBins P r 1

theorem swap_free {l r : ℝ} (h : FreePartition P) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hk : OracleCount.IsKnot P l) (hk' : OracleCount.IsKnot P r)
    (hp : Patch (fun _ => True) l r C) : FreePartition (swap P l r C) ∧
      ∀ (f : ℝ → ℝ) (X : Fin n → ℝ),
        lossOf f X (swap P l r C) =
          lossOf f X P - lossOf f X (insideBins P l r) + lossOf f X C := by
  have h0 : OracleCount.IsKnot P 0 := fun e he ht => (ht.not_ge (h.proper _ he).1).elim
  have h1 : OracleCount.IsKnot P 1 := fun e he _ => (h.proper _ he).2.2
  have hL := h.inside_patch le_rfl (hlr.trans hr) h0 hk
  have hM := h.inside_patch hl hr hk hk'
  have hR := h.inside_patch (hl.trans hlr) le_rfl hk' h1
  have heq : insideBins P 0 l ∪ insideBins P l r ∪ insideBins P r 1 = P := by
    ext e
    simp only [insideBins, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h'|h')|h') <;> exact h'.1
    · intro he
      rcases lt_or_ge e.1 l with ht | ht
      · exact Or.inl (Or.inl ⟨he, (h.proper _ he).1, hk e he ht⟩)
      rcases lt_or_ge e.1 r with ht' | ht'
      · exact Or.inl (Or.inr ⟨he, ht, hk' e he ht'⟩)
      · exact Or.inr ⟨he, ht', (h.proper _ he).2.2⟩
  have hLM := hL.append hM hl hlr
  have hLC := hL.append hp hl hlr
  have hnew := hLC.append hR (hl.trans hlr) hr
  refine ⟨⟨hnew.proper, hnew.knots, hnew.sep, hnew.covers⟩, fun f X => ?_⟩
  have hloss := hLM.lossOf_append hR f X
  rw [hL.lossOf_append hM, heq] at hloss
  rw [swap, hLC.lossOf_append hR, hL.lossOf_append hp, hloss]; ring

theorem bin_patch (h : p < q) : Patch (fun _ => True) p q {(p,q)} := by
  constructor <;> simp [h]

theorem empty_patch (p : ℝ) : Patch (fun _ => True) p p ∅ := by constructor <;> simp

theorem loss_bin (f : ℝ → ℝ) (X : Fin n → ℝ) (p q : ℝ) :
    lossOf f X {(p,q)} = binLossOf f X p q := by simp [lossOf]

/-! ### One bin and two bins -/

/-- The loss of a bin, compared with any constant. -/
theorem one_bin (hf : Continuous f) (X : Fin n → ℝ) (h : p < q) (c : ℝ) :
    binLossOf f X p q ≤ (∫ t in p..q, (f t - c)^2) + massErr f X p q ^ 2/(q-p) := by
  have := sub_pos.mpr h
  rw [loss_centered hf h c]
  have : 0 ≤ (prim f q - prim f p - c*(q-p))^2/(q-p) := by positivity
  linarith

/-- The loss of two equal bins, compared with any constant. The last term is the gain. -/
theorem two_bins (hf : Continuous f) (X : Fin n → ℝ) (h : p < q) (c : ℝ) :
    binLossOf f X p ((p+q)/2) + binLossOf f X ((p+q)/2) q ≤ (∫ t in p..q, (f t - c)^2) +
      2*(massErr f X p ((p+q)/2) ^ 2 + massErr f X ((p+q)/2) q ^ 2)/(q-p) -
      (prim f q - 2*prim f ((p+q)/2) + prim f p)^2/(q-p) := by
  have hw := sub_pos.mpr h
  have hi (r s : ℝ) : IntervalIntegrable (fun t => (f t - c)^2) volume r s :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [loss_centered hf (show p < (p+q)/2 by linarith) c,
    loss_centered hf (show (p+q)/2 < q by linarith) c,
    ← intervalIntegral.integral_add_adjacent_intervals (hi p ((p+q)/2)) (hi _ q),
    show (p+q)/2-p = (q-p)/2 by ring, show q-(p+q)/2 = (q-p)/2 by ring]
  set m := prim f ((p+q)/2)
  set u := m - prim f p - c*((q-p)/2)
  set v := prim f q - m - c*((q-p)/2)
  have e : prim f q - 2*m + prim f p = v - u := by simp only [u, v]; ring
  rw [e]
  have h1 : (v-u)^2/(q-p) ≤ u^2/((q-p)/2) + v^2/((q-p)/2) := by
    rw [← add_div, div_le_div_iff₀ hw (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg (u+v)) hw.le]
  have h2 : 2*(massErr f X p ((p+q)/2) ^ 2 + massErr f X ((p+q)/2) q ^ 2)/(q-p) =
      massErr f X p ((p+q)/2) ^ 2/((q-p)/2) + massErr f X ((p+q)/2) q ^ 2/((q-p)/2) := by
    field_simp
  rw [h2]; linarith

/-- A piece of at most y² units stays one bin. A longer piece is cut in the middle. -/
def pieceBins (y l p q : ℝ) : Bins :=
  if q - p ≤ y^2*l then {(p,q)} else {(p,(p+q)/2), ((p+q)/2,q)}

theorem two_patch (h : p < q) :
    Patch (fun _ => True) p q {(p,(p+q)/2), ((p+q)/2,q)} :=
  (bin_patch (show p < (p+q)/2 by linarith)).append (bin_patch (show (p+q)/2 < q by linarith))
    (by linarith) (by linarith)

theorem piece_patch (h : p < q) : Patch (fun _ => True) p q (pieceBins y l p q) := by
  unfold pieceBins
  split_ifs
  · exact bin_patch h
  · exact two_patch h

theorem loss_two (f : ℝ → ℝ) (X : Fin n → ℝ) (h : p < q) :
    lossOf f X {(p,(p+q)/2), ((p+q)/2,q)} =
      binLossOf f X p ((p+q)/2) + binLossOf f X ((p+q)/2) q := by
  rw [lossOf, Finset.sum_pair]
  intro h'
  have := congrArg Prod.fst h'
  simp only at this
  linarith

/-- **The pieces next to a window.** The piece has a length of at least l/8 and the old histogram
is constant on it. Its new loss exceeds the old one by little. -/
theorem piece_loss (hf : Continuous f) (hl : 0 < l) (hb : 0 < b) (hy : 32 ≤ y)
    (hw : l/8 ≤ q - p)
    (hs : |prim f q - 2*prim f ((p+q)/2) + prim f p - b*(q-p)^2/4| ≤ 4*y^3*(b*l^2))
    (ht : ∀ u v, p ≤ u → u ≤ v → v ≤ q →
      |massErr f X u v| ≤ b*l^2*((2*y^3 + 4*y^2*((q-p)/l + 9/4))/200)) (c : ℝ) :
    lossOf f X (pieceBins y l p q) ≤ (∫ t in p..q, (f t - c)^2) + y^6/40*(b^2*l^3) := by
  have hpq : p < q := by linarith
  have hy0 : 0 < y := by linarith
  set w := (q-p)/l with hwd
  have hqp : q - p = w*l := by rw [hwd]; field_simp
  have hw8 : 1/8 ≤ w := by rw [hwd, le_div_iff₀ hl]; linarith
  have hw0 : 0 < w := by linarith
  set T := (2*y^3 + 4*y^2*(w + 9/4))/200 with hT
  have hT0 : 0 < T := by positivity
  have hsq {u v : ℝ} (h1 : p ≤ u) (h2 : u ≤ v) (h3 : v ≤ q) :
      massErr f X u v ^ 2 ≤ (b*l^2*T)^2 := sq_le_sq' (abs_le.mp (ht u v h1 h2 h3)).1
        (abs_le.mp (ht u v h1 h2 h3)).2
  unfold pieceBins
  split_ifs with h
  · rw [loss_bin]
    refine (one_bin hf X hpq c).trans (add_le_add le_rfl ?_)
    have hwy : w ≤ y^2 := by rw [hqp] at h; exact le_of_mul_le_mul_right h hl
    have h1 : T^2 ≤ y^6/40*w := by
      have h2 : (w+9/4)^2 ≤ 20*w*y^2 := by
        have : (9/4:ℝ) ≤ 18*w := by linarith
        have h3 : w + 9/4 ≤ y^2 + 9/4 := by linarith
        have h4 : y^2 + 9/4 ≤ 20/19*y^2 := by nlinarith
        calc (w+9/4)^2 = (w+9/4)*(w+9/4) := by ring
          _ ≤ (19*w)*(20/19*y^2) := mul_le_mul (by linarith) (h3.trans h4) (by linarith)
            (by linarith)
          _ = _ := by ring
      have h3 : T^2 ≤ (8*y^6 + 32*y^4*(w+9/4)^2)/40000 := by
        have : (8*y^6 + 32*y^4*(w+9/4)^2)/40000 - T^2 = (2*y^3 - 4*y^2*(w+9/4))^2/40000 := by
          rw [hT]; ring
        linarith [show 0 ≤ (2*y^3 - 4*y^2*(w+9/4))^2/40000 by positivity]
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 32*y^4 by positivity)
      have h5 := mul_le_mul_of_nonneg_left hw8 (show 0 ≤ 64*y^6 by positivity)
      have h6 : 0 ≤ y^6*w := by positivity
      linarith
    refine (div_le_div_of_nonneg_right (hsq le_rfl hpq.le le_rfl) (by linarith)).trans ?_
    rw [hqp, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ b^2*l^4 by positivity)
    linarith
  · rw [loss_two f X hpq]
    refine (two_bins hf X hpq c).trans ?_
    have hwy : y^2 < w := by
      rw [hqp, not_le] at h; exact lt_of_mul_lt_mul_right h hl.le
    have hyy : y ≤ y^2 := by nlinarith
    have e1 := hsq (u := p) (v := (p+q)/2) le_rfl (by linarith) (by linarith)
    have e2 := hsq (u := (p+q)/2) (v := q) (by linarith) (by linarith) le_rfl
    have h1 : T ≤ 7/200*(y^2*w) := by
      have a1 : y^3 ≤ y^2*w := by
        have := mul_le_mul_of_nonneg_left (hyy.trans hwy.le) (sq_nonneg y); linarith
      have a2 : y^2*(9/4) ≤ y^2*(w/4) := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg y)
      rw [hT]; linarith
    have h2 : b*l^2*(w^2/8) ≤ prim f q - 2*prim f ((p+q)/2) + prim f p := by
      have a1 := (abs_le.mp hs).1
      rw [hqp] at a1
      have a2 : 32*y^3 ≤ w^2 := by
        have : y^2*y^2 ≤ w*w := mul_self_le_mul_self (sq_nonneg y) hwy.le
        have : 32*y^3 ≤ y*y^3 := mul_le_mul_of_nonneg_right hy (by positivity)
        linarith
      have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ b*l^2 by positivity)
      linarith
    have h3 : (b*l^2*(w^2/8))^2 ≤ (prim f q - 2*prim f ((p+q)/2) + prim f p)^2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have h4 : 4*(b*l^2*T)^2 ≤ (b*l^2*(w^2/8))^2 := by
      have a1 : 2*T ≤ w^2/8 := by
        have := mul_le_mul_of_nonneg_right hwy.le hw0.le
        linarith
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left a1
        (show 0 ≤ b*l^2 by positivity)) 2
      linarith
    have h5 : 2*(massErr f X p ((p+q)/2) ^ 2 + massErr f X ((p+q)/2) q ^ 2)/(q-p) ≤
        (prim f q - 2*prim f ((p+q)/2) + prim f p)^2/(q-p) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h6 : 0 ≤ y^6/40*(b^2*l^3) := by positivity
    linarith

/-! ### The window -/

/-- The density f has a bump with sign s at x, and the count errors of the sample around x are
small. K is the value of the linear part at x. -/
structure Window (f : ℝ → ℝ) (X : Fin n → ℝ) (x l b y K : ℝ) (s : Bool) : Prop where
  cont : Continuous f
  l0 : 0 < l
  b0 : 0 < b
  y32 : 32 ≤ y
  x0 : 0 ≤ x
  x1 : x + 5*l ≤ 1
  shape : ∀ t, x - l/4 ≤ t → t ≤ x + 9/4*l → 0 ≤ t →
    f t = K + b*(t-x) + (if s then 1 else -1)*(y^3*b*l*bump ((t-x)/l))
  second : ∀ p q, 0 ≤ p → p ≤ q → q ≤ 1 →
    |prim f q - 2*prim f ((p+q)/2) + prim f p - b*(q-p)^2/4| ≤ 4*y^3*(b*l^2)
  tube : ∀ t, 0 ≤ t → t ≤ 1 → t ≤ x ∨ x + 2*l ≤ t ∨ s = true →
    |(leftCDF X t - prim f t) - (leftCDF X x - prim f x)| ≤
      b*l^2*((y^3 + 2*y^2*(|t-x|/l))/200)

variable {K : ℝ} {s : Bool}

/-- Count errors between two points outside the bump. -/
theorem Window.err (W : Window f X x l b y K s) {u v r : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (h1 : u ≤ x ∨ x + 2*l ≤ u ∨ s = true) (h2 : v ≤ x ∨ x + 2*l ≤ v ∨ s = true)
    (r1 : |u-x| ≤ r*l) (r2 : |v-x| ≤ r*l) :
    |massErr f X u v| ≤ b*l^2*((2*y^3 + 4*y^2*r)/200) := by
  have hl := W.l0
  have hb := W.b0
  have e : massErr f X u v = ((leftCDF X v - prim f v) - (leftCDF X x - prim f x)) -
      ((leftCDF X u - prim f u) - (leftCDF X x - prim f x)) := by
    rw [massErr, sampleMass_eq X huv]; ring
  have a1 := W.tube u hu (huv.trans hv) h1
  have a2 := W.tube v (hu.trans huv) hv h2
  have b1 : |u-x|/l ≤ r := (div_le_iff₀ hl).mpr r1
  have b2 : |v-x|/l ≤ r := (div_le_iff₀ hl).mpr r2
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add a2 a1).trans ?_)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left b1 (sq_nonneg y)
  have := mul_le_mul_of_nonneg_left b2 (sq_nonneg y)
  linarith

/-- The new end of the window on the left, and the bins to the left of it. -/
def leftEnd (l x a : ℝ) : ℝ := if x - l/4 ≤ a then a else x - l/8
def leftBins (y l x a : ℝ) : Bins := if x - l/4 ≤ a then ∅ else pieceBins y l a (x - l/8)

/-- The new end of the window on the right, and the bins to the right of it. -/
def rightEnd (l x e : ℝ) : ℝ := if e ≤ x + 9/4*l then e else x + 17/8*l
def rightBins (y l x e : ℝ) : Bins :=
  if e ≤ x + 9/4*l then ∅ else pieceBins y l (x + 17/8*l) e

/-- The bins inside the window. -/
def midBins (l x u v : ℝ) (s : Bool) : Bins := if s then {(u,x+l), (x+l,v)} else {(u,v)}

/-- The new bins between the knots a and e. -/
def newBins (y l x a e : ℝ) (s : Bool) : Bins :=
  leftBins y l x a ∪ midBins l x (leftEnd l x a) (rightEnd l x e) s ∪ rightBins y l x e

theorem left_patch (hl : 0 < l) {a : ℝ} (h1 : a ≤ x) :
    x - l/4 ≤ leftEnd l x a ∧ leftEnd l x a ≤ x ∧ a ≤ leftEnd l x a ∧
      Patch (fun _ => True) a (leftEnd l x a) (leftBins y l x a) := by
  unfold leftEnd leftBins
  split_ifs with h
  · exact ⟨h, h1, le_rfl, empty_patch _⟩
  · push Not at h
    exact ⟨by linarith, by linarith, by linarith, piece_patch (by linarith)⟩

theorem right_patch (hl : 0 < l) {e : ℝ} (h1 : x + 2*l ≤ e) :
    x + 2*l ≤ rightEnd l x e ∧ rightEnd l x e ≤ x + 9/4*l ∧ rightEnd l x e ≤ e ∧
      Patch (fun _ => True) (rightEnd l x e) e (rightBins y l x e) := by
  unfold rightEnd rightBins
  split_ifs with h
  · exact ⟨h1, h, le_rfl, empty_patch _⟩
  · push Not at h
    exact ⟨by linarith, by linarith, by linarith, piece_patch (by linarith)⟩

theorem mid_patch (hl : 0 < l) {u v : ℝ} (hu : u ≤ x) (hv : x + 2*l ≤ v) (s : Bool) :
    Patch (fun _ => True) u v (midBins l x u v s) := by
  unfold midBins
  split_ifs
  · exact (bin_patch (show u < x+l by linarith)).append (bin_patch (show x+l < v by linarith))
      (by linarith) (by linarith)
  · exact bin_patch (by linarith)

theorem new_patch (hl : 0 < l) {a e : ℝ} (ha : a ≤ x) (he : x + 2*l ≤ e) (s : Bool) :
    Patch (fun _ => True) a e (newBins y l x a e s) := by
  obtain ⟨-, a2, a3, a4⟩ := left_patch (y := y) hl ha
  obtain ⟨b1, -, b3, b4⟩ := right_patch (y := y) hl he
  exact (a4.append (mid_patch hl a2 b1 s) a3 (by linarith)).append b4 (by linarith) b3

theorem Window.left (W : Window f X x l b y K s) {a : ℝ} (h0 : 0 ≤ a) (c : ℝ) :
    lossOf f X (leftBins y l x a) ≤
      (∫ t in a..leftEnd l x a, (f t - c)^2) + y^6/40*(b^2*l^3) := by
  have hl := W.l0
  have hb := W.b0
  have hy := W.y32
  have hx := W.x1
  unfold leftEnd leftBins
  split_ifs with h
  · simp only [lossOf, Finset.sum_empty, intervalIntegral.integral_same, zero_add]; positivity
  · push Not at h
    refine piece_loss W.cont hl hb hy (by linarith)
      (W.second _ _ h0 (by linarith) (by linarith)) (fun u v hu huv hv => ?_) c
    have e : ((x - l/8 - a)/l + 9/4)*l = x - l/8 - a + 9/4*l := by field_simp
    refine W.err (h0.trans hu) huv (by linarith) (.inl (by linarith)) (.inl (by linarith)) ?_ ?_
    · rw [e, abs_le]; constructor <;> linarith
    · rw [e, abs_le]; constructor <;> linarith

theorem Window.right (W : Window f X x l b y K s) {e : ℝ} (h1 : e ≤ 1) (c : ℝ) :
    lossOf f X (rightBins y l x e) ≤
      (∫ t in rightEnd l x e..e, (f t - c)^2) + y^6/40*(b^2*l^3) := by
  have hl := W.l0
  have hb := W.b0
  have hy := W.y32
  have hx := W.x0
  unfold rightEnd rightBins
  split_ifs with h
  · simp only [lossOf, Finset.sum_empty, intervalIntegral.integral_same, zero_add]; positivity
  · push Not at h
    refine piece_loss W.cont hl hb hy (by linarith)
      (W.second _ _ (by linarith) (by linarith) h1) (fun u v hu huv hv => ?_) c
    have e' : ((e - (x + 17/8*l))/l + 9/4)*l = e - (x + 17/8*l) + 9/4*l := by field_simp
    refine W.err (by linarith) huv (by linarith) (.inr (.inl (by linarith)))
      (.inr (.inl (by linarith))) ?_ ?_
    · rw [e', abs_le]; constructor <;> linarith
    · rw [e', abs_le]; constructor <;> linarith

/-- The squared distance to a constant plus the bump, in local units. -/
theorem local_sq {g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hl : 0 < l)
    {u v : ℝ} (hu : -(1/4) ≤ u) (huv : u ≤ v) (hv : v ≤ 9/4) {c : ℝ}
    (h : ∀ t ∈ Icc (x+u*l) (x+v*l), f t - c = b*(t-x) + y^3*b*l*g ((t-x)/l)) :
    ∫ t in (x+u*l)..(x+v*l), (f t - c)^2 ≤
      (21/20*y^6*(∫ r in u..v, g r^2) + 126*(v-u))*(b^2*l^3) := by
  have h1 := intervalIntegral.integral_mono_on (μ := volume)
    (show x+u*l ≤ x+v*l by linarith [mul_le_mul_of_nonneg_right huv hl.le])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (u := fun t =>
      (fun r => b^2*l^2*(21/20*y^6*g r^2 + 126)) ((t-x)/l)) (by fun_prop) _ _)
    (f := fun t => (f t - c)^2) fun t ht => by
      simp only [h t ht]
      set r := (t-x)/l with hr
      have e : t - x = r*l := by rw [hr]; field_simp
      have hr1 : u ≤ r := by rw [hr, le_div_iff₀ hl]; linarith [ht.1]
      have hr2 : r ≤ v := by rw [hr, div_le_iff₀ hl]; linarith [ht.2]
      have hr3 : r^2 ≤ 6 := by nlinarith
      have h2 : (r + y^3*g r)^2 ≤ 21/20*y^6*g r^2 + 126 := by
        nlinarith [sq_nonneg (20*r - y^3*g r)]
      rw [e]
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ b^2*l^2 by positivity)
      refine le_trans (le_of_eq ?_) this
      ring
  rw [int_scale (fun r => b^2*l^2*(21/20*y^6*g r^2 + 126)) hl] at h1
  refine h1.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem int_bump_out (hp : p ≤ 0) (hq : 2 ≤ q) : ∫ r in p..q, bump r^2 = 12/5 := by
  have hi (r s : ℝ) : IntervalIntegrable (fun r => bump r^2) volume r s :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi p 0) (hi 0 q),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 2) (hi 2 q), int_bump_sq]
  have e1 : ∫ r in p..0, bump r^2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun r hr => by
      rw [uIcc_of_le hp] at hr; simp [bump_of_le hr.2]]
    simp
  have e2 : ∫ r in (2:ℝ)..q, bump r^2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun r hr => by
      rw [uIcc_of_le hq] at hr; simp [bump_of_ge hr.1]]
    simp
  rw [e1, e2]; ring

/-- **The new bins in the window** follow the bump if its sign is +, and ignore it otherwise. -/
theorem Window.mid (W : Window f X x l b y K s) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : x - l/4 ≤ u)
    (hu2 : u ≤ x) (hv1 : x + 2*l ≤ v) (hv2 : v ≤ x + 9/4*l) :
    lossOf f X (midBins l x u v s) ≤ (if s then 17/20 else 51/20)*y^6*(b^2*l^3) := by
  have hl := W.l0
  have hb := W.b0
  have hy := W.y32
  have hy0 : 0 < y := by linarith
  have hx1 := W.x1
  have hy6 : 32^6 ≤ y^6 := pow_le_pow_left₀ (by norm_num) hy 6
  have hU : 0 < b^2*l^3 := by positivity
  let p := (u-x)/l
  let q := (v-x)/l
  have ep : x + p*l = u := by simp only [p]; field_simp; ring
  have eq : x + q*l = v := by simp only [q]; field_simp; ring
  have hp1 : -(1/4) ≤ p := by simp only [p]; rw [le_div_iff₀ hl]; linarith
  have hp2 : p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le
  have hq1 : 2 ≤ q := by simp only [q]; rw [le_div_iff₀ hl]; linarith
  have hq2 : q ≤ 9/4 := by simp only [q]; rw [div_le_iff₀ hl]; linarith
  have hchg {r t : ℝ} (hr : u ≤ r) (hrt : r + l ≤ t) (ht : t ≤ v)
      (h1 : r ≤ x ∨ x + 2*l ≤ r ∨ s = true) (h2 : t ≤ x ∨ x + 2*l ≤ t ∨ s = true) :
      massErr f X r t ^ 2/(t-r) ≤ y^6/6400*(b^2*l^3) := by
    have a := W.err (hu0.trans hr) (show r ≤ t by linarith) (show t ≤ 1 by linarith) h1 h2
      (r := 9/4) (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
    have a1 : |massErr f X r t| ≤ b*l^2*(y^3/80) := by
      refine a.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have := mul_le_mul_of_nonneg_right hy (sq_nonneg y)
      have := pow_pos hy0 3
      linarith
    have a2 : massErr f X r t ^ 2 ≤ (b*l^2*(y^3/80))^2 :=
      sq_le_sq' (abs_le.mp a1).1 (abs_le.mp a1).2
    rw [div_le_iff₀ (by linarith)]
    have a3 := mul_le_mul_of_nonneg_left (show l ≤ t - r by linarith)
      (show 0 ≤ y^6/6400*(b^2*l^3) by positivity)
    refine a2.trans (le_trans (le_of_eq ?_) a3)
    ring
  unfold midBins
  cases hs : s with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [loss_bin]
    refine (one_bin W.cont X (by linarith) K).trans ?_
    have h1 := hchg le_rfl (show u + l ≤ v by linarith) le_rfl (.inl hu2) (.inr (.inl hv1))
    have h2 := local_sq (x := x) (y := y) (b := b) (g := fun r => -bump r) W.cont (by fun_prop) hl
      hp1 (show p ≤ q by linarith) hq2 (c := K) fun t ht => by
        rw [ep, eq] at ht
        rw [W.shape t (by linarith [ht.1]) (by linarith [ht.2]) (hu0.trans ht.1), hs]
        simp only [Bool.false_eq_true, ite_false]; ring
    rw [ep, eq] at h2
    simp only [neg_sq] at h2
    rw [int_bump_out hp2 hq1] at h2
    have h4 : 21/20*y^6*(12/5) + 126*(q-p) + y^6/6400 ≤ 51/20*y^6 := by linarith
    have := mul_le_mul_of_nonneg_right h4 hU.le
    linarith
  | true =>
    simp only [ite_true]
    have hlx : u < x + l := by linarith
    have hlv : x + l < v := by linarith
    have e0 : lossOf f X {(u,x+l), (x+l,v)} =
        binLossOf f X u (x+l) + binLossOf f X (x+l) v := by
      rw [lossOf, Finset.sum_pair]
      intro h'; have := congrArg Prod.fst h'; simp only at this; linarith
    rw [e0]
    have h1 := hchg le_rfl (show u + l ≤ x + l by linarith) hlv.le (.inl hu2) (.inr (.inr hs))
    have h2 := hchg hlx.le (show x + l + l ≤ v by linarith) le_rfl (.inr (.inr hs))
      (.inr (.inl hv1))
    have h3 := one_bin W.cont X hlx (K + 4/5*(y^3*b*l))
    have h4 := one_bin W.cont X hlv (K - 4/5*(y^3*b*l))
    have h5 := local_sq (x := x) (y := y) (b := b) (g := fun r => bump r - 4/5) W.cont
      (by fun_prop) hl hp1 (show p ≤ 1 by linarith) (by norm_num)
      (c := K + 4/5*(y^3*b*l)) fun t ht => by
        rw [ep, one_mul] at ht
        rw [W.shape t (by linarith [ht.1]) (by linarith [ht.2]) (hu0.trans ht.1), hs]
        simp only [ite_true]; ring
    have h6 := local_sq (x := x) (y := y) (b := b) (g := fun r => bump r + 4/5) W.cont
      (by fun_prop) hl (by norm_num) (show 1 ≤ q by linarith) hq2
      (c := K - 4/5*(y^3*b*l)) fun t ht => by
        rw [eq, one_mul] at ht
        rw [W.shape t (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1]), hs]
        simp only [ite_true]; ring
    rw [ep, one_mul] at h5
    rw [eq, one_mul] at h6
    have h7 := int_left hp1 hp2
    have h8 := int_right hq1 hq2
    have h9 : (21/20*y^6*(∫ r in p..1, (bump r - 4/5)^2) + 126*(1-p)) +
        (21/20*y^6*(∫ r in (1:ℝ)..q, (bump r + 4/5)^2) + 126*(q-1)) + y^6/6400 + y^6/6400 ≤
        17/20*y^6 := by
      have := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 21/20*y^6 by positivity)
      have := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 21/20*y^6 by positivity)
      linarith
    have := mul_le_mul_of_nonneg_right h9 hU.le
    linarith

/-- **The new bins between two knots.** The old histogram is any function that is constant on the
left and on the right of the bump. -/
theorem Window.new (W : Window f X x l b y K s) {a e : ℝ} (ha : 0 ≤ a) (hax : a ≤ x)
    (he : x + 2*l ≤ e) (he1 : e ≤ 1) {H : ℝ → ℝ} {c₁ c₂ : ℝ} (h1 : ∀ t ∈ Ico a x, H t = c₁)
    (h2 : ∀ t ∈ Ico (x+2*l) e, H t = c₂)
    (hi : IntervalIntegrable (fun t => (H t - f t)^2) volume a e)
    (hbad : (if s then 3/2 else 3)*y^6*(b^2*l^3) ≤ ∫ t in x..(x+2*l), (H t - f t)^2) :
    lossOf f X (newBins y l x a e s) ≤ (∫ t in a..e, (H t - f t)^2) - y^6/5*(b^2*l^3) := by
  have hl := W.l0
  have hU : 0 < b^2*l^3 := by have := W.b0; positivity
  have hy : 0 < y := by linarith [W.y32]
  obtain ⟨a1, a2, a3, a4⟩ := left_patch (y := y) hl hax
  obtain ⟨b1, b2, b3, b4⟩ := right_patch (y := y) hl he
  have m2 := W.mid (ha.trans a3) a1 a2 b1 b2
  have f1 := W.left ha c₁
  have f2 := W.right he1 c₂
  have m1 := mid_patch hl a2 b1 s
  set u := leftEnd l x a
  set v := rightEnd l x e
  have huv : u ≤ v := by linarith
  rw [newBins, (a4.append m1 a3 huv).lossOf_append b4, a4.lossOf_append m1]
  have hsub {r t : ℝ} (hr : a ≤ r) (hrt : r ≤ t) (ht : t ≤ e) :
      IntervalIntegrable (fun t => (H t - f t)^2) volume r t := hi.mono_set (by
    rw [uIcc_of_le hrt, uIcc_of_le (hr.trans (hrt.trans ht))]; exact Icc_subset_Icc hr ht)
  have heq {r t c : ℝ} (hrt : r ≤ t) (h : ∀ z ∈ Ico r t, H z = c) :
      ∫ z in r..t, (f z - c)^2 = ∫ z in r..t, (H z - f z)^2 := by
    rw [intervalIntegral.integral_of_le hrt, intervalIntegral.integral_of_le hrt,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun z hz => ?_
    simp only [h z hz]; ring
  rw [heq a3 fun z hz => h1 z ⟨hz.1, hz.2.trans_le a2⟩] at f1
  rw [heq b3 fun z hz => h2 z ⟨b1.trans hz.1, hz.2⟩] at f2
  have g1 := intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl a3 (huv.trans b3))
    (hsub a3 huv b3)
  have g2 := intervalIntegral.integral_add_adjacent_intervals
    (hsub le_rfl (a3.trans huv) b3) (hsub (a3.trans huv) b3 le_rfl)
  have g3 := intervalIntegral.integral_mono_interval a2 (show x ≤ x + 2*l by linarith) b1
    (Eventually.of_forall fun t => sq_nonneg (H t - f t)) (hsub a3 huv b3)
  have g4 : (if s then 17/20 else 51/20)*y^6*(b^2*l^3) + y^6/4*(b^2*l^3) ≤
      (if s then 3/2 else 3)*y^6*(b^2*l^3) := by
    have : 0 < y^6*(b^2*l^3) := by positivity
    cases s <;> simp <;> linarith
  linarith

/-- The old histogram is far from one of the two densities. -/
theorem far (hl : 0 < l) (hb : 0 < b) (hy : 0 < y) {G : ℝ → ℝ}
    (hG : IntervalIntegrable G volume x (x+2*l))
    (hG2 : IntervalIntegrable (fun t => G t^2) volume x (x+2*l)) : ∃ s : Bool,
    (if s then 3/2 else 3)*y^6*(b^2*l^3) ≤
      ∫ t in x..(x+2*l), (G t - (if s then 1 else -1)*(y^3*b*l*bump ((t-x)/l)))^2 := by
  let φ (t : ℝ) := y^3*b*l*bump ((t-x)/l)
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hi (r : ℝ) : IntervalIntegrable (fun t => (G t - r*φ t)^2) volume x (x+2*l) := by
    have e : (fun t => (G t - r*φ t)^2) = fun t => G t^2 - 2*r*(φ t*G t) + r^2*φ t^2 := by
      ext t; ring
    rw [e]
    exact (hG2.sub ((hG.continuousOn_mul hφ.continuousOn).const_mul _)).add
      (((hφ.pow 2).intervalIntegrable _ _).const_mul _)
  have h1 : 4*∫ t in x..(x+2*l), φ t^2 ≤ 3*(∫ t in x..(x+2*l), (G t - 1*φ t)^2) +
      3/2*∫ t in x..(x+2*l), (G t - -1*φ t)^2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hi 1).const_mul 3) ((hi (-1)).const_mul (3/2))]
    refine intervalIntegral.integral_mono_on (by linarith)
      (((hφ.pow 2).intervalIntegrable _ _).const_mul _)
      (((hi 1).const_mul 3).add ((hi (-1)).const_mul (3/2))) fun t _ => ?_
    nlinarith [sq_nonneg (2*(G t - 1*φ t) + (G t - -1*φ t))]
  have h2 : ∫ t in x..(x+2*l), φ t^2 = 12/5*(y^6*(b^2*l^3)) := by
    have := int_scale (fun r => (y^3*b*l*bump r)^2) hl x 0 2
    simp only [zero_mul, add_zero, mul_pow (y^3*b*l), intervalIntegral.integral_const_mul,
      int_bump_sq] at this
    simp only [φ, mul_pow (y^3*b*l), intervalIntegral.integral_const_mul]
    rw [this]; ring
  have h3 : 0 < y^6*(b^2*l^3) := by positivity
  by_contra! h
  have a := h true
  have a' := h false
  simp only [ite_true, Bool.false_eq_true, ite_false] at a a'
  rw [h2] at h1
  change ∫ t in x..(x+2*l), (G t - 1*φ t)^2 < _ at a
  change ∫ t in x..(x+2*l), (G t - -1*φ t)^2 < _ at a'
  linarith

/-- **One window.** Let P be any partition. For one of the two signs s there is a new partition that
is better by a fixed amount for every density that has the sign s at x and for which the sample has
small count errors around x. -/
theorem repair (hl : 0 < l) (hb : 0 < b) (hy : 0 < y) (hx0 : 0 ≤ x) (hx1 : x + 5*l ≤ 1) (K : ℝ)
    (X : Fin n → ℝ) (hP : FreePartition P) : ∃ s, ∃ Q, FreePartition Q ∧
      ∀ f, Window f X x l b y K s → lossOf f X Q ≤ lossOf f X P - y^6/5*(b^2*l^3) := by
  obtain ⟨d, hd, hdx⟩ := hP.covers x ⟨hx0, by linarith⟩
  obtain ⟨d', hd', hdx'⟩ := hP.covers (x+2*l) ⟨by linarith, by linarith⟩
  obtain ⟨k1, -, -⟩ := bin_knots hP hd
  obtain ⟨-, k3, -⟩ := bin_knots hP hd'
  have he := hdx'.2.le
  have he1 := (hP.proper _ hd').2.2
  have hsub : uIcc x (x+2*l) ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx0 (by linarith)
  have hG0 := (hP.histogram_integrable X).mono_set hsub
  have hG1 := ((hP.integrate X (fun c t => (c - (K + b*(t-x)))^2) fun _ => by fun_prop).1).mono_set
    hsub
  obtain ⟨s, hs⟩ := far (y := y) hl hb hy
    (hG0.sub (Continuous.intervalIntegrable (u := fun t => K + b*(t-x)) (by fun_prop) _ _)) hG1
  have ha0 := (hP.proper _ hd).1
  have hae : d.1 < d'.2 := by linarith [hdx.1]
  obtain ⟨r1, r2⟩ := swap_free (n := n) hP ha0 hae.le he1 k1 k3 (new_patch (y := y) hl hdx.1 he s)
  refine ⟨s, _, r1, fun f W => ?_⟩
  have key := W.new ha0 hdx.1 he he1 (H := histogram X P)
    (fun t ht => hP.histogram_eq X hd ⟨ht.1, ht.2.trans hdx.2⟩)
    (fun t ht => hP.histogram_eq X hd' ⟨hdx'.1.trans ht.1, ht.2⟩)
    (SharpRisk.hist_err_int W.cont X hP ha0 hae.le he1) (hs.trans_eq (by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      rw [W.shape t (by linarith [ht.1]) (by linarith [ht.2]) (hx0.trans ht.1)]
      ring))
  rw [r2, hP.inside_lossOf W.cont X ha0 hae he1 k1 k3]
  linarith

end OracleCount.NoUniform
