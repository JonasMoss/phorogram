module

public import NoUniform.Bump
public import SharpCount.LowerReplace
public import SharpRisk.Squares
import Mathlib.Tactic

/-! # Bins between two knots of a partition

The bins between two knots of a partition are replaced by others. A piece on which the density is
almost linear gets one bin or two equal ones. -/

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

end OracleCount.NoUniform
