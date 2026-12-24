module

public import MenuStrict.Local
import Mathlib.Tactic

/-! # The path that forces the partition

`tent x y` is the distance to the ends of [x,y], and zero outside. The path `tents H` is H times the
sum of the four tents of a partition x0 < … < x4: it is high at every point that is not near one of
the five points. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.MenuStrict
open HaarRisk CountGap

def tent (x y t : ℝ) : ℝ := max 0 (min (t-x) (y-t))

theorem tent_nonneg (x y t : ℝ) : 0 ≤ tent x y t := le_max_left _ _

theorem tent_left {x y t : ℝ} (h : t ≤ x) : tent x y t = 0 :=
  max_eq_left ((min_le_left _ _).trans (by linarith))

theorem tent_right {x y t : ℝ} (h : y ≤ t) : tent x y t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem le_tent {x y t e : ℝ} (h1 : x+e ≤ t) (h2 : t ≤ y-e) : e ≤ tent x y t :=
  (le_min (by linarith) (by linarith)).trans (le_max_right _ _)

theorem tent_le_left {x y t e : ℝ} (he : 0 ≤ e) (h : t ≤ x+e) : tent x y t ≤ e :=
  max_le he ((min_le_left _ _).trans (by linarith))

theorem tent_le_right {x y t e : ℝ} (he : 0 ≤ e) (h : y-e ≤ t) : tent x y t ≤ e :=
  max_le he ((min_le_right _ _).trans (by linarith))

theorem tent_shift (c x y t : ℝ) : tent (x-c) (y-c) (t-c) = tent x y t := by
  unfold tent; congr 2 <;> ring

def tents (H x0 x1 x2 x3 x4 t : ℝ) : ℝ :=
  H*(tent x0 x1 t + tent x1 x2 t + tent x2 x3 t + tent x3 x4 t)

variable {S : Finset ℝ} {H e δ x0 x1 x2 x3 x4 t : ℝ}

theorem tents_shift (c : ℝ) : tents H (x0-c) (x1-c) (x2-c) (x3-c) (x4-c) (t-c) =
    tents H x0 x1 x2 x3 x4 t := by simp only [tents, tent_shift]

section
variable (hP : Pts S e x0 x1 x2 x3 x4)
include hP

theorem tents_out (h : t ≤ x0 ∨ x4 ≤ t) : tents H x0 x1 x2 x3 x4 t = 0 := by
  have := hP.pos; have := hP.h01; have := hP.h12; have := hP.h23; have := hP.h34
  rcases h with h | h
  · simp only [tents]
    rw [tent_left h, tent_left (by linarith), tent_left (by linarith), tent_left (by linarith)]
    ring
  · simp only [tents]
    rw [tent_right (y := x4) h, tent_right (by linarith), tent_right (by linarith),
      tent_right (by linarith)]
    ring

theorem tents_bad (hH : 0 ≤ H) (h : Bad e x0 x1 x2 x3 x4 t) : H*e ≤ tents H x0 x1 x2 x3 x4 t := by
  have he := hP.pos; have := hP.h01; have := hP.h12; have := hP.h23; have := hP.h34
  obtain ⟨h0, h4, h1, h2, h3⟩ := h
  refine mul_le_mul_of_nonneg_left ?_ hH
  have n0 := tent_nonneg x0 x1 t
  have n1 := tent_nonneg x1 x2 t
  have n2 := tent_nonneg x2 x3 t
  have n3 := tent_nonneg x3 x4 t
  rcases le_abs'.1 h1 with a | a
  · linarith [le_tent (x := x0) (y := x1) (t := t) h0 (by linarith)]
  rcases le_abs'.1 h2 with b | b
  · linarith [le_tent (x := x1) (y := x2) (t := t) (e := e) (by linarith) (by linarith)]
  rcases le_abs'.1 h3 with c | c
  · linarith [le_tent (x := x2) (y := x3) (t := t) (e := e) (by linarith) (by linarith)]
  · linarith [le_tent (x := x3) (y := x4) (t := t) (e := e) (by linarith) (by linarith)]

/-- The path is small near the five points. -/
theorem tents_near (hH : 0 ≤ H) (hδ : 0 ≤ δ) (_ : δ ≤ e)
    (h : |t-x0| ≤ δ ∨ |t-x1| ≤ δ ∨ |t-x2| ≤ δ ∨ |t-x3| ≤ δ ∨ |t-x4| ≤ δ) :
    |tents H x0 x1 x2 x3 x4 t| ≤ 4*H*δ := by
  have he := hP.pos; have := hP.h01; have := hP.h12; have := hP.h23; have := hP.h34
  have n0 := tent_nonneg x0 x1 t
  have n1 := tent_nonneg x1 x2 t
  have n2 := tent_nonneg x2 x3 t
  have n3 := tent_nonneg x3 x4 t
  rw [tents, abs_of_nonneg (mul_nonneg hH (by positivity))]
  have key : tent x0 x1 t ≤ δ ∧ tent x1 x2 t ≤ δ ∧ tent x2 x3 t ≤ δ ∧ tent x3 x4 t ≤ δ := by
    have L (x y : ℝ) (h : t ≤ x+δ) : tent x y t ≤ δ := tent_le_left hδ h
    have R (x y : ℝ) (h : y-δ ≤ t) : tent x y t ≤ δ := tent_le_right hδ h
    rcases h with h | h | h | h | h <;> have h := abs_le.1 h
    · exact ⟨L _ _ (by linarith), L _ _ (by linarith), L _ _ (by linarith), L _ _ (by linarith)⟩
    · exact ⟨R _ _ (by linarith), L _ _ (by linarith), L _ _ (by linarith), L _ _ (by linarith)⟩
    · exact ⟨R _ _ (by linarith), R _ _ (by linarith), L _ _ (by linarith), L _ _ (by linarith)⟩
    · exact ⟨R _ _ (by linarith), R _ _ (by linarith), R _ _ (by linarith), L _ _ (by linarith)⟩
    · exact ⟨R _ _ (by linarith), R _ _ (by linarith), R _ _ (by linarith), R _ _ (by linarith)⟩
  calc _ ≤ H*(4*δ) := mul_le_mul_of_nonneg_left (by linarith [key.1, key.2.1, key.2.2.1, key.2.2.2]) hH
    _ = _ := by ring

end

/-! ### The lower bound -/

theorem cube_low {x e : ℝ} (he : 0 ≤ e) (h : 2*e ≤ x) (h1 : x ≤ 1) : x^3 - 6*e ≤ (x-2*e)^3 := by
  have : (x-2*e)^3 = x^3 - 6*e*x^2 + 12*e^2*x - 8*e^3 := by ring
  have h2 : x^2 ≤ 1 := by nlinarith
  have h3 : 8*e^3 ≤ 12*e^2*x := by nlinarith [mul_nonneg (sq_nonneg e) (by linarith : 0 ≤ 12*x-8*e)]
  rw [this]; nlinarith

/-- The bias of the partition. -/
def bias (x0 x1 x2 x3 x4 : ℝ) : ℝ := ((x1-x0)^3 + (x2-x1)^3 + (x3-x2)^3 + (x4-x3)^3)/12

/-- The gaps if there is no knot near x2, and the gaps if there is none near x3. -/
def gl (two : Bool) (e x0 x1 x2 x3 : ℝ) : Fin 3 → ℝ :=
  bif two then ![x0+e, x1+e, x3+e] else ![x0+e, x1+e, x2+e]
def gr (two : Bool) (e x1 x2 x3 x4 : ℝ) : Fin 3 → ℝ :=
  bif two then ![x1-e, x3-e, x4-e] else ![x1-e, x2-e, x4-e]

section
variable {S' : Finset ℝ} {B : ℝ → ℝ} {a b z ρ : ℝ} (hP : Pts S e x0 x1 x2 x3 x4)
include hP

theorem gap_order (two : Bool) :
    (∀ i, gl two e x0 x1 x2 x3 i < gr two e x1 x2 x3 x4 i) ∧
    gr two e x1 x2 x3 x4 0 ≤ gl two e x0 x1 x2 x3 1 ∧
    gr two e x1 x2 x3 x4 1 ≤ gl two e x0 x1 x2 x3 2 ∧
    (∀ i, x0 ≤ gl two e x0 x1 x2 x3 i) ∧ ∀ i, gr two e x1 x2 x3 x4 i ≤ x4 := by
  have := hP.pos; have := hP.h01; have := hP.h12; have := hP.h23; have := hP.h34
  refine ⟨fun i => ?_, ?_, ?_, fun i => ?_, fun i => ?_⟩ <;> cases two <;> (try fin_cases i) <;>
    simp [gl, gr] <;> linarith

theorem off_of (two : Bool) (h : ¬ Bad e x0 x1 x2 x3 x4 t) (h' : e ≤ |t - bif two then x2 else x3|) :
    Off (gl two e x0 x1 x2 x3) (gr two e x1 x2 x3 x4) t := by
  have := hP.pos; have := hP.h01; have := hP.h12; have := hP.h23; have := hP.h34
  have key : t ≤ x0+e ∨ (x1-e ≤ t ∧ t ≤ x1+e) ∨ (two = false ∧ x2-e ≤ t ∧ t ≤ x2+e) ∨
      (two = true ∧ x3-e ≤ t ∧ t ≤ x3+e) ∨ x4-e ≤ t := by
    rcases not_bad h with h | h | h | h | h
    · exact .inl h.le
    · have := abs_lt.1 h; exact .inr (.inl ⟨by linarith, by linarith⟩)
    · cases two
      · have := abs_lt.1 h; exact .inr (.inr (.inl ⟨rfl, by linarith, by linarith⟩))
      · exact absurd h' (not_le.2 h)
    · cases two
      · exact absurd h' (not_le.2 h)
      · have := abs_lt.1 h; exact .inr (.inr (.inr (.inl ⟨rfl, by linarith, by linarith⟩)))
    · exact .inr (.inr (.inr (.inr h.le)))
  intro i
  rcases key with h | h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
  · left; cases two <;> fin_cases i <;> simp [gl] <;> linarith
  · cases two <;> fin_cases i <;> simp [gl, gr] <;>
      first | (left; linarith [h.1, h.2]) | (right; linarith [h.1, h.2])
  · fin_cases i <;> simp [gl, gr] <;>
      first | (left; linarith [h.1, h.2]) | (right; linarith [h.1, h.2])
  · fin_cases i <;> simp [gl, gr] <;>
      first | (left; linarith [h.1, h.2]) | (right; linarith [h.1, h.2])
  · right; cases two <;> fin_cases i <;> simp [gr] <;> linarith

/-- The bias of three gaps is larger than that of the four bins. -/
theorem gap_sum (two : Bool) (ha : a ≤ x0) (hb : x4 ≤ b) (hl : x4-x0 ≤ 1)
    (h1 : ρ ≤ (x2-x1)*(x3-x2)*(x3-x1)/4) (h2 : ρ ≤ (x3-x2)*(x4-x3)*(x4-x2)/4) :
    bias x0 x1 x2 x3 x4 + ρ - 2*e ≤
      ∑ i, gapIn (gl two e x0 x1 x2 x3 i) (gr two e x1 x2 x3 x4 i) a b := by
  have he := hP.pos; have k1 := hP.h01; have k2 := hP.h12; have k3 := hP.h23; have k4 := hP.h34
  obtain ⟨-, -, -, o1, o2⟩ := gap_order hP two
  have g (i) : gapIn (gl two e x0 x1 x2 x3 i) (gr two e x1 x2 x3 x4 i) a b =
      (gr two e x1 x2 x3 x4 i - gl two e x0 x1 x2 x3 i)^3/12 := by
    unfold gapIn
    exact ite_eq_left ⟨ha.trans (o1 i), (o2 i).trans hb⟩
  rw [Fin.sum_univ_three, g, g, g, bias]
  have q {x y : ℝ} (h : x + 4*e < y) (h' : y - x ≤ 1) : (y-x)^3 - 6*e ≤ (y-e-(x+e))^3 := by
    have := cube_low (x := y-x) he.le (by linarith) h'
    rwa [show y-x-2*e = y-e-(x+e) by ring] at this
  cases two
  · have q1 := q k1 (by linarith)
    have q2 := q k2 (by linarith)
    have q3 := q (x := x2) (y := x4) (by linarith) (by linarith)
    have e3 : (x4-x2)^3 = (x3-x2)^3 + (x4-x3)^3 + 12*((x3-x2)*(x4-x3)*(x4-x2)/4) := by ring
    simp only [gl, gr, Bool.cond_false, Matrix.cons_val]
    linarith
  · have q1 := q k1 (by linarith)
    have q2 := q (x := x1) (y := x3) (by linarith) (by linarith)
    have q3 := q k4 (by linarith)
    have e3 : (x3-x1)^3 = (x2-x1)^3 + (x3-x2)^3 + 12*((x2-x1)*(x3-x2)*(x3-x1)/4) := by ring
    simp only [gl, gr, Bool.cond_true, Matrix.cons_val]
    linarith

variable (hs : ∀ p ∈ S', p ∈ Ioo (0:ℝ) 1) (ha : a ≤ x0) (hb : x4 ≤ b) (hl : x4-x0 ≤ 1)
  (h1 : ρ ≤ (x2-x1)*(x3-x2)*(x3-x1)/4) (h2 : ρ ≤ (x3-x2)*(x4-x3)*(x4-x2)/4)
  (hB : ∀ t, a < t → t < b → Bad e x0 x1 x2 x3 x4 t →
    1 ≤ (B t - B a)^2/(t-a) ∧ 1 ≤ (B b - B t)^2/(b-t))
include hs ha hb hl h1 h2 hB

/-- **The cost of a tree** around the partition. -/
theorem cost_one (T : Shape S') (hT : Ok (inMenu S) T a b) :
    min 1 (bias x0 x1 x2 x3 x4 + ρ - 2*e) ≤ treeCost B T a b := by
  have he := hP.pos; have := hP.h01; have := hP.h12; have := hP.h23; have := hP.h34
  have hab : a < b := by linarith
  by_cases hn : All (fun z => ¬ Bad e x0 x1 x2 x3 x4 z) T a b
  · refine (min_le_right _ _).trans ?_
    have key (two : Bool) (h : All (fun z => e ≤ |z - bif two then x2 else x3|) T a b) :
        bias x0 x1 x2 x3 x4 + ρ - 2*e ≤ treeCost B T a b := by
      obtain ⟨o1, o2, o3, -⟩ := gap_order hP two
      exact (gap_sum hP two ha hb hl h1 h2).trans (cost_gaps hs o1 o2 o3 T hab
        fun t ht => off_of hP two (hn t ht) (h t ht))
    rcases miss hP hs T hab (.inl (by linarith)) (by linarith) hT hn with h | h
    exacts [key true h, key false h]
  · unfold All at hn
    push Not at hn
    obtain ⟨t, ht, h⟩ := hn
    have hk := knots_in hs T hab t ht
    exact ((min_le_left _ _).trans (hB t hk.1 hk.2 h).1).trans (cost_left hs T hab ht)

/-- The same for two trees that meet inside. -/
theorem cost_two (T₁ T₂ : Shape S') (hz1 : a < z) (hz2 : z < b) (hT₁ : Ok (inMenu S) T₁ a z)
    (hT₂ : Ok (inMenu S) T₂ z b) :
    min 1 (bias x0 x1 x2 x3 x4 + ρ - 2*e) ≤ treeCost B T₁ a z + treeCost B T₂ z b := by
  have he := hP.pos; have := hP.h01; have := hP.h12; have := hP.h23; have := hP.h34
  have n1 := cost_nonneg (B := B) hs T₁ hz1
  have n2 := cost_nonneg (B := B) hs T₂ hz2
  by_cases hz : Bad e x0 x1 x2 x3 x4 z
  · linarith [min_le_left 1 (bias x0 x1 x2 x3 x4 + ρ - 2*e), (hB z hz1 hz2 hz).1,
      cost_ends (B := B) hs T₁ hz1]
  by_cases hn₁ : All (fun z => ¬ Bad e x0 x1 x2 x3 x4 z) T₁ a z
  · by_cases hn₂ : All (fun z => ¬ Bad e x0 x1 x2 x3 x4 z) T₂ z b
    · refine (min_le_right _ _).trans ?_
      have key (two : Bool) (h : All (fun z => e ≤ |z - bif two then x2 else x3|) T₁ a z ∧
          e ≤ |z - bif two then x2 else x3| ∧ All (fun z => e ≤ |z - bif two then x2 else x3|) T₂ z b) :
          bias x0 x1 x2 x3 x4 + ρ - 2*e ≤ treeCost B T₁ a z + treeCost B T₂ z b := by
        obtain ⟨o1, o2, o3, -⟩ := gap_order hP two
        refine (gap_sum hP two ha hb hl h1 h2).trans (le_trans ?_ (add_le_add
          (cost_gaps hs o1 o2 o3 T₁ hz1 fun t ht => off_of hP two (hn₁ t ht) (h.1 t ht))
          (cost_gaps hs o1 o2 o3 T₂ hz2 fun t ht => off_of hP two (hn₂ t ht) (h.2.2 t ht))))
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => gapIn_cut (o1 i) (off_of hP two hz h.2.1 i)
      have := miss_join hP hs hz1 hz2 (.inl (by linarith)) (by linarith) hT₁ hT₂ hn₁ hz hn₂
        (fun h => miss hP hs T₁ hz1 (.inl (by linarith)) h hT₁ hn₁)
        (fun h => miss hP hs T₂ hz2 h (by linarith) hT₂ hn₂)
      rcases this with h | h
      exacts [key true h, key false h]
    · unfold All at hn₂
      push Not at hn₂
      obtain ⟨t, ht, h⟩ := hn₂
      have hk := knots_in hs T₂ hz2 t ht
      linarith [min_le_left 1 (bias x0 x1 x2 x3 x4 + ρ - 2*e), (hB t (hz1.trans hk.1) hk.2 h).2,
        cost_right (B := B) hs T₂ hz2 ht]
  · unfold All at hn₁
    push Not at hn₁
    obtain ⟨t, ht, h⟩ := hn₁
    have hk := knots_in hs T₁ hz1 t ht
    linarith [min_le_left 1 (bias x0 x1 x2 x3 x4 + ρ - 2*e), (hB t hk.1 (hk.2.trans hz2) h).1,
      cost_left (B := B) hs T₁ hz1 ht]

end

end OracleCount.MenuStrict
