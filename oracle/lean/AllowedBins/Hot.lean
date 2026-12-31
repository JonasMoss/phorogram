module
public import AllowedBins.Main
public import AllowedBins.Menus
import Mathlib.Tactic

/-! A tree with many short bins that hold far too many observations. Keep these hot bins, stop
everywhere else at width τ, and least squares gains more than the price of the extra bins. -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open Penalised CutTree
open scoped Classical

namespace CutTree

/-- The length of the longest branch. -/
def height : CutTree → ℕ
  | leaf => 0
  | node _ t u => max t.height u.height + 1

variable {η l r v : ℝ} {t s u : CutTree}

theorem sum_node {p : ℝ} (hη : 0 < η) (ht : (node p t u).Balanced η) (hlr : l < r)
    (F : ℝ × ℝ → ℝ) : ∑ e ∈ (node p t u).bins l r, F e =
      ∑ e ∈ t.bins l (l+p*(r-l)), F e + ∑ e ∈ u.bins (l+p*(r-l)) r, F e :=
  Finset.sum_union (bins_disjoint hη ht hlr)

theorem card_node {p : ℝ} (hη : 0 < η) (ht : (node p t u).Balanced η) (hlr : l < r) :
    ((node p t u).bins l r).card =
      (t.bins l (l+p*(r-l))).card + (u.bins (l+p*(r-l)) r).card :=
  Finset.card_union_of_disjoint (bins_disjoint hη ht hlr)

theorem hot_node {p : ℝ} (hη : 0 < η) (ht : (node p t u).Balanced η) (hlr : l < r)
    (hot : ℝ × ℝ → Prop) : (((node p t u).bins l r).filter hot).card =
      ((t.bins l (l+p*(r-l))).filter hot).card + ((u.bins (l+p*(r-l)) r).filter hot).card := by
  rw [bins, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (bins_disjoint hη ht hlr)

/-- A bin at the end of a long branch is short. -/
theorem height_width (hη : 0 < η) (hη1 : η ≤ 1) (ht : t.Balanced η) (hlr : l < r)
    (hv : ∀ e ∈ t.bins l r, v ≤ e.2-e.1) : v ≤ (1-η)^t.height*(r-l) := by
  induction t generalizing l r with
  | leaf => simpa [height] using hv (l,r) (Finset.mem_singleton_self _)
  | node p t u iht ihu =>
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    have hq : 0 ≤ 1-η := by linarith
    have hw := sub_pos.2 hlr
    have a := iht ht.2.1 h1 fun e he => hv e (Finset.mem_union_left _ he)
    have b := ihu ht.2.2 h2 fun e he => hv e (Finset.mem_union_right _ he)
    have step (k : ℕ) (q : ℝ) (hq2 : q ≤ 1-η) : (1-η)^k*(q*(r-l)) ≤ (1-η)^(k+1)*(r-l) := by
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq2 hw.le) (pow_nonneg hq k)
    rw [show l+p*(r-l)-l = p*(r-l) by ring] at a
    rw [show r-(l+p*(r-l)) = (1-p)*(r-l) by ring] at b
    rcases le_total t.height u.height with h | h
    · rw [height, max_eq_right h]; exact b.trans (step _ _ (by linarith [ht.1.1]))
    · rw [height, max_eq_left h]; exact a.trans (step _ _ (by linarith [ht.1.2]))

/-- Keep the hot bins and stop everywhere else as early as possible. -/
theorem keep_hot (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) (hot : ℝ × ℝ → Prop) :
    ∃ s, Prunes s t ∧ (∀ e ∈ t.bins l r, hot e → e ∈ s.bins l r) ∧
      (s.bins l r).card ≤ 1 + ((t.bins l r).filter hot).card*t.height := by
  induction t generalizing l r with
  | leaf => exact ⟨leaf, .stop _, fun e he _ => he, by simp [bins]⟩
  | node p t u iht ihu =>
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    obtain ⟨s, a1, a2, a3⟩ := iht ht.2.1 h1
    obtain ⟨s', b1, b2, b3⟩ := ihu ht.2.2 h2
    have hn := hot_node hη ht hlr hot
    rcases Nat.eq_zero_or_pos (((node p t u).bins l r).filter hot).card with h0 | h0
    · refine ⟨leaf, .stop _, fun e he hh => ?_, by simp [bins]⟩
      rw [Finset.card_eq_zero] at h0
      exact absurd (Finset.mem_filter.2 ⟨he, hh⟩) (h0 ▸ Finset.notMem_empty e)
    · have hb : (node p s s').Balanced η := ⟨ht.1, a1.balanced ht.2.1, b1.balanced ht.2.2⟩
      refine ⟨node p s s', .keep p a1 b1, fun e he hh => ?_, ?_⟩
      · rcases Finset.mem_union.1 he with he | he
        · exact Finset.mem_union_left _ (a2 e he hh)
        · exact Finset.mem_union_right _ (b2 e he hh)
      · rw [card_node hη hb hlr, height]
        rw [hn] at h0 ⊢
        have c1 := Nat.mul_le_mul_left (((t.bins l (l+p*(r-l))).filter hot).card)
          (le_max_left t.height u.height)
        have c2 := Nat.mul_le_mul_left (((u.bins (l+p*(r-l)) r).filter hot).card)
          (le_max_right t.height u.height)
        nlinarith

end CutTree

variable {n : ℕ} {X : Fin n → ℝ} {η l r τ v b : ℝ} {t s : CutTree}

/-- The squares around the height b. -/
theorem sum_excess (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) (b : ℝ) :
    ∑ e ∈ t.bins l r, (e.2-e.1)*(sampleHeight X e.1 e.2-b)^2 =
      ∑ e ∈ t.bins l r, (e.2-e.1)*sampleHeight X e.1 e.2^2 - 2*b*sampleMass X l r + b^2*(r-l) := by
  induction t generalizing l r with
  | leaf =>
    have hw := (sub_pos.2 hlr).ne'
    simp only [bins, Finset.sum_singleton, sampleHeight]
    field_simp; ring
  | node p t u iht ihu =>
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    rw [sum_node hη ht hlr, sum_node hη ht hlr, iht ht.2.1 h1, ihu ht.2.2 h2,
      ← sampleMass_split X h1.le h2.le]
    ring

/-- What is known about the sample and the tree t. Bins of width at least ητ have height at most b.
A hot bin is twice as high, and its square is worth at least 8G. -/
structure Heated (X : Fin n → ℝ) (η τ v b G : ℝ) (t : CutTree) (hot : ℝ × ℝ → Prop) (l r : ℝ) :
    Prop where
  bal : t.Balanced η
  wide : ∀ e ∈ t.bins l r, v ≤ e.2-e.1
  short : ∀ e ∈ t.bins l r, e.2-e.1 ≤ τ
  calm : ∀ x y : ℝ, l ≤ x → y ≤ r → η*τ ≤ y-x → sampleHeight X x y ≤ b
  high : ∀ e ∈ t.bins l r, hot e → 2*b ≤ sampleHeight X e.1 e.2 ∧
    8*G ≤ n*((e.2-e.1)*sampleHeight X e.1 e.2^2)

/-- One bin of width at most τ. The bill may charge for the height of a bin as well. -/
theorem hot_block {price G : ℝ} {d : ℕ} {hot : ℝ × ℝ → Prop} (hp : 0 ≤ price) (hη : 0 < η)
    (hv : 0 < v) (hnv : 1 ≤ n*v) (hb : 0 ≤ b) (h : Heated X η τ v b G t hot l r) (hlr : l < r)
    (hd : t.height ≤ d) (h0 : η*τ ≤ r-l) :
    ∃ s, Prunes s t ∧ n*((r-l)*sampleHeight X l r^2) +
        ((t.bins l r).filter hot).card*(G-price*(1+b+price/2)*d) ≤
      n*∑ e ∈ s.bins l r, (e.2-e.1)*sampleHeight X e.1 e.2^2 -
        price*∑ e ∈ s.bins l r, (1+sampleHeight X e.1 e.2) + price*(1+b+price/2) := by
  obtain ⟨s, h1, h2, h3⟩ := keep_hot hη h.bal hlr hot
  refine ⟨s, h1, ?_⟩
  have hbs := h1.balanced h.bal
  have hw := sub_pos.2 hlr
  set H := sampleHeight X l r with hH
  have hHb : H ≤ b := h.calm l r le_rfl le_rfl h0
  have hH0 : 0 ≤ H := div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => by
    split_ifs <;> norm_num) (Nat.cast_nonneg _)) hw.le
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have he := sum_excess (X := X) hη hbs hlr H
  have hm : sampleMass X l r = H*(r-l) := by rw [hH, sampleHeight, div_mul_cancel₀ _ hw.ne']
  rw [hm] at he
  -- the bill of a bin is at most half of its excess plus a constant
  have hbill : price*∑ e ∈ s.bins l r, (1+sampleHeight X e.1 e.2) ≤
      n*(∑ e ∈ s.bins l r, (e.2-e.1)*(sampleHeight X e.1 e.2-H)^2)/2 +
        (s.bins l r).card*(price*(1+b+price/2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨g, hg, hg1, hg2⟩ := h1.covers hη h.bal hlr e he
    have hve : 1 ≤ n*(e.2-e.1) := hnv.trans
      (mul_le_mul_of_nonneg_left ((h.wide g hg).trans (by linarith)) hn)
    set D := sampleHeight X e.1 e.2-H
    have e1 : sampleHeight X e.1 e.2 = H+D := by ring
    rw [e1]
    have k1 := mul_le_mul_of_nonneg_right hve (sq_nonneg D)
    have k2 := mul_le_mul_of_nonneg_left hHb hp
    nlinarith [sq_nonneg (D-price)]
  -- the hot bins
  have hhot : ((t.bins l r).filter hot).card*G ≤
      n*(∑ e ∈ s.bins l r, (e.2-e.1)*(sampleHeight X e.1 e.2-H)^2)/2 := by
    rw [Finset.mul_sum, Finset.sum_div, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum (g := fun e =>
      n*((e.2-e.1)*(sampleHeight X e.1 e.2-H)^2)/2) fun e he => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e he _ => ?_)
    · obtain ⟨he, hh⟩ := Finset.mem_filter.1 he
      obtain ⟨k1, k2⟩ := h.high e he hh
      have k3 : 0 ≤ n*(e.2-e.1) := mul_nonneg hn (hv.le.trans (h.wide e he))
      have k4 : (sampleHeight X e.1 e.2/2)^2 ≤ (sampleHeight X e.1 e.2-H)^2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have := mul_le_mul_of_nonneg_left k4 k3
      linarith
    · obtain ⟨he, hh⟩ := Finset.mem_filter.1 he
      exact h2 e he hh
    · have := ((bins_facts hη hbs hlr).1 e he).2.1
      have : 0 ≤ e.2-e.1 := by linarith
      positivity
  have hcard : ((s.bins l r).card:ℝ) ≤ 1 + ((t.bins l r).filter hot).card*d := by
    have : (s.bins l r).card ≤ 1 + ((t.bins l r).filter hot).card*d :=
      h3.trans (by gcongr)
    exact_mod_cast this
  have hC : 0 ≤ price*(1+b+price/2) := by positivity
  have := mul_le_mul_of_nonneg_right hcard hC
  rw [he] at hbill hhot
  nlinarith

/-- **Hot bins pay.** The tree has a coarse pruning q with bins of width between ητ and τ, and a
pruning s whose score, after the bill, is larger by G - C d for every hot bin. -/
theorem hot_prune {price G : ℝ} {d : ℕ} {hot : ℝ × ℝ → Prop} (hp : 0 ≤ price) (hη : 0 < η)
    (hv : 0 < v) (hnv : 1 ≤ n*v) (hb : 0 ≤ b) (hlr : l < r) (h : Heated X η τ v b G t hot l r)
    (hd : t.height ≤ d) (h0 : η*τ ≤ r-l) :
    ∃ q s, Prunes q t ∧ Prunes s t ∧ (∀ e ∈ q.bins l r, η*τ ≤ e.2-e.1 ∧ e.2-e.1 ≤ τ) ∧
      n*∑ e ∈ q.bins l r, (e.2-e.1)*sampleHeight X e.1 e.2^2 +
        ((t.bins l r).filter hot).card*(G-price*(1+b+price/2)*d) ≤
      n*∑ e ∈ s.bins l r, (e.2-e.1)*sampleHeight X e.1 e.2^2 -
        price*∑ e ∈ s.bins l r, (1+sampleHeight X e.1 e.2) +
          price*(1+b+price/2)*(q.bins l r).card := by
  have stop {t : CutTree} {l r : ℝ} (h : Heated X η τ v b G t hot l r) (hlr : l < r)
      (hd : t.height ≤ d) (h0 : η*τ ≤ r-l) (h1 : r-l ≤ τ) : ∃ q s, Prunes q t ∧ Prunes s t ∧
      (∀ e ∈ q.bins l r, η*τ ≤ e.2-e.1 ∧ e.2-e.1 ≤ τ) ∧
      n*∑ e ∈ q.bins l r, (e.2-e.1)*sampleHeight X e.1 e.2^2 +
        ((t.bins l r).filter hot).card*(G-price*(1+b+price/2)*d) ≤
      n*∑ e ∈ s.bins l r, (e.2-e.1)*sampleHeight X e.1 e.2^2 -
        price*∑ e ∈ s.bins l r, (1+sampleHeight X e.1 e.2) +
          price*(1+b+price/2)*(q.bins l r).card := by
    obtain ⟨s, a1, a2⟩ := hot_block hp hη hv hnv hb h hlr hd h0
    refine ⟨leaf, s, .stop _, a1, ?_, ?_⟩
    · simp only [bins, Finset.mem_singleton]; rintro e rfl; exact ⟨h0, h1⟩
    · simpa only [bins, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one] using a2
  induction t generalizing l r with
  | leaf => exact stop h hlr hd h0 (h.short (l,r) (Finset.mem_singleton_self _))
  | node p t u iht ihu =>
    rcases le_or_gt (r-l) τ with h1 | h1
    · exact stop h hlr hd h0 h1
    have ht := h.bal
    obtain ⟨k1, k2⟩ := cut_in hη ht.1 hlr
    have hw := sub_pos.2 hlr
    have j1 : η*τ ≤ p*(r-l) := by
      calc _ ≤ η*(r-l) := mul_le_mul_of_nonneg_left h1.le hη.le
        _ ≤ _ := mul_le_mul_of_nonneg_right ht.1.1 hw.le
    have j2 : η*τ ≤ (1-p)*(r-l) := by
      calc _ ≤ η*(r-l) := mul_le_mul_of_nonneg_left h1.le hη.le
        _ ≤ _ := mul_le_mul_of_nonneg_right ht.1.2 hw.le
    rw [height] at hd
    obtain ⟨q, s, a1, a2, a3, a4⟩ := iht k1 ⟨ht.2.1,
      fun e he => h.wide e (Finset.mem_union_left _ he),
      fun e he => h.short e (Finset.mem_union_left _ he),
      fun x y hx hy => h.calm x y hx (hy.trans k2.le),
      fun e he => h.high e (Finset.mem_union_left _ he)⟩
      (by have := le_max_left t.height u.height; omega) (by linarith)
    obtain ⟨q', s', b1, b2, b3, b4⟩ := ihu k2 ⟨ht.2.2,
      fun e he => h.wide e (Finset.mem_union_right _ he),
      fun e he => h.short e (Finset.mem_union_right _ he),
      fun x y hx hy => h.calm x y (k1.le.trans hx) hy,
      fun e he => h.high e (Finset.mem_union_right _ he)⟩
      (by have := le_max_right t.height u.height; omega) (by linarith)
    have hq : (node p q q').Balanced η := ⟨ht.1, a1.balanced ht.2.1, b1.balanced ht.2.2⟩
    have hs : (node p s s').Balanced η := ⟨ht.1, a2.balanced ht.2.1, b2.balanced ht.2.2⟩
    refine ⟨node p q q', node p s s', .keep p a1 b1, .keep p a2 b2, fun e he => ?_, ?_⟩
    · rcases Finset.mem_union.1 he with he | he
      · exact a3 e he
      · exact b3 e he
    · rw [hot_node hη ht hlr, sum_node hη hq hlr, sum_node hη hs hlr, sum_node hη hs hlr,
        card_node hη hq hlr]
      push_cast
      linarith

end OracleCount.AllowedBins
