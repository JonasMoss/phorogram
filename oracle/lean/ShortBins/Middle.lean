import ShortBins.Counts
import BinNumber.Exists
import Mathlib.Tactic

/-! # The best score is concentrated

Let Q be minus the training score of a near-best fit with k bins. If no interval of length w has
many observations, the variance of Q is at most of order E Q/(n² w) (`gain_var`). A new observation
raises Q by at most 2/n times the height of its bin. -/

open MeasureTheory ProbabilityTheory Set Finset
noncomputable section
namespace OracleCount.ShortBins
open GeneralPilot SharpRisk BinNumber ClosePair FrequencyRule

variable {n k : ℕ} {f g : ℝ → ℝ} {w v β σ a b : ℝ} {t₀ : ℕ} {X : Fin n → ℝ}

theorem pts_wide (hw : 0 < w) (hX : Calm v β t₀ X) (ht : w < (t₀:ℝ)^2*v) (hv : 0 < v) (hwβ : w ≤ β)
    (ha : 0 ≤ a) (hab : w ≤ b - a) (hb : b ≤ 1) : (pts X a b:ℝ) ≤ 2*t₀*((b-a)/w) := by
  have h1 (s t : ℝ) (hs : 0 ≤ s) (ht1 : t ≤ 1) (hst : t - s ≤ w) : pts X s t ≤ t₀ := by
    rcases le_or_gt t s with h | h
    · have : pts X s t = 0 := by
        rw [pts, card_eq_zero, inside, filter_eq_empty_iff]
        intro i _ hi; linarith [hi.1, hi.2]
      omega
    · by_contra hc
      have hc : t₀ ≤ pts X s t := by omega
      have h2 := hX s t hs h ht1 (hst.trans hwβ) hc
      have h3 : (t₀:ℝ) ≤ pts X s t := by exact_mod_cast hc
      have h4 : (t₀:ℝ)^2*v ≤ (pts X s t:ℝ)^2*v := by gcongr
      linarith
  have h2 (i : ℕ) : pts X a (min (a+i*w) b) ≤ i*t₀ := by
    induction i with
    | zero =>
      have : pts X a (min (a+(0:ℕ)*w) b) = 0 := by
        rw [pts, card_eq_zero, inside, filter_eq_empty_iff]
        intro i _ hi
        have := hi.2.trans_le (min_le_left _ _)
        simp only [Nat.cast_zero, zero_mul, add_zero] at this
        linarith [hi.1]
      omega
    | succ i ih =>
      have hm : min (a+i*w) b ≤ min (a+(i+1:ℕ)*w) b := min_le_min (by push_cast; linarith) le_rfl
      have hl : a ≤ min (a+i*w) b := le_min (by nlinarith [show (0:ℝ) ≤ i*w by positivity]) (by linarith)
      have hs : pts X a (min (a+(i+1:ℕ)*w) b) = pts X a (min (a+i*w) b) +
          pts X (min (a+i*w) b) (min (a+(i+1:ℕ)*w) b) := by
        have e : inside X a (min (a+(i+1:ℕ)*w) b) = inside X a (min (a+i*w) b) ∪
            inside X (min (a+i*w) b) (min (a+(i+1:ℕ)*w) b) := by
          ext q
          simp only [inside, Finset.mem_union, mem_filter, Finset.mem_univ, true_and, Set.mem_Ico]
          constructor
          · rintro ⟨h3, h4⟩
            rcases lt_or_ge (X q) (min (a+i*w) b) with h | h
            · exact Or.inl ⟨h3, h⟩
            · exact Or.inr ⟨h, h4⟩
          · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
            · exact ⟨h3, h4.trans_le hm⟩
            · exact ⟨hl.trans h3, h4⟩
        rw [pts, e, card_union_of_disjoint]
        · rfl
        · rw [Finset.disjoint_left]
          simp only [inside, mem_filter, Finset.mem_univ, true_and, Set.mem_Ico]
          intro q h3 h4; linarith [h3.2, h4.1]
      have := h1 (min (a+i*w) b) (min (a+(i+1:ℕ)*w) b) (ha.trans hl) ((min_le_right _ _).trans hb) (by
        rcases min_cases (a+i*w) b with ⟨e, -⟩ | ⟨e, h5⟩ <;> rw [e]
        · have := min_le_left (a+(i+1:ℕ)*w) b
          push_cast at this ⊢; linarith
        · have := min_le_right (a+(i+1:ℕ)*w) b
          linarith)
      rw [hs, Nat.succ_mul]; omega
  have h3 := h2 ⌈(b-a)/w⌉₊
  have h4 := Nat.le_ceil ((b-a)/w)
  have h5 := Nat.ceil_lt_add_one (show 0 ≤ (b-a)/w by exact div_nonneg (by linarith) hw.le)
  have h6 : 1 ≤ (b-a)/w := by rwa [le_div_iff₀ hw, one_mul]
  rw [min_eq_right (by rw [div_le_iff₀ hw] at h4; linarith)] at h3
  have h7 : (pts X a b:ℝ) ≤ ⌈(b-a)/w⌉₊*t₀ := by exact_mod_cast h3
  refine h7.trans ?_
  have : (⌈(b-a)/w⌉₊:ℝ)*t₀ ≤ 2*((b-a)/w)*t₀ := by gcongr; linarith
  linarith

/-- The height of the fit at the observation i, up to the factor 2/n. -/
def push (c : (Fin n → ℝ) → Fin (k+1) → ℝ) (i : Fin n) (X : Fin n → ℝ) : ℝ :=
  2/n*∑ j : Fin k, if c X j.castSucc ≤ X i ∧ X i < c X j.succ then
    sampleMass X (c X j.castSucc) (c X j.succ)/(c X j.succ - c X j.castSucc) else 0

/-- Minus the training score. -/
def minus (c : (Fin n → ℝ) → Fin (k+1) → ℝ) (X : Fin n → ℝ) : ℝ := -score X (cutBins (c X))

theorem gain_cuts {c : Fin (k+1) → ℝ} (h : BinNumber.Cuts c) (X : Fin n → ℝ) : -score X (cutBins c) =
    ∑ j : Fin k, gain X (c j.castSucc, c j.succ) := by
  rw [score_eq h, neg_neg]; rfl

theorem mass_nonneg (X : Fin n → ℝ) (a b : ℝ) : 0 ≤ sampleMass X a b := by rw [mass_pts]; positivity

/-- Without one observation the mass of a bin drops by at most 1/n. -/
theorem mass_drop (i : Fin n) (X : Fin n → ℝ) (y a b : ℝ) :
    sampleMass (Function.update X i y) a b - (if a ≤ y ∧ y < b then 1/(n:ℝ) else 0) ≤
      sampleMass X a b := by
  unfold sampleMass
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase (a := i) (s := univ)
    (f := fun j => if a ≤ X j ∧ X j < b then (1:ℝ) else 0) (mem_univ i)]
  have e : ∑ j ∈ univ.erase i, (if a ≤ Function.update X i y j ∧ Function.update X i y j < b then (1:ℝ) else 0) =
      ∑ j ∈ univ.erase i, (if a ≤ X j ∧ X j < b then (1:ℝ) else 0) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [e, Function.update_self]
  have h1 : (0:ℝ) ≤ (if a ≤ X i ∧ X i < b then (1:ℝ) else 0)/n := by split_ifs <;> positivity
  rw [add_div, add_div]
  split_ifs at h1 ⊢ <;> (try simp only [zero_div]) <;> linarith

variable {c : (Fin n → ℝ) → Fin (k+1) → ℝ}

theorem push_step (hw : 0 < w) (hc : ∀ X, NearBest w σ X (c X)) (i : Fin n) (X : Fin n → ℝ) (y : ℝ) :
    minus c (Function.update X i y) - minus c X ≤ σ + push c i (Function.update X i y) := by
  set Y := Function.update X i y with hY
  have hC := (hc Y).wide.cuts hw
  have h1 := (hc X).best _ (hc Y).wide
  unfold minus
  have h2 := gain_cuts hC X
  have h3 := gain_cuts hC Y
  have h4 : ∑ j : Fin k, gain Y (c Y j.castSucc, c Y j.succ) - push c i Y ≤
      ∑ j : Fin k, gain X (c Y j.castSucc, c Y j.succ) := by
    unfold push
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    have h0 := sub_pos.mpr (hC.lt j)
    have h5 := mass_drop i X y (c Y j.castSucc) (c Y j.succ)
    have e : Y i = y := by rw [hY, Function.update_self]
    rw [← hY] at h5
    simp only [gain, e]
    have m1 := mass_nonneg X (c Y j.castSucc) (c Y j.succ)
    have m2 := mass_nonneg Y (c Y j.castSucc) (c Y j.succ)
    split_ifs at h5 ⊢
    · have e2 : sampleMass Y (c Y j.castSucc) (c Y j.succ)^2/(c Y j.succ - c Y j.castSucc) -
          2/n*(sampleMass Y (c Y j.castSucc) (c Y j.succ)/(c Y j.succ - c Y j.castSucc)) =
          (sampleMass Y (c Y j.castSucc) (c Y j.succ)^2 -
            2*(1/n)*sampleMass Y (c Y j.castSucc) (c Y j.succ))/(c Y j.succ - c Y j.castSucc) := by ring
      rw [e2]
      have m3 : (0:ℝ) ≤ 1/n := by positivity
      gcongr
      rcases le_total (1/(n:ℝ)) (sampleMass Y (c Y j.castSucc) (c Y j.succ)) with h | h
      · nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr h) h5 2, sq_nonneg (1/(n:ℝ))]
      · nlinarith [sq_nonneg (sampleMass X (c Y j.castSucc) (c Y j.succ))]
    · rw [mul_zero, sub_zero]
      rw [sub_zero] at h5
      gcongr
  linarith

theorem push_nonneg (hw : 0 < w) (hc : ∀ X, NearBest w σ X (c X)) (i : Fin n) (X : Fin n → ℝ) :
    0 ≤ push c i X := by
  refine mul_nonneg (by positivity) (sum_nonneg fun j _ => ?_)
  split_ifs
  · exact div_nonneg (mass_nonneg _ _ _) (sub_nonneg.mpr (((hc X).wide.cuts hw).lt j).le)
  · exact le_rfl

/-- The sum of the squares over the observations. -/
theorem push_sum (hw : 0 < w) (hn : 0 < n) (hc : ∀ X, NearBest w σ X (c X)) (X : Fin n → ℝ) {H : ℝ}
    (hH : ∀ j : Fin k, sampleMass X (c X j.castSucc) (c X j.succ)/(c X j.succ - c X j.castSucc) ≤ H) :
    ∑ i, push c i X^2 ≤ 4/n*(H*minus c X) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hC := (hc X).wide.cuts hw
  set q : Fin k → ℝ := fun j => sampleMass X (c X j.castSucc) (c X j.succ)/(c X j.succ - c X j.castSucc)
  have hq0 (j) : 0 ≤ q j := div_nonneg (mass_nonneg _ _ _) (sub_nonneg.mpr (hC.lt j).le)
  have h1 (i : Fin n) : push c i X^2 = 4/n^2*∑ j : Fin k,
      if c X j.castSucc ≤ X i ∧ X i < c X j.succ then q j^2 else 0 := by
    have e1 : (2/(n:ℝ))^2 = 4/n^2 := by ring
    rw [push, mul_pow, e1]
    congr 1
    by_cases hj : ∃ j : Fin k, c X j.castSucc ≤ X i ∧ X i < c X j.succ
    · obtain ⟨j, hj⟩ := hj
      have hu : ∀ m : Fin k, m ≠ j → ¬(c X m.castSucc ≤ X i ∧ X i < c X m.succ) := by
        intro m hm h
        rcases lt_or_gt_of_ne hm with h' | h'
        · have := hC.mono.monotone (Fin.succ_le_castSucc_iff.mpr h'); linarith [h.2, hj.1]
        · have := hC.mono.monotone (Fin.succ_le_castSucc_iff.mpr h'); linarith [h.1, hj.2]
      rw [sum_eq_single j (fun m _ hm => ite_eq_right (hu m hm)) (by simp),
        sum_eq_single j (fun m _ hm => ite_eq_right (hu m hm)) (by simp), ite_eq_left hj, ite_eq_left hj]
    · push Not at hj
      rw [sum_eq_zero fun m _ => ite_eq_right fun h => (hj m h.1).not_gt h.2,
        sum_eq_zero fun m _ => ite_eq_right fun h => (hj m h.1).not_gt h.2]; ring
  simp only [h1]
  rw [← mul_sum, sum_comm]
  have h2 (j : Fin k) : ∑ i, (if c X j.castSucc ≤ X i ∧ X i < c X j.succ then q j^2 else 0) =
      n*(q j*gain X (c X j.castSucc, c X j.succ)) := by
    have h0 := (sub_pos.mpr (hC.lt j)).ne'
    have e : ∑ i, (if c X j.castSucc ≤ X i ∧ X i < c X j.succ then q j^2 else 0) =
        n*sampleMass X (c X j.castSucc) (c X j.succ)*q j^2 := by
      unfold sampleMass
      rw [mul_div_cancel₀ _ hn'.ne', sum_mul]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [e]; simp only [q, gain]; field_simp
  simp only [h2]
  rw [minus, gain_cuts hC, ← mul_sum]
  have h3 : ∑ j : Fin k, q j*gain X (c X j.castSucc, c X j.succ) ≤ H*∑ j : Fin k, gain X (c X j.castSucc, c X j.succ) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hH j) ?_
    exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hC.lt j).le)
  calc _ = 4/n*∑ j : Fin k, q j*gain X (c X j.castSucc, c X j.succ) := by field_simp
    _ ≤ _ := by gcongr

end OracleCount.ShortBins
