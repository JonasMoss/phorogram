import NoFloor.Trees
import AllowedBins.Hot
import Mathlib.Tactic

/-! A nearly best tree that goes on below a short bin has a large weight in the sum over trees.
So a very short bin forces that sum to be very large. -/
open Set MeasureTheory Real
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.NoFloor
open AllowedBins CutTree

variable {F : Finset ℝ} {S : ℝ × ℝ → Set ℝ} {n d : ℕ} {X : Fin n → ℝ} {t s u : CutTree}
  {η κ ν l r price p₀ : ℝ}

/-- The number of observations in [l,r). -/
def cnt (X : Fin n → ℝ) (l r : ℝ) : ℕ := countIn (Ico l r) (draw n X)

theorem mass_cnt (hn : 0 < n) (X : Fin n → ℝ) (l r : ℝ) : n*sampleMass X l r = cnt X l r := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sampleMass, mul_div_cancel₀ _ hn', cnt, countIn, draw]
  push_cast
  rfl

theorem cnt_split (hn : 0 < n) {m : ℝ} (h1 : l ≤ m) (h2 : m ≤ r) :
    (cnt X l r : ℝ) = cnt X l m + cnt X m r := by
  rw [← mass_cnt hn, ← mass_cnt hn, ← mass_cnt hn, ← sampleMass_split X h1 h2, mul_add]

/-- Twice the log likelihood of one bin. -/
def term (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ := 2*(n*(sampleMass X e.1 e.2*log (sampleHeight X e.1 e.2)))

/-- The deviance of the count of one bin against ν times its width. -/
def devAt (ν : ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ := dev (ν*(e.2-e.1)) (cnt X e.1 e.2)

theorem term_eq (hn : 0 < n) (hν : 0 < ν) (hlr : l < r) :
    term X (l,r) = 2*devAt ν X (l,r) + 2*(cnt X l r*(log (ν/n)+1) - ν*(r-l)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := sub_pos.2 hlr
  have h0 : sampleMass X l r = cnt X l r/n := by rw [← mass_cnt hn]; field_simp
  simp only [term, devAt, dev, sampleHeight]
  rw [h0]
  rcases Nat.eq_zero_or_pos (cnt X l r) with h | h
  · rw [h]; simp
  have hk : (0:ℝ) < cnt X l r := by exact_mod_cast h
  rw [log_div (by positivity) hw.ne', log_div hk.ne' hn'.ne', log_div hk.ne' (by positivity),
    log_mul hν.ne' hw.ne', log_div hν.ne' hn'.ne']
  field_simp
  ring

/-- The log likelihood of a tree is a sum of deviances plus a term that depends on the root only. -/
theorem sum_term (hn : 0 < n) (hη : 0 < η) (ht : t.Balanced η) (hν : 0 < ν) (hlr : l < r) :
    ∑ e ∈ t.bins l r, term X e =
      2*∑ e ∈ t.bins l r, devAt ν X e + 2*(cnt X l r*(log (ν/n)+1) - ν*(r-l)) := by
  induction t generalizing l r with
  | leaf => simpa [bins] using term_eq hn hν hlr
  | node p t u iht ihu =>
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    rw [sum_node hη ht hlr, sum_node hη ht hlr, iht ht.2.1 h1, ihu ht.2.2 h2,
      cnt_split hn h1.le h2.le]
    ring

/-- The gain of a tree over its root bin is at most twice the sum of the deviances. -/
theorem gain_le (hn : 0 < n) (hη : 0 < η) (ht : t.Balanced η) (hν : 0 < ν) (hlr : l < r) :
    ∑ e ∈ t.bins l r, term X e - term X (l,r) ≤ 2*∑ e ∈ t.bins l r, devAt ν X e := by
  have key := sum_term (X := X) hn hη ht hν hlr
  have := term_eq (X := X) hn hν hlr
  have h3 : 0 ≤ devAt ν X (l,r) := dev_nonneg (mul_pos hν (sub_pos.2 hlr)) _
  linarith

/-- Each tree is one term of the sum over trees. -/
theorem weight_le (hη : 0 < η) (hS : ∀ e, S e ⊆ F) (hu : t.Uses S l r) (ht : t.Balanced η)
    (hlr : l < r) (hd : t.height < d) :
    ENNReal.ofReal (exp (∑ e ∈ t.bins l r, (devAt ν X e/2-κ))) ≤
      treeSum F (ENNReal.ofReal (exp (-κ))) ν d l r (draw n X) := by
  induction t generalizing l r d with
  | leaf =>
    obtain ⟨d, rfl⟩ : ∃ k, d = k+1 := ⟨d-1, by omega⟩
    refine le_trans (le_of_eq ?_) le_self_add
    rw [leafWeight, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    simp only [bins, Finset.sum_singleton]
    congr 2; unfold devAt cnt; ring
  | node p t u iht ihu =>
    obtain ⟨d, rfl⟩ : ∃ k, d = k+1 := ⟨d-1, by omega⟩
    have hd' : max t.height u.height < d := by rw [height] at hd; omega
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    have hp : p ∈ F := hS _ hu.1
    rw [sum_node hη ht hlr, exp_add, ENNReal.ofReal_mul (exp_pos _).le, treeSum]
    refine le_trans ?_ le_add_self
    refine le_trans (mul_le_mul' (iht hu.2.1 ht.2.1 h1 ((le_max_left _ _).trans_lt hd'))
      (ihu hu.2.2 ht.2.2 h2 ((le_max_right _ _).trans_lt hd'))) ?_
    exact Finset.single_le_sum (f := fun p => treeSum F _ ν d l (l+p*(r-l)) (draw n X) *
      treeSum F _ ν d (l+p*(r-l)) r (draw n X)) (fun _ _ => zero_le) hp

/-- No pruning of t is better by more than one. -/
def Stable (price : ℝ) (X : Fin n → ℝ) (t : CutTree) (l r : ℝ) : Prop :=
  ∀ s, Prunes s t → ∑ e ∈ s.bins l r, (term X e-price) ≤ ∑ e ∈ t.bins l r, (term X e-price) + 1

theorem prunes_refl (t : CutTree) : Prunes t t := by
  induction t with
  | leaf => exact .stop _
  | node p t u h1 h2 => exact .keep p h1 h2

theorem Stable.children {p : ℝ} (h : Stable price X (node p t u) l r) (hη : 0 < η)
    (ht : (node p t u).Balanced η) (hlr : l < r) :
    Stable price X t l (l+p*(r-l)) ∧ Stable price X u (l+p*(r-l)) r := by
  constructor
  · intro s hs
    have h1 := h _ (.keep p hs (prunes_refl u))
    rw [sum_node hη ht hlr, sum_node hη ⟨ht.1, hs.balanced ht.2.1, ht.2.2⟩ hlr] at h1
    linarith
  · intro s hs
    have h1 := h _ (.keep p (prunes_refl t) hs)
    rw [sum_node hη ht hlr, sum_node hη ⟨ht.1, ht.2.1, hs.balanced ht.2.2⟩ hlr] at h1
    linarith

/-- A nearly best tree with k leaves gives the sum over trees a value of at least e^(p₀k/8). -/
theorem Stable.large (h : Stable price X t l r) (hn : 0 < n) (hη : 0 < η) (hν : 0 < ν)
    (hS : ∀ e, S e ⊆ F) (hu : t.Uses S l r) (ht : t.Balanced η) (hlr : l < r) (hp : p₀ ≤ price) :
    ENNReal.ofReal (exp (p₀*(t.bins l r).card/8-p₀/4-1/4)) ≤
      allTrees F (ENNReal.ofReal (exp (-(p₀/8)))) ν l r (draw n X) := by
  refine le_trans ?_ (le_iSup _ (t.height+1))
  refine le_trans ?_ (weight_le (X := X) hη hS hu ht hlr (Nat.lt_succ_self _))
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  have h1 := h leaf (.stop t)
  have h2 := gain_le (X := X) hn hη ht hν hlr
  have hk : (1:ℝ) ≤ (t.bins l r).card := by exact_mod_cast card_pos
  rw [bins, Finset.sum_singleton, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_right hp (sub_nonneg.2 hk)
  linarith

/-- A bin of a balanced tree with k leaves is at least η^k times as wide as the root. -/
theorem bin_width (hη : 0 < η) (hη1 : η ≤ 1) (ht : t.Balanced η) (hlr : l < r) :
    ∀ e ∈ t.bins l r, η^(t.bins l r).card*(r-l) ≤ e.2-e.1 := by
  induction t generalizing l r with
  | leaf =>
    intro e he
    simp only [bins, Finset.mem_singleton] at he
    subst he
    simpa [bins] using mul_le_of_le_one_left (sub_pos.2 hlr).le hη1
  | node p t u iht ihu =>
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    have hw := sub_pos.2 hlr
    have c1 := card_pos (t := t) (l := l) (r := l+p*(r-l))
    have c2 := card_pos (t := u) (l := l+p*(r-l)) (r := r)
    have step (k : ℕ) (q : ℝ) (hq : η ≤ q) (hk : k+1 ≤ ((node p t u).bins l r).card) :
        η^((node p t u).bins l r).card*(r-l) ≤ η^k*(q*(r-l)) := by
      calc _ ≤ η^(k+1)*(r-l) := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hη.le hη1 hk) hw.le
        _ = η^k*(η*(r-l)) := by ring
        _ ≤ _ := by gcongr
    have hc := card_node hη ht hlr
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · refine (step (t.bins l (l+p*(r-l))).card p ht.1.1 (by omega)).trans ?_
      simpa using iht ht.2.1 h1 e he
    · refine (step (u.bins (l+p*(r-l)) r).card (1-p) ht.1.2 (by omega)).trans ?_
      rw [show (1-p)*(r-l) = r-(l+p*(r-l)) by ring]
      exact ihu ht.2.2 h2 e he

end OracleCount.NoFloor
