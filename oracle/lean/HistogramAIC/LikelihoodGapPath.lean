module
public import HistogramAIC.LikelihoodGapWindows
import Mathlib.Tactic

/-! Alternating long bins and exceptional singleton bins.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate.Pair

variable {n K N m : ℕ} {X : Sample n} {h l r t : ℝ}

/-- Charge the long bins by length so that their costs telescope. -/
def longCost (n m : ℕ) :=
  n*(20*(m:ℝ)/n)^2/2 + 3*err (4*m) (scanLevel n)

theorem Control.long_bin (g : Control X K N h) (hn : 0 < n)
    (hm : 3 + 6*scanLevel n < m) (hl : 0 ≤ l) (hr : r ≤ 1)
    (lo : rank X l + m ≤ rank X r) (hi : rank X r ≤ rank X l + 4*m) :
    Bin X l r ∧ cap X (4*m) l r ∧
      -longCost n m * (r-l) ≤ gain X l r := by
  have hj := scanLevel_pos hn
  have hp : 0 < (n:ℝ) := by positivity
  have hm' : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) by linarith)
  have lt : l < r := lt_of_not_ge fun he => by have := rank_mono X he; omega
  have hc : rank X r = rank X l + binCount X l r := count_add X hl lt.le
  have low : m ≤ binCount X l r := by omega
  have c : cap X (4*m) l r := by unfold cap; omega
  have e : Bin X l r := by
    constructor
    · by_contra! hs
      let a := min l (1-1/(n:ℝ))
      let b := a+1/(n:ℝ)
      have ha : 0 ≤ a := le_min hl (sub_nonneg.mpr
        (one_div_le_one_div_of_le zero_lt_one (show 1 ≤ (n:ℝ) by exact_mod_cast hn) |>.trans
          (by norm_num)))
      have al : a ≤ l := min_le_left _ _
      have bh : b ≤ 1 := by unfold b; linarith [show a ≤ 1-1/(n:ℝ) from min_le_right _ _]
      have rb : r ≤ b := by unfold b a; rcases min_choice l (1-1/(n:ℝ)) with he|he <;> rw [he] <;> linarith
      have he : b-a = 1/(n:ℝ) := by unfold b; ring
      have hcnt := (g.counts hn ha bh he.ge).2
      rw [he,mul_assoc,mul_one_div_cancel hp.ne'] at hcnt
      have hb : m ≤ binCount X a b := by
        rw [count_add X al (lt.le.trans rb),count_add X lt.le rb]
        omega
      linarith [show (m:ℝ) ≤ binCount X a b by exact_mod_cast hb]
    · by_contra! he
      simp [binCount,he] at low
      omega
  refine ⟨e,c,?_⟩
  have he : (binCount X l r:ℝ) ≤ ↑(4*m:ℕ) := by
    exact_mod_cast (show binCount X l r ≤ 4*m from c)
  have hw : r-l ≤ 20*(m:ℝ)/n := by
    rw [le_div_iff₀ hp]
    push_cast at he
    linarith [(g.counts hn hl hr e.width).1]
  have hy : 0 < mass n l r := mul_pos hp (sub_pos.mpr
    (strictMonoOn_cdf ⟨hl,lt.le.trans hr⟩ ⟨hl.trans lt.le,hr⟩ lt))
  have hd : 0 ≤ excess X l r := dev_nonneg
    (by exact_mod_cast (show 0 < binCount X l r from e.count)) hy
  have s : Scan X (4*m) (scanLevel n) := g.scan (4*m)
  have ha := dev_error (Nat.cast_nonneg _) hy he hj.le (s hl hr e.width c)
  have hc' : (binCount X l r:ℝ) ≤ n*trend l r + err (4*m) (scanLevel n) := by
    unfold err
    change |(binCount X l r:ℝ) - n*trend l r| ≤ _ at ha
    linarith [(abs_le.mp ha).2]
  have hb := residual_lower hl hr e (by unfold err; positivity) hc'
    (fun u hu => by linarith [(abs_le.mp (s.prefix g.regular hj.le hl hr e c u hu)).1])
  have hh : (n:ℝ)*(r-l)^2*(r-l) ≤ n*(20*(m:ℝ)/n)^2*(r-l) := by
    have := sub_nonneg.mpr lt.le
    gcongr
  unfold longCost
  linarith

/-- Greedily choose a gap after at least m observations, leaving at
least m observations for the final long bin. -/
theorem Control.alternating (g : Control X K N h) (hn : 0 < n)
    (hm : 3 + 6*scanLevel n < m) (hw : Windows X m t) (ht : 2 ≤ t)
    (hl : 0 ≤ l) (left : rank X l + m ≤ n) :
    ∃ (q : ℕ) (v : ℝ), Seg X (cap X (4*m)) (gain X) l 1 (2*q+1) v ∧
      rank X l + (q+1)*m ≤ n ∧
      q*(t-log t-3) - longCost n m*(1-l) ≤ v := by
  have hj := scanLevel_pos hn
  have hm' : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) by linarith)
  have hcost : 0 ≤ longCost n m := by unfold longCost err; positivity
  have h1 : rank X 1 = n := by
    have inside (i : Fin n) : X i ∈ Ioc (0:ℝ) 1 := Ioo_subset_Ioc_self (g.regular.inside i)
    simp [rank,binCount,inside]
  generalize he : n - rank X l = d
  induction d using Nat.strong_induction_on generalizing l with
  | ind d ih =>
    by_cases last : n ≤ rank X l + 4*m
    · obtain ⟨e,c,b⟩ := g.long_bin hn hm hl (le_refl 1) (by omega)
        (by omega)
      exact ⟨0,_,.single e c,by simpa using left,by simpa using b⟩
    let a : Fin n := ⟨rank X l + m,by omega⟩
    let b : Fin n := ⟨rank X l + 2*m,by omega⟩
    obtain ⟨u,w,ou,ow,hu,hv,e,c,bg⟩ := hw.trial g.regular ht a b (by simp [a,b,two_mul,add_assoc])
    simp only [a,b] at hu hv
    have uw := rank_mono X e.lt.le
    obtain ⟨el,cl,bl⟩ := g.long_bin hn hm hl (g.regular.mem ou).2.le
      (r:=u) (by omega) (by omega)
    obtain ⟨q,v,p,k,hv'⟩ := ih (n-rank X w) (by omega) (g.regular.mem ow).1.le
      (by omega) rfl
    have cs : cap X (4*m) u w := by unfold cap; omega
    refine ⟨q+1,_,.cons el cl ou (.cons e cs ow p),?_,?_⟩
    · rw [Nat.succ_mul (q+1)]
      omega
    push_cast
    linarith [mul_nonneg hcost (sub_nonneg.mpr e.lt.le)]

theorem Control.gap_path (g : Control X K N h) (hn : 0 < n)
    (hm : 3 + 6*scanLevel n < m) (hmn : m ≤ n) (hw : Windows X m t) (ht : 2 ≤ t)
    {A : ℕ} (ha : 4*m ≤ A) :
    ∃ (q : ℕ) (v : ℝ), Seg X (cap X A) (gain X) 0 1 (2*q+1) v ∧
      (q+1)*m ≤ n ∧ q*(t-log t-3) - longCost n m ≤ v := by
  have hz : rank X 0 = 0 := by simp [rank,binCount]
  obtain ⟨q,v,p,k,b⟩ := g.alternating hn hm hw ht (le_refl 0) (by omega)
  exact ⟨q,v,p.mono (fun _ _ c => Nat.le_trans c ha),by omega,by simpa using b⟩

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate.Pair
