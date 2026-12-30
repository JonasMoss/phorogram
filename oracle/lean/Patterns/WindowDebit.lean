module
public import Patterns.WindowPlace
import Mathlib.Tactic

/-! # Recover the base value from every competitor

See oracle/notes/split-patterns.md, section 7.2. Charge at most one
per leaf meeting the open window. A long terminal leaf pays the full
unit by bias. Replace short subtrees on the base path and pay for
them from a linear budget restricted to a fixed neighborhood.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open OracleCount.Penalised.Local
open scoped NNReal Topology

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern} {u : PTree T}
    {l r L c η ε g a s : ℝ} {w v : ℝ → ℝ} {n : ℕ}

variable {k : ℝ}

def debit (a s : ℝ) (v : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x < a+s ∧ a < y then min 1 (bill 1 v x y) else 0

theorem debit_nonneg : 0 ≤ debit a s v l r := by
  unfold debit bill
  split
  · exact le_min zero_le_one (by positivity)
  · exact le_rfl

private theorem debit_le (ha : center n ≤ a+s) (hs : s ≤ 1) :
    debit a s v l r ≤ offer u n v l r := by
  unfold debit
  split
  · rename_i h
    have hi : ¬ Active n l r := inactive (by linarith [h.2])
    rw [offer,ite_eq_right hi]
    exact min_le_right _ _
  · exact offer_nonneg

private def budget (c k x : ℝ) := 16*k*cap (c-5) (c+5) x

private theorem limit_cost (hcheap : Cheap S u n η k w)
    (hk : 0 < k) (hk' : k ≤ 1/24) (hη : 0 < η)
    (hw : η ≤ r-l) (h₀ : a ≤ center n) (h₁ : center n ≤ a+s) (hs : s ≤ 1)
    (hl : l < a+s) (hr : a < r) (t : PTree S)
    (ht : r-l ≤ 4 ∨ t = .leaf) :
    stage S u n w l r + t.fold (debit a s v) l r ≤
      t.fold (offer u n v) l r + (budget (center n) k r - budget (center n) k l) := by
  have hlr := sub_pos.mp (hη.trans_le hw)
  have hi := hcheap l r hw (by linarith) (by linarith)
  have hm : 0 ≤ budget (center n) k r - budget (center n) k l :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (max_le_max le_rfl hlr.le)) (by positivity))
  by_cases h : r-l ≤ 4
  · have eq : budget (center n) k r - budget (center n) k l = 16*k*(r-l) := by
      unfold budget cap
      rw [max_eq_right (by linarith : center n-5 ≤ r),max_eq_right (by linarith : center n-5 ≤ l),
        min_eq_right (by linarith : r ≤ center n+5),min_eq_right (by linarith : l ≤ center n+5)]
      ring
    have hc : k*(r-l)^3 ≤ 16*k*(r-l) := by
      have he : (r-l)^2 ≤ 16 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right he (mul_pos hk (sub_pos.mpr hlr)).le]
    rw [eq,add_comm (stage _ _ _ _ _ _)]
    exact add_le_add (t.fold_order fun _ _ => debit_le h₁ hs) (hi.trans hc)
  · obtain rfl := ht.resolve_left h
    have big : 24 ≤ (r-l)^3 := by
      have h4 : 4^3 ≤ (r-l)^3 := pow_le_pow_left₀ (by norm_num) (le_of_not_ge h) _
      linarith
    have hno : ¬ Active n l r := inactive (by linarith)
    have low : (r-l)^3/12 ≤ offer u n v l r := by
      rw [offer,ite_eq_right hno,raw v hlr]
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sub_pos.mpr hlr).le)
    rw [PTree.fold,PTree.fold,debit,ite_eq_left ⟨hl,hr⟩]
    linarith only [hi,big,hm,low,min_le_left (1:ℝ) (bill 1 v l r),
      mul_le_mul_of_nonneg_right hk' (by linarith : 0 ≤ (r-l)^3),
      div_nonneg (sq_nonneg (v r-v l)) (sub_pos.mpr hlr).le]

private theorem recover_in (hf : Fine S η) (hcheap : Cheap S u n η k w)
    (hk : 0 < k) (hk' : k ≤ 1/24) (hw : η ≤ r-l)
    (h₀ : a ≤ center n) (h₁ : center n ≤ a+s) (hs : s ≤ 1)
    (hout : ∀ x, x ≤ a ∨ a+s ≤ x → v x = w x) (t : PTree S) :
    stage S u n w l r + t.fold (debit a s v) l r ≤
      t.fold (offer u n v) l r + (budget (center n) k r - budget (center n) k l) := by
  induction t generalizing l r
  all_goals
    have hlr := sub_pos.mp (hf.pos.trans_le hw)
    by_cases hmeet : l < a+s ∧ a < r
    case neg =>
      have diff (x y : ℝ) (hx : l ≤ x) (hy : y ≤ r) : ¬ (x < a+s ∧ a < y) :=
        fun h => hmeet ⟨hx.trans_lt h.1,h.2.trans_le hy⟩
      have he (x) (hx : x ∈ Icc l r) : w x = v x := by
        symm
        apply hout
        rcases not_and_or.mp hmeet with h|h
        · exact Or.inr ((le_of_not_gt h).trans hx.1)
        · exact Or.inl (hx.2.trans (le_of_not_gt h))
      refine add_le_add (same_outside hlr he _) ?_
      apply PTree.charge_le
      intro e he
      obtain ⟨h₁,h₂,h₃⟩ := PTree.inside _ hlr he
      rw [debit,ite_eq_right (diff _ _ h₁ h₃)]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (min_le_min le_rfl (max_le_max le_rfl h₂.le)) (by positivity))
    have hl := hmeet.1
    have hr := hmeet.2
  · exact limit_cost hcheap hk hk' hf.pos hw h₀ h₁ hs hl hr _ (Or.inr rfl)
  · rename_i i d ih
    by_cases size : r-l ≤ 4
    · exact limit_cost hcheap hk hk' hf.pos hw h₀ h₁ hs hl hr _ (Or.inl size)
    have hw' (j : Fin (S i).k) :
        η ≤ (S i).knot l r (j+1) - (S i).knot l r j := by
      rw [Pattern.knot_diff]
      exact (hf.le i j).trans (le_mul_of_one_le_right ((S i).pos _).le (by linarith))
    refine (add_le_add (stage_cut i) le_rfl).trans ?_
    rw [PTree.fold,PTree.fold,← (S i).telescope (budget (center n) k) l r,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => ih j (hw' j)

theorem recover (hf : Fine S η) (hcheap : Cheap S u n η k w)
    (hk : 0 < k) (hk' : k ≤ 1/24) (hw : η ≤ L)
    (h₀ : a ≤ center n) (h₁ : center n ≤ a+s) (hs : s ≤ 1)
    (hout : ∀ x, x ≤ a ∨ a+s ≤ x → v x = w x) (t : PTree S) :
    stage S u n w 0 L + t.fold (debit a s v) 0 L ≤ t.fold (offer u n v) 0 L + 160*k := by
  refine (recover_in hf hcheap hk hk' (by simpa using hw : η ≤ L-0) h₀ h₁ hs hout t).trans
    (add_le_add le_rfl ?_)
  unfold budget
  rw [← mul_sub]
  have h : cap (center n-5) (center n+5) L - cap (center n-5) (center n+5) 0 ≤ 10 := by
    unfold cap
    grind
  linarith only [mul_le_mul_of_nonneg_left h hk.le]

#print axioms recover

end OracleCount.Patterns.Window
