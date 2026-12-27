module
public import HistogramAIC.Reserve
import Mathlib.Tactic

/-! Bracket counts by switching individual blocks between two prices.
See section 5 of `oracle/notes/count-optimism.md`. Only the three sums
of optimal values need probability bounds, not the selected counts. -/

noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC
open Penalised.Local

private theorem count_le {l : List Bin} {a b : ℝ} (ht : Tiles a b l) :
    (l.length : ℝ) ≤ b-a := by
  induction ht with
  | nil => simp
  | cons => rw [List.length_cons, Nat.cast_succ]; linarith

private theorem price_delta (l : List Bin) (W : Path) (θ p s : ℝ) :
    total (cost W θ p 0) l = total (cost W θ s 0) l + (p-s)*l.length := by
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    change cost _ _ _ _ _ + total _ _ = cost _ _ _ _ _ + total _ _ + _
    rw [ih,List.length_cons,Nat.cast_succ]
    unfold cost
    ring

def blocks (W : Path) (θ p : ℝ) (M n : ℕ) :=
  ∑ i ∈ Finset.range n, value θ p 0 M (shift (i*M) W)

private theorem bracket_order (W : Path) (θ p ε : ℝ) (M n : ℕ) :
    blocks W θ (p+ε) M n - blocks W θ p M n ≤
    blocks W θ p M n - blocks W θ (p-ε) M n := by
  unfold blocks
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨l,hl,he⟩ := attained θ p 0 M (shift (i*M) W)
  have hp := value_le θ (p+ε) 0 (shift (i*M) W) hl
  have hm := value_le θ (p-ε) 0 (shift (i*M) W) hl
  rw [price_delta _ _ _ _ p, ← he] at hp hm
  linarith

/-- If two price differences bracket the desired count x up to some
tolerance, the count error is at most the larger of that tolerance and
one block length. Each block costs at most ε M more than its p-optimum. -/
theorem switch_blocks (W : Path) (θ p : ℝ) {ε : ℝ} (he : 0 < ε) (M n : ℕ)
    (x : ℝ) :
    ∃ l : List Bin, Tiles 0 (↑(n*M) : ℝ) l ∧
      total (cost W θ p 0) l ≤ blocks W θ p M n + ε*(↑(n*M):ℝ) ∧
      min (ε*(x-M)) (blocks W θ p M n - blocks W θ (p-ε) M n) ≤ ε*l.length ∧
      ε*l.length ≤ max (ε*(x+M)) (blocks W θ (p+ε) M n - blocks W θ p M n) := by
  induction n generalizing x with
  | zero => exact ⟨[], by simpa using Tiles.nil 0, by simp [blocks,total], by simp [blocks],
      by simp [blocks]⟩
  | succ n ih =>
    let U := blocks W θ p M n - blocks W θ (p-ε) M n
    let L := blocks W θ (p+ε) M n - blocks W θ p M n
    have hlu : L ≤ U := bracket_order W θ p ε M n
    let P := shift (n*M) W
    let s := if ε*x ≤ U then p+ε else p-ε
    obtain ⟨b,hb,eb⟩ := attained θ s 0 M P
    obtain ⟨d,hd,ed⟩ := attained θ p 0 M P
    have hB := value_le θ p 0 P hb
    have hD := value_le θ s 0 P hd
    have hbl : (b.length:ℝ) ≤ M := by simpa using count_le hb
    have hdl : (d.length:ℝ) ≤ M := by simpa using count_le hd
    have hbn := mul_le_mul_of_nonneg_left hbl he.le
    have hdn := mul_le_mul_of_nonneg_left hdl he.le
    have hbp : 0 ≤ ε*b.length := by positivity
    have hdp : 0 ≤ ε*d.length := by positivity
    have hcost : total (cost P θ p 0) b ≤ value θ p 0 M P + ε*M := by
      rw [price_delta _ _ _ _ s,← eb]
      rw [price_delta _ _ _ _ p,← ed] at hD
      unfold s at hD ⊢
      by_cases hx : ε*x ≤ U <;> simp only [hx, ↓reduceIte] at hD ⊢ <;> linarith
    obtain ⟨l,ht,hc,hlo,hhi⟩ := ih (x-b.length)
    change min _ U ≤ _ at hlo
    change _ ≤ max _ L at hhi
    have ht' := hb.translate_right (n*M)
    rw [zero_add,add_comm,← Nat.cast_add,← Nat.succ_mul] at ht'
    refine ⟨_,ht.join ht',?_,?_,?_⟩
    · have htc := hb.translate_total le_rfl (n*M) W θ p 0
      rw [show total (cost W θ p 0) (l ++ b.map (translate (n*M))) =
        total (cost W θ p 0) l + total (cost W θ p 0) (b.map (translate (n*M))) by simp [total],htc]
      unfold blocks at hc ⊢
      rw [Finset.sum_range_succ,Nat.succ_mul,Nat.cast_add]
      unfold P at hcost
      linarith
    · rw [List.length_append,List.length_map,Nat.cast_add]
      have eq : blocks W θ p M (n+1) - blocks W θ (p-ε) M (n+1) =
          U + (value θ p 0 M P - value θ (p-ε) 0 M P) := by
        simp only [U,P,blocks,Finset.sum_range_succ]; ring
      rw [eq]
      rcases min_le_iff.mp hlo with h|h
      · exact min_le_of_left_le (by linarith)
      by_cases hx : ε*x ≤ U
      · exact min_le_of_left_le (by linarith [show 0 ≤ ε*M by positivity])
      · apply min_le_of_right_le
        rw [price_delta _ _ _ _ s,← eb] at hB
        simp only [s,ite_eq_right hx] at hB
        linarith
    · rw [List.length_append,List.length_map,Nat.cast_add]
      have eq : blocks W θ (p+ε) M (n+1) - blocks W θ p M (n+1) =
          L + (value θ (p+ε) 0 M P - value θ p 0 M P) := by
        simp only [L,P,blocks,Finset.sum_range_succ]; ring
      rw [eq]
      rcases le_max_iff.mp hhi with h|h
      · exact le_max_of_le_left (by linarith)
      by_cases hx : ε*x ≤ U
      · apply le_max_of_le_right
        rw [price_delta _ _ _ _ s,← eb] at hB
        simp only [s,ite_eq_left hx] at hB
        linarith
      · exact le_max_of_le_left (by linarith)

/-- Three sums of block minima suffice to test feasibility of the repair.
On a prefix of length n M, allow prefix counts from k − r to k − r/u,
where r is the length of the reserve and u is an upper bound for the
width of its bins. Both sides have slack for k/T in (1/u,1). -/
theorem repair_bracket (W : Path) (θ : ℝ) {p ε u T : ℝ}
    (he : 0 < ε) (hu : 0 < u) (M n k : ℕ)
    (ht : (↑(n*M) : ℝ) < T)
    (hslack : 2*(M:ℝ) + (T-↑(n*M))/u ≤ T-↑(n*M))
    (hlo : ε*((k:ℝ)-(T-↑(n*M))) ≤ blocks W θ p M n - blocks W θ (p-ε) M n)
    (hhi : blocks W θ (p+ε) M n - blocks W θ p M n ≤ ε*((k:ℝ)-(T-↑(n*M))/u)) :
    ∃ l : List Bin, Tiles 0 T l ∧ l.length = k ∧
      total (cost W θ p 0) l ≤ blocks W θ p M n + ε*(↑(n*M):ℝ) +
        ((θ^2*u^2/6+|p|)*(T-↑(n*M)) + 600*(account W T - account W ↑(n*M))) := by
  let r := T - (↑(n*M):ℝ)
  obtain ⟨l,hl,hc,h₁,h₂⟩ := switch_blocks W θ p he M n (k-r+M)
  have hlower : (k:ℝ)-r ≤ l.length := by
    apply (mul_le_mul_iff_right₀ he).mp
    exact (le_min (by unfold r; linarith) hlo).trans h₁
  have hupper : (l.length:ℝ) ≤ (k:ℝ)-r/u := by
    apply (mul_le_mul_iff_right₀ he).mp
    apply h₂.trans
    exact max_le (mul_le_mul_of_nonneg_left (by unfold r; linarith) he.le) hhi
  have hshort : (k:ℝ)-l.length ≤ r := by linarith
  have hlong : r ≤ ((k:ℝ)-l.length)*u := (div_le_iff₀ hu).mp (by linarith)
  obtain ⟨b,hb,hk,_,hcost⟩ := complete_count hl ht hshort hlong hu (abs_nonneg p) W θ
  refine ⟨_,hb,hk,?_⟩
  have hprice : total (cost W θ p 0) b ≤ total (cost W θ |p| 0) b := by
    rw [price_delta _ _ _ _ |p|]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_abs_self _)) (Nat.cast_nonneg _))
  rw [show total (cost W θ |p| 0) (l ++ b) = total (cost W θ |p| 0) l +
    total (cost W θ |p| 0) b by simp [total]] at hcost
  rw [show total (cost W θ p 0) (l ++ b) = total (cost W θ p 0) l +
    total (cost W θ p 0) b by simp [total]]
  linarith only [hc,hprice,hcost]

end OracleCount.HistogramAIC
