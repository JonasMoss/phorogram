module
public import GridCounts.StableReturn
public import GridCounts.StableVisitCrossJoin
import Mathlib.Tactic

/-! # Following a second sample between two returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Keep every knot of the returning section. Optimality on the second
sample bounds its price-zero cost on the first, up to the two split
costs and the price times the number of edges compared.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {W V : ℝ → ℝ} {x y : ℕ → ℝ} {a b c d j m : ℕ} {l r H s p : ℝ}

/-- Use only the specified sites in the connection. Since its length is
fixed and its knots are strictly increasing, it must use every one. -/
private theorem visit_return_connect (hl : l ∈ S) (hr : r ∈ S) (hcd : c ≤ d)
    (hm : ∀ i, c ≤ i → i ≤ d → y i ∈ S)
    (hi : ∀ i, c ≤ i → i < d → y i < y (i+1))
    (h₁ : l < y c) (h₂ : y d < r) (F : ℝ → ℝ → ℝ) :
    ∃ z, Route S l r z (d-c+2) ∧ (∀ i, c ≤ i → i ≤ d → ∃ k ≤ d-c+2, z k = y i) ∧
      pathCost F z 0 (d-c+2) = F l (y c) + pathCost F y c d + F (y d) r := by
  let A := insert l (insert r ((Icc c d).image y))
  have hA (i) (hi : c ≤ i) (hi' : i ≤ d) : y i ∈ A :=
    mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem y (mem_Icc.mpr ⟨hi,hi'⟩)))
  have sub : ∀ t ∈ A, t ∈ S := by
    intro t ht
    simp only [A,mem_insert,mem_image,mem_Icc] at ht
    rcases ht with rfl|rfl|⟨i,⟨hc,hd⟩,rfl⟩
    · exact hl
    · exact hr
    · exact hm i hc hd
  have hy : Route (A : Set ℝ) (y c) (y d) (fun i => y (c+i)) (d-c) :=
    ⟨rfl,by simp [Nat.add_sub_of_le hcd],fun i h => hA _ (by omega) (by omega),
      fun i h => hi _ (by omega) (by omega)⟩
  have he : y (c+(d-c)) = y d := congrArg y (Nat.add_sub_of_le hcd)
  obtain ⟨z,hz,ez⟩ := visit_connect hy (a:=l) (b:=r) (by simp [A]) (by simp [A])
    (Nat.zero_le (d-c)) le_rfl h₁ (he.trans_lt h₂) F
  rw [Nat.sub_zero] at hz ez
  rw [visit_path_slice F y hcd,he] at ez
  refine ⟨z,⟨hz.left,hz.right,fun i h => sub _ (hz.mem i h),hz.inc⟩,?_,ez⟩
  have hs : (Icc 0 (d-c+2)).image z ⊆ A := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact hz.mem i (mem_Icc.mp hi).2
  have eq : (Icc 0 (d-c+2)).image z = A := by
    apply eq_of_subset_of_card_le hs
    rw [card_image_of_injOn (fun i hi k hk => hz.mono.injOn
      (mem_Icc.mp hi).2 (mem_Icc.mp hk).2),Nat.card_Icc]
    have h := card_insert_le l (insert r ((Icc c d).image y))
    have h' := card_insert_le r ((Icc c d).image y)
    have h'' : ((Icc c d).image y).card ≤ d+1-c := by
      simpa only [Nat.card_Icc] using card_image_le (s:=Icc c d) (f:=y)
    unfold A
    omega
  intro i hc hd
  have ht := hA i hc hd
  rw [← eq] at ht
  obtain ⟨k,hk,h⟩ := mem_image.mp ht
  exact ⟨k,(mem_Icc.mp hk).2,h⟩

theorem visit_return_route (hx : Route S l r x j) (hy : BestPath S (fee V id p) y m)
    (hab : a < b) (hb : b < j) (hcd : c < d) (hd : d ≤ m) (hs : 0 < s)
    (hl : closeReturn W H s (x a) (y c) (x (a+1)))
    (hr : closeReturn W H s (x b) (y d) (x (b+1)))
    {e f : ℝ} (he : ∀ i, a ≤ i → i ≤ b+1 → V (x i) = W (x i) - (e + f*x i))
    (hf : ∀ i, c ≤ i → i ≤ d → V (y i) = W (y i) - (e + f*y i)) :
    ∃ z n, Route S (x a) (x (b+1)) z n ∧ (∀ i, c ≤ i → i ≤ d → ∃ k ≤ n, z k = y i) ∧
      pathCost (fee W id 0) z 0 n ≤ pathCost (fee W id 0) x a (b+1) +
        (4*H^2/s + |p| * (((b+1-a:ℕ):ℝ) + ((d-c:ℕ):ℝ) + 2)) := by
  let T := {t ∈ S | V t = W t - (e + f*t)}
  have hm (i) (hc : c ≤ i) (hi : i ≤ d) : y i ∈ T :=
    ⟨hy.mem i (hi.trans hd),hf i hc hi⟩
  have hv : ∀ t ∈ T, W t = V t - (-e + -f*t) := by
    intro t ht
    rw [ht.2]
    ring
  have oy := hy.visit_record_section (T:=T) hcd.le hd (fun _ h => h.1) hm hv
  obtain ⟨v,hv',_,ev⟩ := visit_return_connect (hm c le_rfl hcd.le) (hm d hcd.le le_rfl)
    (show a+1 ≤ b from hab) (fun i h h' => ⟨hx.mem _ (by omega),he _ (by omega) (by omega)⟩)
    (fun i _ h => hx.inc i (by omega)) (sub_pos.mp (hs.trans_le hl.2.1))
    (sub_pos.mp (hs.trans_le hr.1)) (fee W id 0)
  have cmp := oy.best v _ hv'.left (hv'.right.trans (congrArg y (Nat.add_sub_of_le hcd.le).symm))
    hv'.mem hv'.inc
  rw [fee_path_price W id p,fee_path_price W id p v,visit_path_slice _ y hcd.le,ev,
    show b-(a+1)+2 = b+1-a by omega] at cmp
  obtain ⟨z,hz,hk,ez⟩ := visit_return_connect (hx.mem a (by omega)) (hx.mem (b+1) hb)
    hcd.le (fun i _ h => hy.mem i (h.trans hd)) (fun i _ h => hy.inc i (h.trans_le hd))
    (sub_pos.mp (hs.trans_le hl.1)) (sub_pos.mp (hs.trans_le hr.2.1)) (fee W id 0)
  refine ⟨z,_,hz,hk,?_⟩
  rw [ez,visit_path_ends _ x hab,show 4*H^2/s = 2*H^2/s + 2*H^2/s by ring]
  linarith only [cmp,hl.cost hs,hr.cost hs,abs_nonneg p,
    mul_le_mul_of_nonneg_left (le_abs_self p) (Nat.cast_nonneg (α:=ℝ) (b+1-a)),
    mul_le_mul_of_nonneg_left (neg_le_abs p) (Nat.cast_nonneg (α:=ℝ) (d-c))]

end OracleCount.GridCone
