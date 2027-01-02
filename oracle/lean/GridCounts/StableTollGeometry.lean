module
public import GridCounts.StableTollLocal
public import GridCounts.StableSiteFiber
import Mathlib.Tactic

/-! # Forced visits inside a nearly optimal signed prefix

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Replace any subpath spanning a possible return by the two edges through
that return. For a single edge the price is paid once. For an exchange
of one knot the prices cancel.
-/

open Set (Icc)
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r a d z b v γ : ℝ} {P : Finset ℝ}
  {x y : ℕ → ℝ} {j m i k : ℕ} {F : ℝ → ℝ → ℝ} {W : ℝ → ℝ}

theorem Route.pinToll_exchange (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (ha : UsesSite x j a) (hd : UsesSite x j d)
    (hy : Route S l d y m) (hc : pathCost F y 0 m ≤ segmentValue S l d F + γ)
    (hik : i ≤ k) (hk : k ≤ m) (hl : y i < a) (hr : a < y k) :
    pinToll S l a d F ≤ γ + (F (y i) a + F a (y k) - pathCost F y i k) := by
  have has : a ∈ S := by
    obtain ⟨s,hj,rfl⟩ := ha
    exact hx.mem s hj
  have hl' : Route S l (y i) y i :=
    ⟨hy.left,rfl,fun n hn => hy.mem n ((hn.trans hik).trans hk),
      fun n hn => hy.inc n (hn.trans_le (hik.trans hk))⟩
  let w (n : ℕ) := y (k+n)
  have hr' : Route S (y k) d w (m-k) := by
    refine ⟨rfl,by simp [w,Nat.add_sub_of_le hk,hy.right],fun n hn => hy.mem _ (by omega),?_⟩
    intro n hn
    unfold w
    rw [← Nat.add_assoc]
    exact hy.inc _ (by omega)
  have hw : pathCost F w 0 (m-k) = pathCost F y k m := by
    simpa only [Nat.zero_add,Nat.add_sub_of_le hk] using
      pathCost_shift F (x:=w) (y:=y) (a:=0) (b:=k) (m:=m-k) (fun n _ => by simp [w])
  obtain ⟨u,n,hu,⟨t,ht,he,_,_⟩,hu'⟩ := mem_routeCosts.mp (hl'.join_short hr' has hl hr
    (le_max_left _ (y k-a)) (le_max_right _ _) F)
  have hm := (hx.pinToll_min hs ha hd (hr.le.trans (hy.site hk).2.2) F).2
    (mem_routeCosts.mpr ⟨u,n,hu,⟨t+1,by omega,he⟩,hu'⟩)
  rw [hw] at hm
  linarith only [hc,hm,pathCost_add F y (Nat.zero_le i) hik,pathCost_add F y (Nat.zero_le k) hk]

/-- The signed split cost minus its price. -/
def tollSplit (W : ℝ → ℝ) (a p b : ℝ) :=
  (b-a)/((p-a)*(b-p)) * ((W p - splitChord W p a b)^2 - (splitRadius p a b)^2)

theorem tollSplit_fee (W : ℝ → ℝ) (v : ℝ) {p : ℝ} (hl : a < p) (hr : p < b) :
    fee W id v a p + fee W id v p b =
      fee W id v a b + v + tollSplit W a p b := by
  have h := split_fee_identity W hl hr
  unfold tollSplit
  unfold fee at h ⊢
  linarith only [h]

theorem Route.tollSpan_insert (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (ha : UsesSite x j a) (hd : UsesSite x j d) (haz : a ≤ z) (hbd : b ≤ d)
    (hg : (a = z ∧ d = b) ∨ ∀ p ∈ P, p ≤ a ∨ d ≤ p)
    (hy : Route S l d y m)
    (hc : pathCost (fee W id v) y 0 m ≤ segmentValue S l d (fee W id v) + γ)
    (hi : i < m) (hl : y i < a) (hr : a < y (i+1)) :
    tollSpan S l P x j (fee W id v) z b ≤ γ + v + tollSplit W (y i) a (y (i+1)) := by
  have h := hx.pinToll_exchange hs ha hd hy hc i.le_succ hi hl hr
  rw [pathCost_single,tollSplit_fee W v hl hr] at h
  refine le_trans (b:=pinToll S l a d (fee W id v)) ?_ (by linarith only [h])
  rcases hg with ⟨rfl,rfl⟩|hg
  · exact tollSpan_le
  exact tollSpan_le_return ha hd haz hbd hg

theorem Route.tollSpan_swap (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (ha : UsesSite x j a) (hd : UsesSite x j d) (haz : a ≤ z) (hbd : b ≤ d)
    (hg : (a = z ∧ d = b) ∨ ∀ p ∈ P, p ≤ a ∨ d ≤ p)
    (hy : Route S l d y m)
    (hc : pathCost (fee W id v) y 0 m ≤ segmentValue S l d (fee W id v) + γ)
    (hi : i+2 ≤ m) (hl : y i < a) (hr : a < y (i+2)) :
    tollSpan S l P x j (fee W id v) z b ≤ γ +
      (tollSplit W (y i) a (y (i+2)) - tollSplit W (y i) (y (i+1)) (y (i+2))) := by
  have h := hx.pinToll_exchange hs ha hd hy hc (by omega : i ≤ i+2) hi hl hr
  rw [← pathCost_add _ _ i.le_succ (Nat.le_succ (i+1)),pathCost_single,pathCost_single,
    tollSplit_fee W v hl hr,tollSplit_fee W v (hy.inc i (by omega)) (hy.inc _ hi)] at h
  refine le_trans (b:=pinToll S l a d (fee W id v)) ?_ (by linarith only [h])
  rcases hg with ⟨rfl,rfl⟩|hg
  · exact tollSpan_le
  exact tollSpan_le_return ha hd haz hbd hg

end OracleCount.GridCone
