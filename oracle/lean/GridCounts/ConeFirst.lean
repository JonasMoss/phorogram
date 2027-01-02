module
public import GridCounts.ConeNoTie
import Mathlib.Tactic

/-! # Uniqueness of the first step on a countable grid

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Only countably many
continuation costs are possible on the grid. The future starts at the
earlier of the two first knots, even for the path taking the longer step.
-/

open Set MeasureTheory OracleCount.Penalised.Local
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {x y : ℕ → ℝ} {n m : ℕ} {price : ℝ}

/-- Omit just the noise cost of the very first edge. -/
private def rest (price : ℝ) (x : ℕ → ℝ) (n : ℕ) (Y : ℝ → ℝ) :=
  targetBias id (x 0) (x 1) + price + pathCost (fee Y id price) x 1 n

private def rests (S : Set ℝ) (price : ℝ) : Set ((ℝ → ℝ) → ℝ) :=
  {f | ∃ (n : ℕ) (x : ℕ → ℝ), 1 ≤ n ∧ (∀ i ≤ n, x i ∈ S) ∧ f = rest price x n}

private theorem rests_meas {f : (ℝ → ℝ) → ℝ} (h : f ∈ rests S price) : Measurable f := by
  obtain ⟨n,x,_,_,rfl⟩ := h
  unfold rest pathCost fee energy
  fun_prop

private theorem countable_rests (hs : S.Countable) (price : ℝ) : (rests S price).Countable := by
  let := hs.to_subtype
  let pad := fun (n : ℕ) (x : Fin (n+1) → S) (i : ℕ) =>
    if hi : i ≤ n then (x ⟨i,Nat.lt_succ_of_le hi⟩).val else (0:ℝ)
  refine (countable_iUnion fun n => countable_range
    (fun x : Fin (n+1) → S => rest price (pad n x) n)).mono ?_
  rintro _ ⟨n,x,hn,hm,rfl⟩
  let y := fun i : Fin (n+1) => (⟨x i,hm i (Nat.le_of_lt_succ i.isLt)⟩ : S)
  have he (i : ℕ) (hi : i ≤ n) : pad n y i = x i := by simp [pad,y,hi]
  refine mem_iUnion.mpr ⟨n,y,?_⟩
  funext Y
  dsimp only [rest]
  rw [he 0 (Nat.zero_le n),he 1 hn]
  congr 1
  unfold pathCost
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (Finset.mem_Ico.mp hi).2
  rw [he i h.le,he (i+1) h]

private theorem split_first {p : Path × Path} {t : ℝ}
    (hx : BestPath S (fee (linePath p) id price) x n) (hn : 1 ≤ n) (ht : t ≤ x 1) :
    pathCost (fee (linePath p) id price) x 0 n =
      (linePath p (x 1) - linePath p (x 0))^2/(x 1-x 0) + rest price x n (futurePath t p) := by
  have he : pathCost (fee (linePath p) id price) x 1 n =
      pathCost (fee (futurePath t p) id price) x 1 n := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hi
    simp only [fee,energy,futurePath,max_eq_right (ht.trans (hx.ordered hl hr.le)),
      max_eq_right (ht.trans (hx.ordered (by omega) hr)),sub_sub_sub_cancel_right]
  rw [← pathCost_add _ _ (show 0 ≤ 1 by decide) hn,he,pathCost_single]
  simp only [fee,energy,rest,zero_add,add_assoc]

def uniqueFirst (S : Set ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ {x y : ℕ → ℝ} {n m : ℕ}, BestPath S F x n → BestPath S F y m →
    1 ≤ n → 1 ≤ m → x 0 = y 0 → x n = y m → x 1 = y 1

theorem uniqueFirst_ae (hs : S.Countable) (price : ℝ) :
    ∀ᵐ p ∂lineLaw, uniqueFirst S (fee (linePath p) id price) := by
  have hc := countable_rests hs price
  have all : ∀ᵐ p ∂lineLaw, ∀ s ∈ S, ∀ t ∈ S, ∀ w ∈ S, ∀ f ∈ rests S price,
      ∀ g ∈ rests S price, s < t → t < w →
      (linePath p t-linePath p s)^2/(t-s) + f (futurePath t p) ≠
      (linePath p w-linePath p s)^2/(w-s) + g (futurePath t p) := by
    refine (ae_ball_iff hs).mpr fun s _ => (ae_ball_iff hs).mpr fun t _ =>
      (ae_ball_iff hs).mpr fun w _ => (ae_ball_iff hc).mpr fun f hf =>
      (ae_ball_iff hc).mpr fun g hg => ?_
    by_cases h : s < t ∧ t < w
    · exact (no_first_tie h.1 h.2 (rests_meas hf) (rests_meas hg)).mono fun _ he _ _ => he
    · exact .of_forall fun _ h1 h2 => (h ⟨h1,h2⟩).elim
  filter_upwards [all] with p he
  have ge {x y : ℕ → ℝ} {n m : ℕ} (hx : BestPath S (fee (linePath p) id price) x n)
      (hy : BestPath S (fee (linePath p) id price) y m) (hn : 1 ≤ n) (hm : 1 ≤ m)
      (h0 : x 0 = y 0) (hend : x n = y m) : y 1 ≤ x 1 := by
    by_contra! hlt
    have hcost := le_antisymm (hx.best y m h0.symm hend.symm hy.mem hy.inc)
      (hy.best x n h0 hend hx.mem hx.inc)
    rw [split_first hx hn le_rfl, split_first hy hm hlt.le, ← h0] at hcost
    exact he _ (hx.mem 0 (Nat.zero_le _)) _ (hx.mem 1 hn) _ (hy.mem 1 hm)
      _ ⟨n,x,hn,hx.mem,rfl⟩ _ ⟨m,y,hm,hy.mem,rfl⟩ (hx.inc 0 hn) hlt hcost
  intro x y n m hx hy hn hm h0 hend
  exact le_antisymm (ge hy hx hm hn h0.symm hend.symm) (ge hx hy hn hm h0 hend)

end OracleCount.GridCone
