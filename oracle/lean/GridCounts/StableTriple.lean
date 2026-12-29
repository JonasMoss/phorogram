module
public import GridCounts.StableNearBudget
public import GridCounts.StableDetourMark
public import GridCounts.StableFar
public import GridCounts.StablePruneTriple
import Mathlib.Tactic

/-! # Uniform geometry of every near optimizer

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Keep a best subsequence with negative unit price. Each lost knot
can spoil at most three triples. The remaining triples obey the
same marking bound as an optimum on the entire lattice.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u L t a B ε q R : ℝ} {k : ℕ}

theorem turnNear.triples {x : ℕ → ℝ} {j : ℕ} {W : ℝ → ℝ}
    (hx : turnNear (latticeSites 0 u) 0 (u*k) (ε*L*u) W x j)
    (hu : 0 < u) (ht : 0 < t) (hut : u*t^5 = 1) (hL : 1 ≤ L) (hε : 0 < ε)
    (h : ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (ε*L*u) W y m →
      BestPath (x '' Iic j) (fee W id (linePrice u (-1))) y m →
      ((badTriple W B a y m).card:ℝ) ≤ 3*ε*t) :
    ((badTriple W B a x j).card:ℝ) ≤ 6*ε*L*t := by
  obtain ⟨y,m,hy,hb,hm,hd⟩ := hx.prune (sampleSites_finite _ _ _ hu) ht hut
  have hc : (badTriple W B a x j).card ≤ (badTriple W B a y m).card + 3*(j-m) := by
    unfold badTriple
    convert prune_triple hx.1 hy.1 hb.mem (fun l p r => ¬(p-l ≤ B ∧ a ≤ |W p - splitChord W p l r|)) using 1 <;> congr! 8
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_ofNat] at hc'
  rw [show ε*L*u*t^6 = ε*L*t by linear_combination ε*L*t*hut] at hd
  linarith only [h hy hb,hc',hd,le_mul_of_one_le_right (mul_pos hε ht).le hL]

theorem stable_triples (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) x j →
            ((badTriple (linePath p) (B/t^2) (a/t^4) x j).card:ℝ) ≤ ε*L*t := by
  obtain ⟨K,hK,hb⟩ := stable_near_budget hR (half_pos hq)
  let δ := min 1 (ε/6)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  let a := markCut K δ
  have ha : 0 < a := exp_pos _
  refine ⟨a^3/2,by positivity,exp (K/δ),exp_pos _,δ,hδ,?_⟩
  filter_upwards [self_mem_nhdsWithin,hb,mark_rare hK hδ (half_pos hq)] with u hu hb hf k hk hl hr
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  have hut := (jump_units hu (show t = _ from rfl)).1
  obtain ⟨E,hE,he⟩ := hb k hk hl hr
  obtain ⟨F,hF,hf⟩ := hf k hk
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx
  have hδ' : 6*δ ≤ ε := by linarith only [show δ ≤ ε/6 from min_le_right _ _]
  refine le_trans (hx.triples hu ht hut hl hδ ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hδ' (zero_le_one.trans hl)) ht.le)
  intro y m hy hh
  have hd : δ*((k:ℝ)*u)*u ≤ k*u*u := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (zero_le_one.trans hl) (min_le_left _ _)) hu.le
  have hbudget := he p (fun h => hp (Or.inl h)) (hy.mono hd)
  have hm := hf p (fun h => hp (Or.inr h)) (show |(-1:ℝ)| ≤ 1 by norm_num) hy.1 hh hbudget
  exact badTriple_mark ht ha hK hδ hy.1.inc hbudget hm

end OracleCount.GridCone
