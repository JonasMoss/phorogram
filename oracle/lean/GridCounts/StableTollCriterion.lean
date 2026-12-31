module
public import GridCounts.StableTollPrice
public import GridCounts.StablePinTailCriterion
import Mathlib.Tactic

/-! # An upper-tail test after allowing earlier returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose a second, arbitrarily coarse but mesh-independent, width cutoff
before the range of prices. Only tolls that survive minimization over
earlier returns and later prefix endpoints remain to be estimated.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def tollTailSuccess (n : ℕ) (u B C c d a ε : ℝ) (p : Path × Path) : Prop :=
  let S := latticeSites 0 u
  let L := (n:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  ∃ x j, Route S 0 (u*n) x j ∧ BestPath S (fee (linePath p) id 0) x j ∧
    ∃ h ∈ Icc d a,
      let v := linePrice u h
      tollTail S 0 (u*n) (linePath p) (B/t^2) (C/t^2) x j v (c*√B*v) ≤ h*ε*L*u

def StableTollTail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q > (0:ℝ), ∃ᶠ m : ℕ in atTop, ∃ R ≥ (1:ℝ),
    ∀ c > (0:ℝ), ∃ᶠ B : ℝ in atTop, ∃ C ≥ B, ∀ a > (0:ℝ), ∃ d > (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u ∧ ((m*k:ℕ):ℝ)*u ≤ R ∧
        lineLaw.real {p | ¬ tollTailSuccess (m*k) u B C c d a ε p} ≤ 1-q

theorem StableTollTail.stablePinTail (hs : StableTollTail) : StablePinTail := by
  intro ε hε
  obtain ⟨q,hq,hf⟩ := hs _ (half_pos hε)
  refine ⟨q/2,half_pos hq,(hf.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro m ⟨⟨R,hR,hc⟩,hm⟩
  refine ⟨R,hR,fun c hc' => (hc c hc').mono ?_⟩
  rintro B ⟨C,_,hb⟩ a ha
  obtain ⟨a₀,ha₀,ht⟩ := stable_toll_tail hR C (half_pos hε) (half_pos hq)
  obtain ⟨d,hd,hw⟩ := hb _ (lt_min ha ha₀)
  refine ⟨d,hd,?_⟩
  filter_upwards [hw,ht,self_mem_nhdsWithin] with u hw ht hu
  change 0 < u at hu
  obtain ⟨k,hk,hr,hf⟩ := hw
  have hk' : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left
    ((Nat.cast_pos.mpr hm).trans_le hk) hu.le)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl : 1 ≤ ((m*k:ℕ):ℝ)*u := by
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm' (hm'.trans hk)
  obtain ⟨E,hE,he⟩ := ht _ (Nat.mul_pos hm hk') hl hr
  refine ⟨k,hk,hr,(measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hE hf).trans_eq (by ring)))⟩
  intro p hp
  apply or_iff_not_imp_left.mpr
  rintro hpe ⟨x,j,hx,hb,h,hh,ht⟩
  have h₁ := he p hpe hx hb h (hd.le.trans hh.1) (hh.2.trans (min_le_right _ _))
    (B/((1/u)^((1:ℝ)/5))^2) (c*√B*linePrice u h)
  refine hp ⟨x,j,hx,hb,h,⟨hh.1,hh.2.trans (min_le_left _ _)⟩,?_⟩
  exact (sub_le_iff_le_add.mp h₁).trans ((add_le_add le_rfl ht).trans_eq (by ring))

theorem StablePinTail.stableTollTail (hs : StablePinTail) : StableTollTail := by
  intro ε hε
  obtain ⟨q,hq,hf⟩ := hs ε hε
  refine ⟨q,hq,hf.mono ?_⟩
  rintro m ⟨R,hR,hc⟩
  refine ⟨R,hR,fun c hc' => (hc c hc').mono ?_⟩
  intro B hb
  refine ⟨B,le_rfl,?_⟩
  intro a ha
  obtain ⟨d,hd,hw⟩ := hb a ha
  refine ⟨d,hd,?_⟩
  filter_upwards [hw] with u hw
  obtain ⟨k,hk,hr,hf⟩ := hw
  refine ⟨k,hk,hr,(measureReal_mono ?_).trans hf⟩
  rintro p hp ⟨x,j,hx,hb,h,hh,ht⟩
  exact hp ⟨x,j,hx,hb,h,hh,(tollTail_le _ _ _ _ _ _ _ _ _ _).trans ht⟩

theorem noJump_iff_stableTollTail : NoJump ↔ StableTollTail :=
  noJump_iff_stablePinTail.trans ⟨StablePinTail.stableTollTail,StableTollTail.stablePinTail⟩

end OracleCount.GridCone
