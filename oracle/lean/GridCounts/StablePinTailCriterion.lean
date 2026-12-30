module
public import GridCounts.StablePinTail
public import GridCounts.StablePinCriterion
import Mathlib.Tactic

/-! # An upper-tail test using unrestricted segment minima

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For arbitrarily large fixed B, test only charges above c√B times
the fee per bin. The width cutoff is chosen before the price range,
whose positive lower endpoint must precede the mesh limit.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def pinTailSuccess (n : ℕ) (u B c d a ε : ℝ) (p : Path × Path) : Prop :=
  let S := latticeSites 0 u
  let L := (n:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  ∃ x j, Route S 0 (u*n) x j ∧ BestPath S (fee (linePath p) id 0) x j ∧
    ∃ h ∈ Icc d a,
      let v := linePrice u h
      pinTail S 0 (u*n) (linePath p) (B/t^2) x j v (c*√B*v) ≤ h*ε*L*u

def StablePinTail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q > (0:ℝ), ∃ᶠ m : ℕ in atTop, ∃ R ≥ (1:ℝ),
    ∀ c > (0:ℝ), ∃ᶠ B : ℝ in atTop, ∀ a > (0:ℝ), ∃ d > (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u ∧ ((m*k:ℕ):ℝ)*u ≤ R ∧
        lineLaw.real {p | ¬ pinTailSuccess (m*k) u B c d a ε p} ≤ 1-q

theorem StablePinTail.stablePins (hs : StablePinTail) : StablePins := by
  intro ε hε
  obtain ⟨q,hq,hf⟩ := hs _ (half_pos hε)
  refine ⟨q/2,half_pos hq,(hf.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro m ⟨⟨R,hR,hc⟩,hm⟩
  obtain ⟨c,hc',ht⟩ := stable_pin_tail hR (half_pos hε) (half_pos hq)
  obtain ⟨B,hb,hB⟩ := ((hc c hc').and_eventually (eventually_gt_atTop 0)).exists
  refine ⟨R,hR,B,hB,?_⟩
  intro a ha
  obtain ⟨d,hd,hw⟩ := hb a ha
  refine ⟨d,hd,?_⟩
  filter_upwards [hw,ht B hB,self_mem_nhdsWithin] with u hw ht hu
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
  have h₁ := he p hpe hx hb h (hd.le.trans hh.1)
  refine hp ⟨x,j,hx,hb,h,hh,?_⟩
  exact h₁.trans ((add_le_add ht le_rfl).trans_eq (by ring))

theorem NoJump.stablePinTail (hj : NoJump) : StablePinTail := by
  intro ε hε
  refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
  filter_upwards [hj.pin_control hε (show (0:ℝ) < 1/2 by norm_num),
    eventually_gt_atTop (0:ℕ)] with m hm hm'
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm'
  refine ⟨(m:ℝ)*(2*m),one_le_mul_of_one_le_of_one_le h₁ (by linarith),?_⟩
  intro c hc
  refine (Eventually.of_forall ?_).frequently
  intro B a ha
  obtain ⟨d,hd,hw⟩ := hm a ha
  refine ⟨d,hd,?_⟩
  filter_upwards [hw,Ioo_mem_nhdsGT one_pos] with u hw hu
  obtain ⟨k,_,hk,_,hr⟩ := stable_block_window hm' hu.1 hu.2.le
  obtain ⟨E,hE,he⟩ := hw k hk
  refine ⟨k,hk,hr,(measureReal_mono ?_).trans (hE.trans_eq (by norm_num))⟩
  intro p hp
  by_contra hpe
  obtain ⟨x,j,hx,hb,h,hh,ht⟩ := he p hpe B
  have hv : 0 ≤ linePrice u h := by
    have hh' := hd.trans_le hh.1
    have hu' := hu.1
    unfold linePrice
    positivity
  refine hp ⟨x,j,hx,hb,h,hh,?_⟩
  exact (hx.pin_tail_bounds (sampleSites_finite _ _ _ hu.1) _ _ _
    (mul_nonneg (mul_nonneg hc.le (sqrt_nonneg B)) hv)).1.trans ht

theorem noJump_iff_stablePinTail : NoJump ↔ StablePinTail :=
  ⟨NoJump.stablePinTail,fun h => h.stablePins.stableWindow.noJump⟩

end OracleCount.GridCone
