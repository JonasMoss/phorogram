module
public import GridCounts.StableTollFollow
import Mathlib.Tactic

/-! # A count gap forces many savings with cheap continuations

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the subdivision count before the block scale. The cost of
losing the barriers where continuation fails is then small compared
with the interior savings forced by the gap.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_toll_follow_rate {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ N : ℕ, 0 < N ∧ ∀ A > (0:ℝ), ∀ η > (0:ℝ), ∀ P : ℕ,
      ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
        (m:ℝ) ≤ (k:ℝ)*u → 2*(((m*k:ℕ):ℝ)*u) ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ min (1/4) (a/(N+1)) →
        16*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) →
        let t := (1/u)^((1:ℝ)/5)
        let n := m*k
        let L := (n:ℝ)*u
        let S := latticeSites 0 u
        let v := linePrice u (2*h)
        let K := ⌈a/h⌉₊
        N < K ∧ a ≤ (K:ℝ)*h ∧ (K:ℝ)*h ≤ 2*a ∧
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          Route S 0 (u*(n+n:ℕ)) x j → BestPath S (fee (linePath p) id 0) x j →
          ∃ w : ℝ, (w = -v ∨ w = v) ∧
            ((tollObstacles S 0 (linePath p) x j K w).card:ℝ)*K ≤ η*(2*L)*t ∧
            v*(ε/2*L*t) < tollFollowTail S 0 (linePath p) x j K P N w (A*K*v) := by
  filter_upwards [stable_toll_interior_rate hε (half_pos hq),eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR
  obtain ⟨B,hB,hb⟩ := stable_negative_count hR (half_pos hq)
  obtain ⟨N,hN⟩ := exists_nat_gt (16*B/ε)
  have hN' : 0 < N := Nat.cast_pos.mp (lt_trans (by positivity) hN)
  refine ⟨N,hN',?_⟩
  intro A hA η hη P
  obtain ⟨a,ha,he⟩ := hm R hR A hA η hη P
  refine ⟨a,ha,?_⟩
  filter_upwards [he,hb,self_mem_nhdsWithin] with u he hb hu k hl hr h hh hh' hd t n L S v K
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hv : 0 < v := by unfold v linePrice; positivity
  have hk : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left ((Nat.cast_pos.mpr hm').trans_le hl) hu.le)
  have hn : 0 < n := Nat.mul_pos hm' hk
  have hL : 1 ≤ L := by
    have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm'
    unfold L n
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm₁ (hm₁.trans hl)
  have hn' := Nat.add_pos_left hn n
  have hr' : ((n+n:ℕ):ℝ)*u ≤ R := by rw [Nat.cast_add,add_mul,← two_mul]; exact hr
  have hsmall : |2*h| < 1 := by
    rw [abs_of_pos (by positivity : 0 < 2*h)]
    linarith only [(le_min_iff.mp hh').1]
  have hcap := (le_div_iff₀ (by positivity : 0 < (N:ℝ)+1)).mp (le_min_iff.mp hh').2
  have hK : N < K := Nat.cast_lt (α:=ℝ) |>.mp (lt_of_lt_of_le
    ((lt_div_iff₀ hh).mpr (by linarith only [hcap,hh])) (Nat.le_ceil _))
  obtain ⟨hlo,hhi,E,hE,he⟩ := he k hl hr h hh
    (by linarith only [hcap,mul_nonneg hh.le (Nat.cast_nonneg (α:=ℝ) N)]) hd
  obtain ⟨F,hF,hf⟩ := hb (n+n) hn' hr'
  refine ⟨hK,hlo,hhi,E ∪ F,(measureReal_union_le _ _).trans
    ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hp₁,hp₂⟩ := not_or.mp hp
  obtain ⟨w,hw,hw₁,hw₂⟩ := he p hp₁ hx ox
  refine ⟨w,hw,hw₁,?_⟩
  change w = -v ∨ w = v at hw
  obtain ⟨β,hβ,hew⟩ : ∃ β, |β| = 2*h ∧ linePrice u β = w := by
    rcases hw with ha|ha
    · exact ⟨-(2*h),by rw [abs_neg,abs_of_pos (by positivity : 0 < 2*h)],
        by rw [ha]; unfold v linePrice; ring⟩
    · exact ⟨2*h,abs_of_pos (by positivity),ha.symm⟩
  have hg := hx.toll_gain_bound ox hu hn' rfl (show |β| < 1 by rw [hβ,← abs_of_pos (by positivity : 0 < 2*h)]; exact hsmall) (hf p hp₂)
  rw [hew,hβ,show B*(2*h)*u = B*v*t by
    unfold v linePrice
    rw [show B*(2*h*(u^3)^((2:ℝ)/5))*t = B*(2*h)*(t*(u^3)^((2:ℝ)/5)) by ring,
      (jump_units hu (show t = _ from rfl)).2.1]] at hg
  have hs := sampleSites_finite 0 0 (u*(n+n:ℕ)) hu
  have hd' := hx.toll_follow_tail (K:=K) (P:=P) (N:=N) hs
    (show 0 ≤ A*K*v by positivity) (linePath p) w
  have hBN : 16*B ≤ N*ε*L := ((div_lt_iff₀ hε).mp hN).le.trans
    (le_mul_of_one_le_right (by positivity) hL)
  change v*(ε*L*t) < tollInterior S 0 (linePath p) x j K P w (A*K*v) at hw₂
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) N)
  linarith only [hd',hg,mul_le_mul_of_nonneg_right hBN (mul_pos hv ht).le,
    mul_lt_mul_of_pos_left hw₂ (Nat.cast_pos (α:=ℝ) |>.mpr hN')]

end OracleCount.GridCone
