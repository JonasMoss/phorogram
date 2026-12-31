module
public import GridCounts.StableTollRunCross
import Mathlib.Tactic

/-! # A price gap forces long stretches of expensive exchanges

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the relative length before the slope multiplier and the price.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_toll_run_rate {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ ρ > (0:ℝ), ∃ A₀ > (0:ℝ), ∀ A ≥ A₀,
      ∃ a > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
        (m:ℝ) ≤ (k:ℝ)*u → 2*(((m*k:ℕ):ℝ)*u) ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ min a (1/4) →
        16*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) →
        let t := (1/u)^((1:ℝ)/5)
        let n := m*k
        let L := (n:ℝ)*u
        let S := latticeSites 0 u
        let v := linePrice u (2*h)
        let K := ⌈a/h⌉₊
        a ≤ (K:ℝ)*h ∧ (K:ℝ)*h ≤ 2*a ∧
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          Route S 0 (u*(n+n:ℕ)) x j → BestPath S (fee (linePath p) id 0) x j →
          ∃ w : ℝ, (w = -v ∨ w = v) ∧
            tollRuns S (linePath p) x j K w (A*v) (D/t^2) ρ (ε*L*t/(80*A)) := by
  have hq' : 0 < q/2 := by positivity
  filter_upwards [stable_toll_peak_rate hε hq',eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR
  obtain ⟨A₀,hA₀,hf⟩ := hm R hR
  obtain ⟨B,hB,hg⟩ := stable_negative_count hR hq'
  let ρ := ε/(2560*B)
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,hρ,A₀,hA₀,?_⟩
  intro A hA'
  have hA := hA₀.trans_le hA'
  obtain ⟨a,ha,D,hD,hf⟩ := hf A hA'
  refine ⟨a,ha,D,hD,?_⟩
  filter_upwards [hf,hg,self_mem_nhdsWithin]
    with u hf hg hu k hl hr h hh hh' hd t n L S v K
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
  have he : ((n+n:ℕ):ℝ)*u = 2*L := by rw [Nat.cast_add,add_mul,two_mul]
  have hn' := Nat.add_pos_left hn n
  have hr' : ((n+n:ℕ):ℝ)*u ≤ R := by rw [he]; exact hr
  obtain ⟨hh',hsmall⟩ := le_min_iff.mp hh'
  obtain ⟨hlow,hhigh,E,hE,he'⟩ := hf k hl hr h hh hh' hd
  obtain ⟨J,hJ,hj⟩ := hg (n+n) hn' hr'
  refine ⟨hlow,hhigh,E ∪ J,(measureReal_union_le _ _).trans ((add_le_add hE hJ).trans_eq
    (by ring)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hpE,hpJ⟩ := not_or.mp hp
  obtain ⟨w,hw,hw'⟩ := he' p hpE hx ox
  have hs := sampleSites_finite 0 0 (u*(n+n:ℕ)) hu
  have hprice : linePrice u (-(2*h)) = -v := by unfold v linePrice; ring
  obtain ⟨β,hβ',hew⟩ : ∃ β, |β| = 2*h ∧ linePrice u β = w := by
    rcases hw with h'|h'
    · exact ⟨-(2*h),by rw [abs_neg,abs_of_pos (by positivity : 0 < 2*h)],hprice.trans h'.symm⟩
    · exact ⟨2*h,abs_of_pos (by positivity),h'.symm⟩
  have hg := hx.toll_gain_bound ox hu hn' rfl (show |β| < 1 by
    rw [hβ']; linarith only [hsmall]) (hj p hpJ)
  rw [hew,hβ',show B*(2*h)*u = B*v*t by
    unfold v linePrice
    rw [show B*(2*h*(u^3)^((2:ℝ)/5))*t = B*(2*h)*(t*(u^3)^((2:ℝ)/5)) by ring,
      (jump_units hu (show t = _ from rfl)).2.1]] at hg
  rw [show ε*L*t/(40*A) = ε*L*t/(80*A)+ε*L*t/(80*A) by ring] at hw'
  refine ⟨w,hw,hw'.runs hx hs (mul_pos hA hv) hρ ?_⟩
  calc
    _ ≤ 32*ρ*(B*v*t) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = ε*v*t/80 := by unfold ρ; field_simp; ring
    _ ≤ ε*v*t/80*L := le_mul_of_one_le_right (by positivity) hL
    _ = A*v*(ε*L*t/(80*A)) := by field_simp

end OracleCount.GridCone
