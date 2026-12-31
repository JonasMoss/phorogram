module
public import GridCounts.StableTollNearPeaks
import Mathlib.Tactic

/-! # A price gap forces expensive returns despite nearby visits

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Pick the sign after the sample. For each start the endpoint maximizes
adjusted savings and every signed optimizer there visits nearby.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_toll_peak_rate {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ A₀ > (0:ℝ), ∀ A ≥ A₀,
      ∃ a > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
        (m:ℝ) ≤ (k:ℝ)*u → 2*(((m*k:ℕ):ℝ)*u) ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ a →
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
            tollNearPeaks S (linePath p) x j K w (A*v) (D/t^2) (ε*L*t/(40*A)) := by
  have hq' : 0 < q/3 := by positivity
  filter_upwards [stable_toll_starts_rate hε hq',eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR
  obtain ⟨A₀,hA₀,hf⟩ := hm R hR
  refine ⟨A₀,hA₀,?_⟩
  intro A hA'
  have hA := hA₀.trans_le hA'
  obtain ⟨b,hb,hf⟩ := hf A hA'
  obtain ⟨c,hc,D,hD,hg⟩ := stable_reveal_plan hR (show 0 < ε/(80*A) by positivity) hq'
  let a := min (b/2) (c/2)
  have ha : 0 < a := by unfold a; positivity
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
  have hl' : 1 ≤ ((n+n:ℕ):ℝ)*u := by rw [he]; linarith
  have hr' : ((n+n:ℕ):ℝ)*u ≤ R := by rw [he]; exact hr
  have hlow : a ≤ (K:ℝ)*h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hhigh : (K:ℝ)*h ≤ 2*a := by
    have ht' := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (show 0 ≤ a/h by positivity)).le hh.le
    rw [add_mul,div_mul_cancel₀ _ hh.ne'] at ht'
    unfold K
    linarith only [ht',hh']
  refine ⟨hlow,hhigh,?_⟩
  have h₁ : a ≤ b/2 := min_le_left ..
  have h₂ : a ≤ c/2 := min_le_right ..
  have hch : |2*h| ≤ c := by
    rw [abs_of_pos (by positivity : 0 < 2*h)]
    linarith only [hh',h₂]
  obtain ⟨E,hE,he'⟩ := hf k hl hr h hh (by linarith only [hh',h₁,hb]) hd K
    (by linarith only [h₁,hhigh])
  obtain ⟨F,hF,hf'⟩ := hg (n+n) hn' hl' hr' (-(2*h)) (by rwa [abs_neg])
    (tollPeakPlan _ (A*v))
  obtain ⟨J,hJ,hj⟩ := hg (n+n) hn' hl' hr' (2*h) hch (tollPeakPlan _ (A*v))
  have hef := (measureReal_union_le (μ:=lineLaw) E F).trans (add_le_add hE hF)
  refine ⟨(E ∪ F) ∪ J,(measureReal_union_le _ _).trans ((add_le_add hef hJ).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hp,hpJ⟩ := not_or.mp hp
  obtain ⟨hpE,hpF⟩ := not_or.mp hp
  obtain ⟨w,hw,hw'⟩ := he' p hpE hx ox
  have hs := sampleSites_finite 0 0 (u*(n+n:ℕ)) hu
  refine ⟨w,hw,hx.toll_near_peaks hs (mul_pos hA hv) ?_ ?_⟩
  · rwa [show ε*L*t/(40*A)+ε*L*t/(40*A) = ε*L*t/(20*A) by ring]
  have hprice : linePrice u (-(2*h)) = -v := by unfold v linePrice; ring
  have hbound : ε/(80*A)*(((n+n:ℕ):ℝ)*u)*t = ε*L*t/(40*A) := by rw [he]; ring
  rcases hw with hw|hw
  · have h₃ := hf' p hpF hx ox
    rw [hprice,hbound] at h₃
    rw [hw]; exact h₃
  · have h₃ := hj p hpJ hx ox
    rw [hbound] at h₃
    rw [hw]; exact h₃

end OracleCount.GridCone
