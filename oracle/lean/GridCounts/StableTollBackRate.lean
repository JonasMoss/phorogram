module
public import GridCounts.StableTollBack
public import GridCounts.StableTollMaximalProb
import Mathlib.Tactic

/-! # Many expensive returns persist arbitrarily far back in relative units

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the expansion factor before the savings threshold. The maximal
estimate costs at most half the starts in the middle length bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_toll_back_rate (M : ℕ) {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ ρ > (0:ℝ), ∃ A₀ > (0:ℝ), ∀ A ≥ A₀,
      ∃ a > (0:ℝ), ∃ D > (0:ℝ), ∀ η > (0:ℝ), ∃ N : ℕ, ∃ d > (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
        (m:ℝ) ≤ (k:ℝ)*u → 2*(((m*k:ℕ):ℝ)*u) ≤ R →
        ∀ h₀ : ℝ, 0 < h₀ → h₀ ≤ d →
        16*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h₀)-latticePsi (u^3) h₀) →
        ∃ h : ℝ, h₀ ≤ h ∧ h ≤ 2^N*h₀ ∧
        let t := (1/u)^((1:ℝ)/5)
        let n := m*k
        let L := (n:ℝ)*u
        let S := latticeSites 0 u
        let v := linePrice u (2*h)
        let K := ⌈a/h⌉₊
        a ≤ (K:ℝ)*h ∧ (K:ℝ)*h ≤ 2*a ∧ 64 ≤ A*(K:ℝ) ∧
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          Route S 0 (u*(n+n:ℕ)) x j → BestPath S (fee (linePath p) id 0) x j →
          ∃ w : ℝ, (w = -v ∨ w = v) ∧
            tollBacks S (linePath p) x j K M w (A*v) (D/t^2) ρ (ε*L*t/(160*A)) (η*t) := by
  have hq' := half_pos hq
  filter_upwards [stable_toll_middle_rate hε hq',eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR
  obtain ⟨ρ,hρ,A₀,hA₀,hf⟩ := hm R hR
  let B := 32*(M+1:ℝ)
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨A₁,hA₁,c,hc,hg⟩ := stable_toll_maximal hR
    (by positivity : 0 < ε/(320*B)) hq'
  refine ⟨ρ,hρ,max A₀ (A₁*B),by positivity,?_⟩
  intro A hA'
  obtain ⟨hA',he'⟩ := max_le_iff.mp hA'
  have hA := hA₀.trans_le hA'
  obtain ⟨a,ha,D,hD,hf⟩ := hf A hA'
  refine ⟨a,ha,D,hD,?_⟩
  intro η hη
  obtain ⟨N,d,hd,hf⟩ := hf η hη
  refine ⟨N,min d (c/2/2^N),by positivity,?_⟩
  filter_upwards [hf,hg,self_mem_nhdsWithin] with u hf hg hu k hl hr h₀ hh₀ hh' hd
  let n := m*k
  let L := (n:ℝ)*u
  change 0 < u at hu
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
  obtain ⟨hd',h₀'⟩ := le_min_iff.mp hh'
  obtain ⟨h,hlo,hhi,ha',hb',hk',E,hE,h₁⟩ := hf k hl hr h₀ hh₀ hd' hd
  obtain ⟨F,hF,h₂⟩ := hg (n+n) hn' hl' hr'
  have hh := hh₀.trans_le hlo
  have hsmall := hhi.trans ((le_div_iff₀' (by positivity : 0 < (2:ℝ)^N)).mp h₀')
  refine ⟨h,hlo,hhi,?_⟩
  intro t n' L' S v K
  refine ⟨ha',hb',hk',E ∪ F,(measureReal_union_le _ _).trans
    ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hpE,hpF⟩ := not_or.mp hp
  obtain ⟨w,hw,hm⟩ := h₁ p hpE hx ox
  have hv : 0 < v := by unfold v linePrice; positivity
  obtain ⟨β,hβ',hew⟩ : ∃ β, |β| = 2*h ∧ linePrice u β = w := by
    rcases hw with h'|h'
    · refine ⟨-(2*h),by rw [abs_neg,abs_of_pos (by positivity : 0 < 2*h)],?_⟩
      rw [h']
      unfold linePrice
      ring
    · exact ⟨2*h,abs_of_pos (by positivity),h'.symm⟩
  have hw' : |w| = v := by
    change w = -v ∨ w = v at hw
    rcases hw with h'|h'
    · rw [h',abs_neg,abs_of_pos hv]
    · rw [h',abs_of_pos hv]
  have hh' := h₂ p hpF hx ox β (by rw [hβ']; positivity)
    (by rw [hβ']; linarith only [hsmall]) (A/B) ((le_div_iff₀ hB).mpr he')
  dsimp only at hh'
  rw [hew,hw',div_mul_eq_mul_div A B v,he] at hh'
  refine ⟨w,hw,?_⟩
  rw [show ε*L*t/(80*A) = ε*L*t/(160*A)+ε*L*t/(160*A) by ring] at hm
  refine hm.backs ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < A/B)
  exact hh'.trans_eq (by change ε/(320*B)*(2*L)*t = A/B*(ε*L*t/(160*A)); field_simp; ring)

end OracleCount.GridCone
