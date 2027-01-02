module
public import GridCounts.StableTollInterior
import Mathlib.Tactic

/-! # Interior block barriers under a count gap

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two halves need no independence. For every prescribed integer P,
choose the block scale before the mesh and keep P spare blocks to
the left and right of each contributing triple.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_toll_interior_rate {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∀ A > (0:ℝ), ∀ η > (0:ℝ), ∀ P : ℕ,
      ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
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
            ((tollObstacles S 0 (linePath p) x j K w).card:ℝ)*K ≤ η*(2*L)*t ∧
            v*(ε*L*t) < tollInterior S 0 (linePath p) x j K P w (A*K*v) := by
  have hq' : 0 < q/4 := by positivity
  filter_upwards [stable_toll_split hε hq',eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR A hA η hη P
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨b,hb,hf⟩ := stable_toll_barriers hR hε' hq' hA hη
  obtain ⟨c,hc,hg⟩ := stable_toll_short hR hε' hq'
  let a := min (1/2) (min b c / (4*((P:ℝ)+4)))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  filter_upwards [hm,hf,hg,self_mem_nhdsWithin] with u hm hf hg hu k hl hr h hh hh' hd t n L S v K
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
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hlow : a ≤ (K:ℝ)*h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hhigh : (K:ℝ)*h ≤ 2*a := by
    have ht' := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (show 0 ≤ a/h by positivity)).le hh.le
    rw [add_mul,div_mul_cancel₀ _ hh.ne'] at ht'
    unfold K
    linarith only [ht',hh']
  refine ⟨hlow,hhigh,?_⟩
  have hsmall : h < 1 := (hh'.trans (min_le_left ..)).trans_lt (by norm_num)
  have hβ : (K:ℝ)*|2*h| ≤ b ∧ (↑((3+P)*K)+1:ℝ)*|2*h| ≤ c := by
    have h₁ := (le_div_iff₀ (show 0 < 4*((P:ℝ)+4) by positivity)).mp
      (show a ≤ min b c / (4*((P:ℝ)+4)) from min_le_right ..)
    have haP := mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) P)
    rw [abs_of_pos (by positivity : 0 < 2*h)]
    push_cast
    constructor
    · linarith only [hhigh,ha,haP,h₁.trans (min_le_left ..)]
    · linarith only [hh',ha,hhigh,mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg (α:=ℝ) P),
        h₁.trans (min_le_right ..)]
  have he : ((n+n:ℕ):ℝ)*u = 2*L := by rw [Nat.cast_add,add_mul,two_mul]
  have hn' := Nat.add_pos_left hn n
  have hl' : 1 ≤ ((n+n:ℕ):ℝ)*u := by rw [he]; linarith
  have hr' : ((n+n:ℕ):ℝ)*u ≤ R := by rw [he]; exact hr
  obtain ⟨E,hE,he'⟩ := hm k hl h hh hsmall hd
  obtain ⟨F,hF,hf'⟩ := hg (n+n) hn' hl' hr'
  obtain ⟨G,hG,hg'⟩ := hf (n+n) hn' hl' hr' K hK (-(2*h)) (by rw [abs_neg]; exact hβ.1)
  obtain ⟨H,hH,hh''⟩ := hf (n+n) hn' hl' hr' K hK (2*h) hβ.1
  refine ⟨(E ∪ F) ∪ (G ∪ H),(measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hE hF))
      ((measureReal_union_le _ _).trans (add_le_add hG hH))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hp₁,hp₂⟩ := not_or.mp hp
  obtain ⟨hpE,hpF⟩ := not_or.mp hp₁
  obtain ⟨hpG,hpH⟩ := not_or.mp hp₂
  obtain ⟨i,_,hi,h₁,h₂⟩ := he' p hpE hx ox
  have h₃ := hg' p hpG hx ox
  have h₄ := hh'' p hpH hx ox
  dsimp only at h₁ h₂ h₃ h₄
  have hprice : linePrice u (-(2*h)) = -v := by unfold v linePrice; ring
  have he' : ε/4*(((n+n:ℕ):ℝ)*u)*t = ε*L*t/2 := by rw [he]; ring
  rw [hprice,abs_neg,abs_of_pos hv,he',he] at h₃
  rw [show linePrice u (2*h) = v from rfl,abs_of_pos hv,he',he] at h₄
  have h₅ := @hf' p hpF x j hx ox ((3+P)*K) (-(2*h)) (by rw [abs_neg]; exact hβ.2)
  have h₆ := @hf' p hpF x j hx ox ((3+P)*K) (2*h) hβ.2
  rw [hprice,he'] at h₅
  rw [he'] at h₆
  have hs := sampleSites_finite 0 0 (u*(n+n:ℕ)) hu
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hmul : v*(4*(ε*L*t)) = v*(4*ε*L*t) := by ring
  obtain ⟨w,hw,hw'⟩ := hx.toll_interior_pair (P:=P) (W:=linePath p) hs hK
    (show 0 ≤ A*K*v by positivity) hv (show 0 ≤ ε*L*t by positivity) hi
    (hmul.trans_lt h₁) (hmul.trans_lt h₂) (by
      rintro _ (rfl|rfl)
      · exact ⟨h₅,h₃.2.2⟩
      · exact ⟨h₆,h₄.2.2⟩)
  refine ⟨w,hw,?_,hw'⟩
  rcases hw with rfl|rfl
  · exact h₃.1
  · exact h₄.1

end OracleCount.GridCone
