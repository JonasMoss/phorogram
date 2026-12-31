module
public import GridCounts.StableTollPatches
import Mathlib.Tactic

/-! # A rate gap requires positive density of expensive intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Select a single sign with large gain at the common cut. The small
total length estimate forces room beyond the cut. Enlarging high
increments then gives disjoint intervals of varying radii.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_toll_patch_rate {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ A₀ > (0:ℝ), ∀ A ≥ A₀,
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
            tollPatches S 0 (linePath p) x j K w (A*v) (ε*L*t/(10*A)) := by
  have hq' : 0 < q/5 := by positivity
  filter_upwards [stable_toll_split hε hq',eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR
  obtain ⟨B,hB,hb'⟩ := stable_negative_count hR hq'
  obtain ⟨c,hc,δ,hδ,hg⟩ := stable_toll_total hR (show 0 < ε/32 by positivity) hq'
  refine ⟨8*B/δ,by positivity,?_⟩
  intro A hA₀
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hA₀
  obtain ⟨b,hb,hf⟩ := stable_toll_barriers hR (show 0 < ε/4 by positivity) hq' hA one_pos
  let a := min (1/4) (min (b/4) (c/2))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  filter_upwards [hm,hf,hg,hb',stable_large_scale.eventually_ge_atTop (1/δ),self_mem_nhdsWithin]
    with u hm hf hg hb' ht' hu k hl hr h hh hh' hd t n L S v K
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
  have hβ : (K:ℝ)*|2*h| ≤ b ∧ |2*h| ≤ c ∧ |2*h| < 1 := by
    rw [abs_of_pos (by positivity : 0 < 2*h)]
    have h₁ : a ≤ b/4 := (min_le_right ..).trans (min_le_left ..)
    have h₂ : a ≤ c/2 := (min_le_right ..).trans (min_le_right ..)
    have h₃ : a ≤ 1/4 := min_le_left ..
    exact ⟨by linarith only [hhigh,h₁],by linarith only [hh',h₂],by linarith only [hh',h₃]⟩
  let D := δ*(2*L)*t
  let d := ⌈δ*L*t⌉₊
  have hL' := zero_lt_one.trans_le hL
  have hd₁ : 0 < d := Nat.ceil_pos.mpr (by positivity)
  have hd₂ : (d:ℝ) ≤ D := by
    have htδ : 1 ≤ δ*t := (div_le_iff₀' hδ).mp ht'
    have hδL := htδ.trans (le_mul_of_one_le_left (by positivity) hL)
    unfold D d
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ δ*L*t)).le.trans (by linarith only [hδL])
  have hBd : 8*B*t ≤ A*(d:ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hA₀) ht.le
    have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ A*δ*t) hL
    have h₃ := mul_le_mul_of_nonneg_left (Nat.le_ceil (δ*L*t)) hA.le
    unfold d
    linarith only [h₁,h₂,h₃]
  have he : ((n+n:ℕ):ℝ)*u = 2*L := by rw [Nat.cast_add,add_mul,two_mul]
  have hn' := Nat.add_pos_left hn n
  have hl' : 1 ≤ ((n+n:ℕ):ℝ)*u := by rw [he]; linarith
  have hr' : ((n+n:ℕ):ℝ)*u ≤ R := by rw [he]; exact hr
  obtain ⟨E,hE,he'⟩ := hm k hl h hh hsmall hd
  obtain ⟨F,hF,hf'⟩ := hg (n+n) hn' hl' hr'
  obtain ⟨G,hG,hg'⟩ := hf (n+n) hn' hl' hr' K hK (-(2*h)) (by rw [abs_neg]; exact hβ.1)
  obtain ⟨H,hH,hh''⟩ := hf (n+n) hn' hl' hr' K hK (2*h) hβ.1
  obtain ⟨J,hJ,hj⟩ := hb' (n+n) hn' hr'
  have hef := (measureReal_union_le (μ:=lineLaw) E F).trans (add_le_add hE hF)
  have hgh := (measureReal_union_le (μ:=lineLaw) G H).trans (add_le_add hG hH)
  refine ⟨((E ∪ F) ∪ (G ∪ H)) ∪ J,(measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hef hgh)) hJ).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hp,hpJ⟩ := not_or.mp hp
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
  have h₅ := @hf' p hpF x j hx ox (-(2*h)) (by rw [abs_neg]; exact hβ.2.1)
  have h₆ := @hf' p hpF x j hx ox (2*h) hβ.2.1
  rw [hprice,he,show ε/32*(2*L)*t = ε*L*t/16 by ring] at h₅
  rw [he,show ε/32*(2*L)*t = ε*L*t/16 by ring] at h₆
  have hroom : i+d ≤ j := by
    by_contra! hnot
    have hlen : (↑(j-i):ℝ) ≤ D := (Nat.cast_le.mpr (show j-i ≤ d by omega)).trans hd₂
    have h₇ := tollTotal.single h₅ hi le_rfl hlen
    have h₈ := tollTotal.single h₆ hi le_rfl hlen
    rw [abs_neg,abs_of_pos hv] at h₇
    rw [show linePrice u (2*h) = v from rfl,abs_of_pos hv] at h₈
    change v*(4*ε*L*t) < _ at h₂
    linarith only [h₂,h₇,h₈,show 0 < v*ε*L*t by positivity]
  have hs := sampleSites_finite 0 0 (u*(n+n:ℕ)) hu
  obtain ⟨w,hw,hw'⟩ : ∃ w : ℝ, (w = -v ∨ w = v) ∧
      v*(2*ε*L*t) < tollLocal S (linePath p) x 0 i w := by
    change v*(4*ε*L*t) < tollLocal S (linePath p) x 0 i (-v) + tollLocal S (linePath p) x 0 i v at h₁
    by_cases hle : v*(2*ε*L*t) < tollLocal S (linePath p) x 0 i (-v)
    · exact ⟨-v,.inl rfl,hle⟩
    exact ⟨v,.inr rfl,by linarith only [h₁,le_of_not_gt hle]⟩
  refine ⟨w,hw,?_⟩
  obtain ⟨β,hβ',hew⟩ : ∃ β, |β| = 2*h ∧ linePrice u β = w := by
    rcases hw with h'|h'
    · exact ⟨-(2*h),by rw [abs_neg,abs_of_pos (by positivity : 0 < 2*h)],hprice.trans h'.symm⟩
    · exact ⟨2*h,abs_of_pos (by positivity),h'.symm⟩
  have hg := hx.toll_gain_bound ox hu hn' rfl (show |β| < 1 by
    rw [hβ']; exact (le_abs_self _).trans_lt hβ.2.2) (hj p hpJ)
  rw [hew,hβ',show B*(2*h)*u = B*v*t by
    unfold v linePrice
    rw [show B*(2*h*(u^3)^((2:ℝ)/5))*t = B*(2*h)*(t*(u^3)^((2:ℝ)/5)) by ring,
      (jump_units hu (show t = _ from rfl)).2.1]] at hg
  have hew : |w| = v := by rcases hw with hh|hh <;> simp [hh,abs_of_pos hv]
  have hgap : tollGain S 0 x (fee (linePath p) id w) j -
      tollBarrierTail S 0 (linePath p) x j K w (A*v*K) ≤ ε*L*t/2*v := by
    rw [show A*v*K = A*K*v by ring]
    rcases hw with h|h
    · rw [h]; exact h₃.2.2
    · rw [h]; exact h₄.2.2
  refine hx.toll_patches hs hK (mul_pos hA hv) hd₁ hroom hd₂ (e:=ε*L*t/16) ?_ ?_ ?_
  · rcases hw with h|h
    · rw [h]; exact h₅
    · rw [h]; exact h₆
  · linarith only [hg,mul_le_mul_of_nonneg_right hBd hv.le]
  · rw [tollLocal,hx.left] at hw'
    change v*(2*ε*L*t) < tollGain S 0 x (fee (linePath p) id w) i at hw'
    rw [hew,show 5*(A*v)*(ε*L*t/(10*A)) = v*ε*L*t/2 by field_simp; norm_num]
    linarith only [hw',hgap,show 0 < v*ε*L*t by positivity]

end OracleCount.GridCone
