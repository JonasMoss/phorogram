module
public import GridCounts.StableTollPeakPlan
import Mathlib.Tactic

/-! # Many starts share expensive returns to the chosen endpoints

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The count holds for any requested minimum scale K with small price times K.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_toll_starts_rate {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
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
        ∀ K : ℕ, K*h ≤ a →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          Route S 0 (u*(n+n:ℕ)) x j → BestPath S (fee (linePath p) id 0) x j →
          ∃ w : ℝ, (w = -v ∨ w = v) ∧
            ε*L*t/(20*A) < ((tollStarts S 0 (linePath p) x j K w (A*v)).card:ℝ) := by
  have hq' : 0 < q/3 := by positivity
  filter_upwards [stable_toll_patch_rate hε hq',eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR
  obtain ⟨A₀,hA₀,hf⟩ := hm R hR
  obtain ⟨B,hB,hb'⟩ := stable_negative_count hR hq'
  obtain ⟨c,hc,δ,hδ,hg⟩ := stable_toll_total hR (show 0 < ε/1024 by positivity) hq'
  refine ⟨max A₀ (16*B/δ),by positivity,?_⟩
  intro A hA'
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hA'
  have hA := hA₀.trans_le h₀
  obtain ⟨b,hb,hf⟩ := hf A h₀
  let a := min b (min (1/4) (c/2))
  refine ⟨a,by unfold a; positivity,?_⟩
  filter_upwards [hf,hg,hb',self_mem_nhdsWithin]
    with u hf hg hb' hu k hl hr h hh hh' hd t n L S v K hK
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
  have hL' := zero_lt_one.trans_le hL
  have h₃ : a ≤ 1/4 := (min_le_right ..).trans (min_le_left ..)
  have h₄ : a ≤ c/2 := (min_le_right ..).trans (min_le_right ..)
  have ha : a ≤ b := min_le_left ..
  have hch : 2*h ≤ c := by linarith only [hh',h₄]
  obtain ⟨hlo,_,E,hE,he'⟩ := hf k hl hr h hh (hh'.trans ha) hd
  obtain ⟨F,hF,hf'⟩ := hg (n+n) hn' hl' hr'
  obtain ⟨J,hJ,hj⟩ := hb' (n+n) hn' hr'
  have hef := (measureReal_union_le (μ:=lineLaw) E F).trans (add_le_add hE hF)
  refine ⟨(E ∪ F) ∪ J,(measureReal_union_le _ _).trans ((add_le_add hef hJ).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hp,hpJ⟩ := not_or.mp hp
  obtain ⟨hpE,hpF⟩ := not_or.mp hp
  obtain ⟨w,hw,hw'⟩ := he' p hpE hx ox
  have hprice : linePrice u (-(2*h)) = -v := by unfold v linePrice; ring
  refine ⟨w,hw,?_⟩
  obtain ⟨β,hβ',hew⟩ : ∃ β, |β| = 2*h ∧ linePrice u β = w := by
    rcases hw with h'|h'
    · exact ⟨-(2*h),by rw [abs_neg,abs_of_pos (by positivity : 0 < 2*h)],hprice.trans h'.symm⟩
    · exact ⟨2*h,abs_of_pos (by positivity),h'.symm⟩
  have hg := hx.toll_gain_bound ox hu hn' rfl (show |β| < 1 by
    rw [hβ']; linarith only [h₃,hh']) (hj p hpJ)
  rw [hew,hβ',show B*(2*h)*u = B*v*t by
    unfold v linePrice
    rw [show B*(2*h*(u^3)^((2:ℝ)/5))*t = B*(2*h)*(t*(u^3)^((2:ℝ)/5)) by ring,
      (jump_units hu (show t = _ from rfl)).2.1]] at hg
  have habs : |w| = v := by
    rcases hw with hh|hh
    · rw [hh,abs_neg]; exact abs_of_pos hv
    · rw [hh]; exact abs_of_pos hv
  have htot := @hf' p hpF x j hx ox β (by rw [hβ']; exact hch)
  rw [hew,he] at htot
  have hs := sampleSites_finite 0 0 (u*(n+n:ℕ)) hu
  have hbd : 16*tollGain S 0 x (fee (linePath p) id w) j ≤ A*v*(δ*(2*L)*t) := by
    have h₅ := (div_le_iff₀ hδ).mp h₁
    have h₆ : 16*B ≤ A*δ*(2*L) :=
      h₅.trans (le_mul_of_one_le_right (by positivity) (by rwa [he] at hl'))
    linarith only [hg,mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ v*t)]
  have hcost : 32*(ε/1024*(2*L)*t)*|w| ≤ A*v*(ε*L*t/(10*A)) := by
    rw [habs,show A*v*(ε*L*t/(10*A)) = v*ε*L*t/10 by field_simp]
    linarith only [show 0 < v*ε*L*t by positivity]
  have hC := mul_pos hA hv
  have hpos : 0 < ⌈b/h⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hdens := hw'.starts hx hs hC hpos htot hbd hcost
  rw [show ε*L*t/(10*A)/2 = ε*L*t/(20*A) by ring] at hdens
  refine hdens.trans_le (Nat.cast_le.mpr (card_le_card ?_))
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  obtain ⟨hr',f,hf'',hif,hgain⟩ := mem_filter.mp hi
  have hle := le_of_mul_le_mul_right ((hK.trans ha).trans hlo) hh
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr',f,hf'',hif,?_⟩,hn⟩
  exact lt_of_le_of_lt (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC.le) (by norm_num))) hgain

end OracleCount.GridCone
