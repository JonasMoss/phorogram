module
public import GridCounts.StableDeleteTest
public import GridCounts.StableMarkRare
public import GridCounts.StableNearBudget
public import GridCounts.StablePruneTriple
public import GridCounts.StableFar
import Mathlib.Tactic

/-! # Uniform control of turns close to either deletion threshold

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the two signs separately. The same path budget works for both,
and the transfer to arbitrary near optimizers loses at most three
triples per pruned knot.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {W : ℝ → ℝ} {x : ℕ → ℝ} {j : ℕ} {t a ε R q : ℝ}

theorem deleteExceptions_le (ht : 0 < t)
    (h : ∀ σ : ℝ, |σ| = 1 →
      (((markCentered W t a σ x j).card + (markTiny t a x j).card:ℕ):ℝ) < ε*t) :
    ((deleteExceptions W (a^2/t^2) (a/t^2) x j).card:ℝ) ≤ 2*ε*t := by
  have h₀ := deleteExceptions_cover (W:=W) (x:=x) (j:=j) (a:=a) ht
    (P:=markCentered W t a 1 x j) (N:=markCentered W t a (-1) x j)
    (fun i hi he => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,by simpa using he⟩)
    (fun i hi he => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,by
      simpa only [neg_one_mul,neg_div,sub_neg_eq_add] using he⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr h₀
  have h₁ := h 1 (by norm_num)
  have h₂ := h (-1) (by norm_num)
  push_cast at hc h₁ h₂
  linarith only [hc,h₁,h₂]

theorem stable_delete (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) x j →
            ((deleteExceptions (linePath p) (a^2/t^2) (a/t^2) x j).card:ℝ) ≤ ε*L*t := by
  obtain ⟨K,hK,hb⟩ := stable_near_budget hR (half_pos hq)
  let δ := min 1 (ε/5)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  let a := markCut K δ
  have hq' : 0 < q/4 := by positivity
  refine ⟨a,exp_pos _,δ,hδ,?_⟩
  filter_upwards [self_mem_nhdsWithin,hb,mark_centered_rare 1 hK hδ hq',
    mark_centered_rare (-1) hK hδ hq'] with u hu hb hp hn k hk hl hr
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  let L := (k:ℝ)*u
  have ht : 0 < t := by unfold t; positivity
  have hut := (jump_units hu (show t = _ from rfl)).1
  obtain ⟨E,hE,he⟩ := hb k hk hl hr
  obtain ⟨P,hP,hp⟩ := hp k hk
  obtain ⟨N,hN,hn⟩ := hn k hk
  refine ⟨E ∪ (P ∪ N),(measureReal_union_le _ _).trans
    ((add_le_add hE ((measureReal_union_le _ _).trans (add_le_add hP hN))).trans_eq (by ring)),?_⟩
  intro p hpe x j hx
  have hδ' : 5*δ ≤ ε := by linarith only [show δ ≤ ε/5 from min_le_right _ _]
  have hh : 2*δ*t + 3*(δ*L*u*t^6) ≤ ε*L*t := by
    rw [show δ*L*u*t^6 = δ*L*t by linear_combination δ*L*t*hut]
    linarith only [le_mul_of_one_le_right (mul_pos hδ ht).le (show 1 ≤ L from hl),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ' (zero_le_one.trans
        (show 1 ≤ L from hl))) ht.le]
  refine le_trans (hx.test_count_le (sampleSites_finite _ _ _ hu) ht hut
    (deleteTest (linePath p) (a^2/t^2) (a/t^2)) ?_) hh
  intro y m hy hbest
  have hd : δ*L*u ≤ L*u := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (zero_le_one.trans hl) (min_le_left _ _)) hu.le
  have hbudget := he p (fun h => hpe (Or.inl h)) (hy.mono hd)
  have hβ : |(-1:ℝ)| ≤ 1 := by norm_num
  apply deleteExceptions_le (W:=linePath p) (x:=y) (j:=m) (a:=a) ht
  intro σ hσ
  rcases eq_or_eq_neg_of_abs_eq hσ with rfl|rfl
  · exact hp p (fun h => hpe (Or.inr (Or.inl h))) hβ hy.1 hbest hbudget
  · exact hn p (fun h => hpe (Or.inr (Or.inr h))) hβ hy.1 hbest hbudget

end OracleCount.GridCone
