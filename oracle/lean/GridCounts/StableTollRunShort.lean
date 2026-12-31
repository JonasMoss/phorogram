module
public import GridCounts.StableTollNarrow
public import GridCounts.StableThick
import Mathlib.Tactic

/-! # Exclude long stretches at a common assigned price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Compare the width bound to a fixed lower bound on the widest edge
of every stretch containing a positive fraction of the knot scale.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u h t A B ε q R η : ℝ} {k j N K i b m : ℕ} {p : Path × Path}
    {x y : ℕ → ℝ}

theorem tollRun.short {S : Set ℝ} {W : ℝ → ℝ} {C v d r D ρ : ℝ}
    (h : tollRun S W x j K i b v C D ρ) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hρ : 0 < ρ) (hε : 0 < ε) (hd : 0 < d)
    (ht : 0 < t) (hlarge : 2/(ρ*ε) ≤ t) (hv : v ≤ C/64*(ε*t))
    (hn : tollNarrow S W x j v C (ε*d*t))
    (hw : ∀ ⦃a b : ℕ⦄, b ≤ j → ρ*ε/2*t ≤ (↑(b-a):ℝ) →
      ∃ i, a ≤ i ∧ i < b ∧ d < x (i+1)-x i) :
    (↑(b-i):ℝ)+K < ε*t := by
  by_contra! hm
  let a := i + ⌈ρ*ε/2*t⌉₊
  have h₁ : ρ*ε/2*t ≤ (↑(a-i):ℝ) := by simp only [a,Nat.add_sub_cancel_left]; exact Nat.le_ceil _
  have h₂ : (↑(a-i):ℝ) ≤ ρ*(↑(b-i)+K) := by
    have hh := (div_le_iff₀' (mul_pos hρ hε)).mp hlarge
    have h₃ : (↑(a-i):ℝ) < ρ*ε/2*t+1 := by
      simp only [a,Nat.add_sub_cancel_left]
      exact Nat.ceil_lt_add_one (by positivity)
    linarith only [h₃,hh,mul_le_mul_of_nonneg_left hm hρ.le]
  have hlt : a-i < b-i := Nat.cast_lt.mp (h₂.trans_lt (h.span hx hs hC hρ))
  have hj := h.peak.2.1
  obtain ⟨f,hif,hfa,hf⟩ := hw (show a ≤ j by omega) h₁
  have hv' := hv.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have hh := hn hρ h hv' hif ((Nat.cast_le.mpr (Nat.sub_le_sub_right hfa i)).trans h₂)
  exact hh.not_ge (by rw [mul_right_comm]; exact mul_le_mul hm hf.le hd.le (by positivity))

variable {ρ : ℝ}

theorem stable_toll_run_short (hR : 1 ≤ R) (hA : 0 < A) (hρ : 0 < ρ) (hε : 0 < ε) (hq : 0 < q) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ a : ℝ, 0 < a → a ≤ 1/8 → ∃ f < n,
      let h := a/2^f
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      let v := linePrice u (2*h)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) → ∀ ⦃K i b : ℕ⦄ ⦃D : ℝ⦄,
          tollRun S (linePath p) x j K i b w (A*v) D ρ → (↑(b-i):ℝ)+K < ε*t := by
  have hq' := half_pos hq
  obtain ⟨d,hd,hw⟩ := stable_thick hR (by positivity : 0 < ρ*ε/2) hq'
  obtain ⟨n,hn,h⟩ := stable_toll_narrow hR hA (mul_pos hε hd) hq'
  refine ⟨n,hn,?_⟩
  filter_upwards [hw,h,self_mem_nhdsWithin,stable_large_scale.eventually_ge_atTop (2/(ρ*ε)),
    stable_large_scale.eventually_ge_atTop (64/(A*ε))]
    with u hw h hu ht₁ ht₂ k hk hl hr a ha ha'
  change 0 < u at hu
  obtain ⟨f,hf,hf'⟩ := h k hk hl hr a ha ha'
  refine ⟨f,hf,?_⟩
  intro h' t S v
  have ht : 0 < t := by unfold t; positivity
  have hh : 0 < h' := by unfold h'; positivity
  have hv : 0 < v := by unfold v linePrice; positivity
  obtain ⟨E,hE,he⟩ := hf'
  obtain ⟨F,hF,hg⟩ := hw k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx ox w hw K i b D hr
  have h₁ : w ≤ v := hw.elim (fun h => h.trans_le (neg_le_self hv.le)) Eq.le
  have h₂ : 64 ≤ A*ε*t := (div_le_iff₀' (mul_pos hA hε)).mp ht₂
  have h₃ : w ≤ A*v/64*(ε*t) := by
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hv.le]
  obtain ⟨hpE,hpF⟩ := not_or.mp hp
  have hs := sampleSites_finite 0 0 (u*k) hu
  exact hr.short hx hs (mul_pos hA hv) hρ hε hd ht ht₁ h₃ (he p hpE hx ox hw)
    (hg p hpF (hx.turnNear_of_best hs ox le_rfl))

end OracleCount.GridCone
