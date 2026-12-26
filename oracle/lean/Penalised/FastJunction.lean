module
public import Penalised.FastCross
import Mathlib.Tactic

/-! Controlling the variation of the power derivative on bins straddling cuts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Bias
open scoped Classical

variable {f g : ℝ → ℝ} {γ K H d : ℝ} {Z : Finset ℝ} {D : Bins}

def interiorCuts (Z : Finset ℝ) (e : ℝ × ℝ) := Z.filter (fun z => e.1 < z ∧ z < e.2)

theorem cuts_sum (hD : FreePartition D) (Z : Finset ℝ) :
    (∑ e ∈ D, ((interiorCuts Z e).card : ℝ)) ≤ Z.card := by
  have hdis : (↑D : Set (ℝ × ℝ)).PairwiseDisjoint (interiorCuts Z) := by
    intro e he b hb hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hz
    obtain ⟨_,h3,h4⟩ := Finset.mem_filter.mp hz'
    rcases (hD.sep _ he _ hb).resolve_left hne with h|h <;> linarith
  have hsub : D.biUnion (interiorCuts Z) ⊆ Z := by
    intro z hz
    obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp he).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdis] at hc
  exact_mod_cast hc

/-- Local inputs are required only on cells without interior breakpoints.
The second inequality permits arbitrary flat pieces. -/
structure Geometry (f : ℝ → ℝ) (γ K H : ℝ) (Z : Finset ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval (psi γ ∘ f) 0 1
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x
  k : 0 ≤ K
  h : 0 < H
  local_bound : ∀ e : ℝ × ℝ, Inside e → interiorCuts Z e = ∅ →
    variationCost (psi γ ∘ f) e ≤ K*(e.2-e.1) ∧
      variationCost (psi γ ∘ f) e ^ 2 * (e.2-e.1) ≤ H * Bias.gap f (phi γ) e

theorem Geometry.support (h : Geometry f γ K H Z) (hg : 0 ≤ γ) :
    Supports f (phi γ) (psi γ) := by
  intro x hx y hy
  have hx' := h.pos x hx
  have hy' := h.pos y hy
  simpa using curvature hg hx' hy' (k := 0) (fun z hz =>
    rpow_nonneg ((lt_min hx' hy').trans_le hz.1).le _)

theorem Geometry.junction_weighted {s : ℝ} (hs₁ : 1 ≤ s) (h : Geometry f γ K H Z) (hf : Continuous f) (hg : 0 ≤ γ)
    (hd : 1 ≤ d) (e : ℝ × ℝ) (he : Inside e) :
    s * √d * variationCost (psi γ ∘ f) e ≤
      s^2*(K+1)*((interiorCuts Z e).card+1 : ℝ) + d^2*H*Bias.gap f (phi γ) e := by
  have hs₀ : 0 ≤ s := by linarith
  have hk := h.k
  have hd' : 0 < d := by linarith
  suffices aux : ∀ m : ℕ, ∀ e : ℝ × ℝ, Inside e → (interiorCuts Z e).card ≤ m →
      s * √d * variationCost (psi γ ∘ f) e ≤
        s^2*(K+1)*((interiorCuts Z e).card+1 : ℝ) + d^2*H*Bias.gap f (phi γ) e from
    aux _ e he le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro e he hm
    by_cases hz : interiorCuts Z e = ∅
    · obtain ⟨hv,hb⟩ := h.local_bound e he hz
      rw [hz,Finset.card_empty,Nat.cast_zero]
      have hw := sub_pos.mpr he.2.1
      have hnn := (mul_nonneg (sq_nonneg _) hw.le).trans hb
      by_cases hs : √d*(e.2-e.1) ≤ 1
      · have hle := (mul_le_mul_of_nonneg_left hv (sqrt_nonneg d)).trans
          (by linarith only [mul_le_mul_of_nonneg_left hs hk] : _ ≤ K)
        have hge : 1 ≤ s := by assumption
        linarith only [mul_le_mul_of_nonneg_left hle hs₀,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge hs₀) hk,
          sq_nonneg s,mul_nonneg (sq_nonneg d) hnn]
      have hle : 1 ≤ d*(e.2-e.1) := by
        have hdd : √d ≤ d := by nlinarith [sq_sqrt hd'.le,sq_nonneg (√d-d)]
        exact (le_of_not_ge hs).trans (mul_le_mul_of_nonneg_right hdd hw.le)
      have hsq := sq_nonneg (√d*variationCost (psi γ ∘ f) e - s)
      rw [sub_sq,mul_pow,sq_sqrt hd'.le] at hsq
      linarith only [mul_nonneg (sq_nonneg s) hk,sq_nonneg s,hsq,mul_le_mul_of_nonneg_left hb (sq_nonneg d),
        mul_le_mul_of_nonneg_left hle (mul_nonneg hd'.le (sq_nonneg (variationCost (psi γ ∘ f) e))),
        mul_nonneg (sq_nonneg d) hnn]
    obtain ⟨z,hz⟩ := Finset.ne_empty_iff_nonempty.mp hz
    obtain ⟨hz',hl,hr⟩ := Finset.mem_filter.mp hz
    let l := (e.1,z)
    let r := (z,e.2)
    have hdis : Disjoint (interiorCuts Z l) (interiorCuts Z r) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_filter.mp hx).2.2.not_ge (Finset.mem_filter.mp hy).2.1.le
    have hsub : insert z (interiorCuts Z l ∪ interiorCuts Z r) ⊆ interiorCuts Z e := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hz
      rcases Finset.mem_union.mp hx with hx|hx
      · obtain ⟨hx,h1,h2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx,h1,h2.trans hr⟩
      obtain ⟨hx,h1,h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx,hl.trans h1,h2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [interiorCuts,l,r]),
      Finset.card_union_of_disjoint hdis] at hcard
    have h1 := ih (interiorCuts Z l).card (by omega) l ⟨he.1,hl,hr.le.trans he.2.2⟩ le_rfl
    have h2 := ih (interiorCuts Z r).card (by omega) r ⟨he.1.trans hl.le,hr,he.2.2⟩ le_rfl
    have hi (a b : ℝ) (hab : Inside (a,b)) :
        IntervalIntegrable (fun t => |deriv (psi γ ∘ f) t|) volume a b := by
      apply h.ac.intervalIntegrable_deriv.abs.mono_set
      rw [uIcc_of_le (show a ≤ b from hab.2.1.le),uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hab.1 hab.2.2
    have hsum : variationCost (psi γ ∘ f) l + variationCost (psi γ ∘ f) r =
        variationCost (psi γ ∘ f) e :=
      intervalIntegral.integral_add_adjacent_intervals (hi _ _ ⟨he.1,hl,hr.le.trans he.2.2⟩)
        (hi _ _ ⟨he.1.trans hl.le,hr,he.2.2⟩)
    have hs : Bias.gap f (phi γ) l + Bias.gap f (phi γ) r ≤ Bias.gap f (phi γ) e :=
      gap_split hf ((phi_cont hg).comp hf) (h.support hg) e.1 z e.2 he hl hr
    have hc : ((interiorCuts Z l).card:ℝ)+(interiorCuts Z r).card+1 ≤ (interiorCuts Z e).card :=
      by exact_mod_cast hcard
    rw [← hsum]
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hc (show 0 ≤ s^2*(K+1) by positivity),
      mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg d) h.h.le)]

theorem Geometry.junction (h : Geometry f γ K H Z) (hf : Continuous f) (hg : 0 ≤ γ)
    (hd : 1 ≤ d) (e : ℝ × ℝ) (he : Inside e) :
    √d * variationCost (psi γ ∘ f) e ≤
      (K+1)*((interiorCuts Z e).card+1 : ℝ) + d^2*H*Bias.gap f (phi γ) e := by
  simpa using h.junction_weighted (s := 1) le_rfl hf hg hd e he

end OracleCount.Penalised.Extreme.Fast
