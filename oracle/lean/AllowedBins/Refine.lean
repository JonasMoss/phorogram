module
public import AllowedBins.Path
import Mathlib.Tactic

/-! Cut the bins longer than 2τ into pieces of width between τ and 2τ. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open Penalised

/-- Bins of width at least s: there are at most 1/s of them. -/
theorem wide_card {W : Bins} (hW : FreePartition W) {S : Bins} (hS : S ⊆ W) {s : ℝ}
    (hs : ∀ e ∈ S, s ≤ e.2-e.1) : (S.card:ℝ)*s ≤ 1 := by
  have h1 := sum_integral_eq hW (f := fun _ => (1:ℝ)) intervalIntegrable_const
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
  calc _ = ∑ _e ∈ S, s := by simp
    _ ≤ ∑ e ∈ S, (e.2-e.1) := Finset.sum_le_sum hs
    _ ≤ ∑ e ∈ W, (e.2-e.1) := Finset.sum_le_sum_of_subset_of_nonneg hS fun e he _ =>
        (sub_pos.2 (hW.proper e he).2.1).le
    _ = 1 := h1

theorem exists_cut {B : Bins} (hB : FreePartition B) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C, FreePartition C ∧ Refines C B ∧ Cut τ B C ∧ ∀ c ∈ C, c.2-c.1 ≤ 2*τ := by
  classical
  by_contra hn
  have grow (k : ℕ) : ∃ C : Bins, FreePartition C ∧ Cut τ B C ∧
      k ≤ (C.filter fun c => τ ≤ c.2-c.1).card := by
    induction k with
    | zero => exact ⟨B, hB, fun c hc => ⟨c, hc, ⟨le_rfl, le_rfl⟩, .inl rfl⟩, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨C, hC, hcut, hk⟩ := ih
      have big : ¬ ∀ c ∈ C, c.2-c.1 ≤ 2*τ := fun h => hn ⟨C, hC, fun c hc => by
        obtain ⟨b, hb, h1, -⟩ := hcut c hc
        exact ⟨b, hb, h1⟩, hcut, h⟩
      push Not at big
      obtain ⟨⟨l,r⟩, he, hbig⟩ := big
      change 2*τ < r-l at hbig
      have hv : Valid 0 C := ⟨hC, fun e he => (sub_pos.2 (hC.proper e he).2.1).le⟩
      have hlx : l < l+τ := by linarith
      have hxr : l+τ < r := by linarith
      have hsp : FreePartition (splitBin C l (l+τ) r) := hC.split he hlx hxr trivial
      refine ⟨splitBin C l (l+τ) r, hsp, ?_, ?_⟩
      · intro c hc
        obtain ⟨b, hb, ⟨h1, h2⟩, h3⟩ := hcut _ he
        simp only [splitBin, Finset.mem_insert] at hc
        rcases hc with rfl | rfl | hc
        · exact ⟨b, hb, ⟨h1, hxr.le.trans h2⟩, .inr (by simp)⟩
        · exact ⟨b, hb, ⟨h1.trans hlx.le, h2⟩, .inr (by simp only; linarith)⟩
        · exact hcut c (Finset.mem_erase.1 hc).2
      · have h1 : (l,l+τ) ∉ C := by
          intro hm
          have hsep := hC.sep _ hm _ he
          simp only [Prod.mk.injEq] at hsep
          grind
        have h2 : (l+τ,r) ∉ C := by
          intro hm
          have hsep := hC.sep _ hm _ he
          simp only [Prod.mk.injEq] at hsep
          grind
        have h3 : (splitBin C l (l+τ) r).filter (fun c => τ ≤ c.2-c.1) =
            insert (l,l+τ) (insert (l+τ,r) ((C.filter fun c => τ ≤ c.2-c.1).erase (l,r))) := by
          unfold splitBin
          rw [Finset.filter_insert, ite_eq_left (by simp), Finset.filter_insert,
            ite_eq_left (by simp only; linarith), Finset.filter_erase]
        rw [h3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_erase_add_one]
        · omega
        · exact Finset.mem_filter.2 ⟨he, by simp only; linarith⟩
        · simp [h2]
        · simp [h1, hlx.ne]
  obtain ⟨k, hk⟩ := exists_nat_gt (1/τ)
  obtain ⟨C, hC, _, hc⟩ := grow k
  have h1 := wide_card hC (Finset.filter_subset (fun c => τ ≤ c.2-c.1) C)
    fun e he => (Finset.mem_filter.1 he).2
  rw [← le_div_iff₀ hτ] at h1
  exact hk.not_ge ((Nat.cast_le.2 hc).trans h1)

end OracleCount.AllowedBins
