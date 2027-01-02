module

public import PseudoRegular.RunNet
import Mathlib.Tactic

/-! Counting rounded runs with gaps. Each run stores the count as a marker
inside its rounded extent. The three ordered coordinate sets determine the net. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

def Code.mark (c : Code) := c.l + c.m

structure Packed (D : ℕ) (S : Finset Code) : Prop where
  valid : ∀ c ∈ S, c.l < c.mark ∧ c.mark ≤ c.r ∧ c.r ≤ D
  sep : ∀ c ∈ S, ∀ d ∈ S, c = d ∨ c.r ≤ d.l ∨ d.r ≤ c.l

def signature (S : Finset Code) := (S.image Code.l,S.image Code.mark,S.image Code.r)

variable {D j : ℕ} {S U : Finset Code}

theorem Packed.coord (h : Packed D S) (v : Code → ℕ)
    (hv : ∀ c ∈ S, c.l < v c ∧ v c ≤ c.r) :
    (S.image v) ∈ (Finset.range (D+1)).powersetCard S.card := by
  refine Finset.mem_powersetCard.mpr ⟨?_,Finset.card_image_of_injOn ?_⟩
  · intro z hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hv _ hc).2.trans (h.valid _ hc).2.2))
  · intro c hc d hd he
    rcases h.sep _ hc _ hd with eq|hl|hl
    · exact eq
    · exact ((hv d hd).1.not_ge (he.ge.trans ((hv c hc).2.trans hl))).elim
    · exact ((hv c hc).1.not_ge (he.le.trans ((hv d hd).2.trans hl))).elim

theorem Packed.lefts (h : Packed D S) :
    (S.image Code.l) ∈ (Finset.range (D+1)).powersetCard S.card := by
  have hl (c) (hc : c ∈ S) := (h.valid c hc).1.trans_le (h.valid c hc).2.1
  refine Finset.mem_powersetCard.mpr ⟨?_,Finset.card_image_of_injOn ?_⟩
  · intro z hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hl _ hc).le.trans (h.valid _ hc).2.2))
  · intro c hc d hd he
    rcases h.sep _ hc _ hd with eq|a|a
    · exact eq
    · exact ((hl c hc).not_ge (a.trans_eq he.symm)).elim
    · exact ((hl d hd).not_ge (a.trans_eq he)).elim

theorem Packed.read_le (h : Packed D S) (v : Code → ℕ)
    (hv : ∀ c ∈ S, c.l < v c ∧ v c ≤ c.r) {c : Code} (hc : c ∈ S)
    {z : ℕ} (hz : z ∈ S.image v) (hl : c.l < z) : v c ≤ z := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
  rcases h.sep _ hc _ hd with rfl|a|a
  · exact le_rfl
  · exact (hv _ hc).2.trans (a.trans (hv _ hd).1.le)
  · exact (hl.not_ge ((hv _ hd).2.trans a)).elim

theorem Packed.subset (h : Packed D S) (hu : Packed D U) (he : signature S = signature U) :
    S ⊆ U := by
  intro c hc
  have hl := congrArg Prod.fst he
  change S.image Code.l = U.image Code.l at hl
  obtain ⟨d,hd,hdc⟩ := Finset.mem_image.mp (hl ▸ Finset.mem_image_of_mem Code.l hc :
    c.l ∈ U.image Code.l)
  have eq (v : Code → ℕ) (hv : ∀ a ∈ S, a.l < v a ∧ v a ≤ a.r)
      (hw : ∀ a ∈ U, a.l < v a ∧ v a ≤ a.r) (heq : S.image v = U.image v) : v c = v d := by
    refine le_antisymm (h.read_le v hv hc ?_ (hdc ▸ (hw d hd).1))
      (hu.read_le v hw hd ?_ (hdc.symm ▸ (hv c hc).1))
    · rw [heq]; exact Finset.mem_image_of_mem _ hd
    · rw [← heq]; exact Finset.mem_image_of_mem _ hc
  have hm := eq Code.mark (fun a ha => ⟨(h.valid a ha).1,(h.valid a ha).2.1⟩)
    (fun a ha => ⟨(hu.valid a ha).1,(hu.valid a ha).2.1⟩) (congrArg (fun x => x.2.1) he)
  have hr := eq Code.r (fun a ha => ⟨(h.valid a ha).1.trans_le (h.valid a ha).2.1,le_rfl⟩)
    (fun a ha => ⟨(hu.valid a ha).1.trans_le (hu.valid a ha).2.1,le_rfl⟩) (congrArg (fun x => x.2.2) he)
  have he' : c = d := by
    cases c; cases d; simp only [Code.mark] at hm
    simp_all
  rwa [he']

theorem net_count (D j : ℕ) :
    let N := {S : Finset Code | Packed D S ∧ S.card = j}
    N.Finite ∧ N.ncard ≤ (Nat.choose (D+1) j)^3 := by
  intro N
  let A := (Finset.range (D+1)).powersetCard j
  have hm : MapsTo signature N (↑(A ×ˢ A ×ˢ A) : Set _) := by
    rintro S ⟨hs,hc⟩
    simp only [signature,Finset.mem_coe,Finset.mem_product,A,← hc]
    exact ⟨hs.lefts,hs.coord Code.mark (fun c h => ⟨(hs.valid c h).1,(hs.valid c h).2.1⟩),
      hs.coord Code.r (fun c h => ⟨(hs.valid c h).1.trans_le (hs.valid c h).2.1,le_rfl⟩)⟩
  have hi : InjOn signature N := fun S hs U hu he =>
    Finset.Subset.antisymm (hs.1.subset hu.1 he) (hu.1.subset hs.1 he.symm)
  refine ⟨(Finset.finite_toSet _).of_injOn hm hi, (ncard_le_ncard_of_injOn signature hm hi
    (Finset.finite_toSet _)).trans_eq ?_⟩
  rw [ncard_coe_finset,Finset.card_product,Finset.card_product]
  simp [A,pow_succ,mul_assoc]

end OracleCount.PseudoRegular
