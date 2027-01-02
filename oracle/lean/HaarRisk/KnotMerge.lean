module

public import HaarRisk.KnotFreeMax
public import HaarRisk.KnotRefitWidth
import Mathlib.Tactic

/-! # A pathwise bound from adjacent merges

See oracle/notes/gap-analytic.md, section 1. The proof telescopes the
deficit relative to optimal prefixes, using one-bin and two-bin extensions.
No independence, exact maximisation or fixed tuning is needed. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free
open Finset ListGap Refit

variable {Y : ℝ → ℝ} {k l r δ p L : ℝ} {B : Bins}

def noise (Y : ℝ → ℝ) (B : Bins) :=
  ∑ e ∈ B, energy (fun x => Y x - x^2/2) e.1 e.2

def loss (Y : ℝ → ℝ) (B : Bins) := bias B + noise Y B

theorem noise_nonneg (hB : Valid δ L B) (Y : ℝ → ℝ) : 0 ≤ noise Y B :=
  sum_nonneg fun _ he => div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hB.1.proper _ he).2.1.le)

namespace Merge

def bill (Y : ℝ → ℝ) (a b t : ℝ) := energy (fun x => Y x - t*x) a b

private theorem bill_nonneg (Y : ℝ → ℝ) (t : ℝ) (h : l < r) : 0 ≤ bill Y l r t :=
  div_nonneg (sq_nonneg _) (sub_nonneg.mpr h.le)

theorem split (Y : ℝ → ℝ) (h : l < r) :
    bill Y l r l + bill Y l r r =
      6*((r-l)^3/12) + 2*energy (fun x => Y x - x^2/2) l r := by
  have hh := sub_pos.mpr h
  unfold bill energy
  field_simp
  ring

private theorem centred (Y : ℝ → ℝ) (t : ℝ) (h : l < r) :
    bill Y l r t = energy Y l r - 2*t*(Y r - Y l) + t^2*(r-l) := by
  have hh := sub_pos.mpr h
  unfold bill energy
  field_simp
  ring

theorem pair (Y : ℝ → ℝ) (h : k < l) (h' : l < r) :
    energy Y k l + energy Y l r - energy Y k r =
      bill Y k l l + bill Y l r l - bill Y k r l := by
  rw [centred Y l h,centred Y l h',centred Y l (h.trans h')]
  ring

private theorem extend (hB : Valid δ l B) (hd : 0 < δ) (hl : 0 ≤ l) (hw : δ ≤ r-l)
    (hp : 0 ≤ p) (hc : Continuous Y) :
    optimum δ l p Y + (energy Y l r - p) ≤ optimum δ r p Y := by
  have hlt : l < r := by linarith
  have hne : Nonempty {C : Bins // Valid δ l C} := ⟨⟨_,hB⟩⟩
  rw [← le_sub_iff_add_le]
  apply ciSup_le
  rintro ⟨C,hC⟩
  have hI : Piece l r {(l,r)} := Patch.singleton hlt trivial trivial
  have hD : Valid δ r (C ∪ {(l,r)}) := by
    refine ⟨hC.1.append hI hl hlt.le,?_⟩
    intro e he
    rcases mem_union.mp he with hh|hh
    · exact hC.2 _ hh
    obtain rfl := mem_singleton.mp hh
    exact hw
  have hscore : score Y p (C ∪ {(l,r)}) ≤ optimum δ r p Y :=
    le_ciSup (bounded hd (hl.trans hlt.le) hp hc) (⟨_,hD⟩ : {D : Bins // Valid δ r D})
  rw [score,sum_union (hC.1.disjoint hI),sum_singleton] at hscore
  exact le_sub_iff_add_le.mpr hscore

private def total (Y : ℝ → ℝ) (B : Bins) :=
  ∑ e ∈ B, (bill Y e.1 e.2 e.1 + bill Y e.1 e.2 e.2)

private theorem step (he : (l,r) ∈ B) :
    score Y p B = score Y p (B.erase (l,r)) + (energy Y l r - p) :=
  (sum_erase_add B (fun e => energy Y e.1 e.2 - p) he).symm

private theorem prefix_bound (hd : 0 < δ) (hp : 0 ≤ p) (hc : Continuous Y)
    (hB : Valid δ L B) (hne : B.Nonempty) :
    ∃ l, (l,L) ∈ B ∧ 0 ≤ l ∧ l < L ∧ Valid δ l (B.erase (l,L)) ∧
      p*(B.card-1:ℝ) + bill Y l L L ≤ total Y B +
        deficit Y δ L p B + deficit Y δ l p (B.erase (l,L)) := by
  induction B using Finset.strongInductionOn generalizing L with
  | _ B ih =>
    obtain ⟨l,he,hl,hlt,hD⟩ := drop_last hB hne
    refine ⟨l,he,hl,hlt,hD,?_⟩
    let D := B.erase (l,L)
    have hs : total Y B = total Y D + (bill Y l L l + bill Y l L L) :=
      (sum_erase_add B (fun e => bill Y e.1 e.2 e.1 + bill Y e.1 e.2 e.2) he).symm
    have hlen : δ ≤ L-l := hB.2 _ he
    have hcard : (B.card:ℝ)-1 = D.card := by
      unfold D
      rw [card_erase_of_mem he,Nat.cast_sub (card_pos.mpr hne),Nat.cast_one]
    rw [hs,hcard]
    rcases D.eq_empty_or_nonempty with h|h
    · have h1 := deficit_nonneg hd (hl.trans hlt.le) hp hc hB
      have h2 : 0 ≤ deficit Y δ l p D := deficit_nonneg hd hl hp hc hD
      change p * (D.card:ℝ) + _ ≤ total Y D + _ + _ + deficit Y δ l p D
      rw [h] at h2 ⊢
      simp only [card_empty,Nat.cast_zero,mul_zero,total,sum_empty]
      linarith only [h1,h2,bill_nonneg Y l hlt]
    obtain ⟨k,hf,hk,hkl,hE,H⟩ := ih D (erase_ssubset he) hD h
    have hm := extend hE hd hk (by linarith : δ ≤ L-k) hp hc
    unfold deficit at H ⊢
    have hstep : score Y p B = score Y p D + _ := step he
    have hstep' : score Y p D = score Y p (D.erase (k,l)) + _ := step hf
    change p * (D.card:ℝ) + _ ≤ total Y D + _ + _ + (optimum δ l p Y - score Y p D)
    linarith only [H,hm,hstep,hstep',pair Y hkl hlt,bill_nonneg Y l (hkl.trans hlt)]

/-- The price paid for internal knots is bounded by bias, noise and twice
the global deficit. It suffices to compare with all feasible merges. -/
theorem bound (hd : 0 < δ) (hp : 0 ≤ p) (hc : Continuous Y)
    (hB : Valid δ L B) (hL : 0 < L) :
    p*(B.card-1:ℝ) ≤ 6*bias B + 2*noise Y B + 2*deficit Y δ L p B := by
  obtain ⟨e,he,_⟩ := hB.1.covers 0 ⟨le_rfl,hL⟩
  obtain ⟨l,hi,hl,hlt,hD,H⟩ := prefix_bound hd hp hc hB ⟨e,he⟩
  have hlen : δ ≤ L-l := hB.2 _ hi
  have hm := extend hD hd hl hlen hp hc
  have ht : total Y B = 6*bias B + 2*noise Y B := by
    rw [total,bias,noise,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun e he => split Y (hB.1.proper e he).2.1
  unfold deficit at H ⊢
  linarith only [H,hm,step (Y := Y) (p := p) hi,ht,bill_nonneg Y L hlt]

end Merge
end OracleCount.Knot.Free
