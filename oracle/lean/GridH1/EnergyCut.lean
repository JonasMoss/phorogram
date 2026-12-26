module

public import Count.Dyadic
public import GridCounts.Visited

/-! Energy charges at a positive threshold and counts of visited dyadic descendants. -/

open Set OracleCount.Dyadic
open scoped Classical

noncomputable section
@[expose] public section
namespace OracleCount

variable {E : ℝ} {v : ℝ → ℝ}

/-- Every disjoint interval that fails the energy test at threshold `e`
contains a finite family of increments witnessing a charge of at least `e`. -/
theorem HasEnergyOn.failing_card_at {l r e : ℝ} {ι : Type} [Fintype ι] {s t : ι → ℝ}
    (hv : HasEnergyOn v l r E) (he : 0 < e) (h : DisjointIntervals l r s t)
    (hf : ∀ i, ¬ HasEnergyOn v (s i) (t i) e) : (Fintype.card ι : ℝ) * e ≤ E := by
  have hw (i : ι) : ∃ (κ : Type) (_ : Fintype κ) (p q : κ → ℝ),
      DisjointIntervals (s i) (t i) p q ∧
      e < ∑ j, (v (q j) - v (p j)) ^ 2 / (q j - p j) := by
    by_contra! hn
    exact hf i ⟨he.le, fun {κ} inst {p q} hpq => hn κ inst p q hpq⟩
  choose κ F p q hd hcharge using hw
  let P (z : Σ i, κ i) := p z.1 z.2
  let Q (z : Σ i, κ i) := q z.1 z.2
  have hu : DisjointIntervals l r P Q := by
    refine ⟨fun z => (h.left _).trans ((hd z.1).left z.2),
      fun z => (hd z.1).lt z.2,
      fun z => ((hd z.1).right z.2).trans (h.right _), ?_⟩
    rintro ⟨i,a⟩ ⟨j,b⟩ hne
    by_cases hij : i = j
    · subst j
      exact (hd i).sep (show a ≠ b from fun e => hne (by cases e; rfl))
    · exact (h.sep hij).imp
        (fun ht => ((hd i).right a).trans (ht.trans ((hd j).left b)))
        (fun ht => ((hd j).right b).trans (ht.trans ((hd i).left a)))
  have hb := hv.bound hu
  rw [Fintype.sum_sigma] at hb
  apply le_trans _ hb
  simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hcharge i).le)

/-- If every visited level-`N` cell fails the energy test at `e`, then the
visited cells `j` levels deeper lie over at most `E / e` such parents. -/
theorem HasEnergyOn.failing_descendants_card {e : ℝ} {N : ℕ} {S : Finset ℕ} {τ : ℕ → ℝ}
    (hv : HasEnergyOn v 0 1 E) (he : 0 < e) (ht : ∀ i ∈ S, τ i ∈ Ioc (0:ℝ) 1)
    (hf : ∀ i ∈ S, ¬ HasEnergyOn v (left N (cellOf N (τ i))) (right N (cellOf N (τ i))) e)
    (j : ℕ) :
    ((S.image fun i => cellOf (N+j) (τ i)).card : ℝ) ≤ (2:ℝ)^j * (E / e) := by
  let P := S.image fun i => cellOf N (τ i)
  have valid (k : ℕ) (hk : k ∈ P) : k < 2^N ∧ ¬ HasEnergyOn v (left N k) (right N k) e := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨cellOf_lt (ht i hi).1 (ht i hi).2, hf i hi⟩
  have charge := hv.failing_card_at he (level_intervals P (fun k hk => (valid k hk).1))
    (fun i => (valid i i.property).2)
  rw [Fintype.card_coe] at charge
  have sub : (S.image fun i => cellOf (N+j) (τ i)) ⊆
      (Finset.range (2^j) ×ˢ P).image (fun z => z.1 + 2^j * z.2) := by
    intro k hk
    have parent : k / 2^j ∈ P := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      rw [cellOf_div (by omega) (ht i hi).1, Nat.add_sub_cancel]
      exact Finset.mem_image_of_mem _ hi
    exact Finset.mem_image.mpr ⟨(k % 2^j, k / 2^j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), parent⟩, Nat.mod_add_div _ _⟩
  have card := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_range] at card
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_div_iff₀ he).mpr charge) (by positivity))
  exact_mod_cast card

end OracleCount
