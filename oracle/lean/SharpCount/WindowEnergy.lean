module

public import Count.Stopping

/-! # Energy of a curve on disjoint cells

The energy of a curve on an interval is at least the sum of its energies on disjoint subintervals.
`HasEnergyOn` only states an upper bound, so the energies of the cells are chosen as suprema. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

variable {u v : ℝ → ℝ} {l r E a b : ℝ}

/-- The sums of squared increments over widths, for finite families of disjoint intervals. -/
def energySums (u : ℝ → ℝ) (l r : ℝ) : Set ℝ :=
  {x | ∃ (N : ℕ) (s t : Fin N → ℝ), DisjointIntervals l r s t ∧
    x = ∑ i, (u (t i) - u (s i))^2 / (t i - s i)}

theorem zero_mem_energySums (u : ℝ → ℝ) (l r : ℝ) : 0 ∈ energySums u l r :=
  ⟨0, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, by simp⟩

theorem energySums_bdd (hu : HasEnergyOn u l r E) : BddAbove (energySums u l r) :=
  ⟨E, by rintro _ ⟨N, s, t, h, rfl⟩; exact hu.bound h⟩

/-- The supremum of the sums is an energy bound. -/
theorem hasEnergyOn_sup (hu : HasEnergyOn u l r E) :
    HasEnergyOn u l r (sSup (energySums u l r)) := by
  refine ⟨le_csSup (energySums_bdd hu) (zero_mem_energySums u l r), ?_⟩
  intro ι _ s t h
  refine le_csSup (energySums_bdd hu) ?_
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, s ∘ e, t ∘ e, ⟨fun i => h.left _, fun i => h.lt _, fun i => h.right _,
    fun i j hij => h.sep fun he => hij (e.injective he)⟩, ?_⟩
  exact (e.sum_comp fun i => (u (t i) - u (s i))^2 / (t i - s i)).symm

/-- Energies of disjoint cells add up to at most the total energy. -/
theorem energy_split {ι : Type} [Fintype ι] {c d : ι → ℝ} (hu : HasEnergyOn u l r E)
    (h : DisjointIntervals l r c d) :
    ∃ e : ι → ℝ, (∀ i, HasEnergyOn u (c i) (d i) (e i)) ∧ ∑ i, e i ≤ E := by
  have hi (i : ι) : HasEnergyOn u (c i) (d i) E := hu.mono (h.left i) (h.right i) le_rfl
  refine ⟨fun i => sSup (energySums u (c i) (d i)), fun i => hasEnergyOn_sup (hi i), ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hc : (0:ℝ) < Fintype.card ι + 1 := by positivity
  have hx (i : ι) := exists_lt_of_lt_csSup ⟨0, zero_mem_energySums u (c i) (d i)⟩
    (sub_lt_self (sSup (energySums u (c i) (d i))) (div_pos hδ hc))
  choose x hx hlt using hx
  choose N p q hd he using hx
  have hs : DisjointIntervals l r (fun z : Σ i, Fin (N i) => p z.1 z.2) fun z => q z.1 z.2 := by
    refine ⟨fun z => (h.left _).trans ((hd z.1).left z.2), fun z => (hd z.1).lt z.2,
      fun z => ((hd z.1).right z.2).trans (h.right _), ?_⟩
    rintro ⟨i, a⟩ ⟨j, b⟩ hne
    by_cases hij : i = j
    · subst j
      exact (hd i).sep (show a ≠ b from fun e => hne (by cases e; rfl))
    · exact (h.sep hij).imp
        (fun ht => ((hd i).right a).trans (ht.trans ((hd j).left b)))
        (fun ht => ((hd j).right b).trans (ht.trans ((hd i).left a)))
  have hb := hu.bound hs
  rw [Fintype.sum_sigma] at hb
  simp only [← he] at hb
  have h1 : ∑ i, sSup (energySums u (c i) (d i)) ≤ ∑ i, (x i + δ/(Fintype.card ι + 1)) :=
    Finset.sum_le_sum fun i _ => by linarith [hlt i]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 : (Fintype.card ι:ℝ) * (δ/(Fintype.card ι + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ hc]; nlinarith
  linarith

/-- Undo an affine change of time. -/
theorem energy_affine (hb : 0 < b)
    (hu : HasEnergyOn (fun x => v (a+b*x)/√b) l r E) : HasEnergyOn v (a+b*l) (a+b*r) E := by
  refine ⟨hu.nonneg, ?_⟩
  intro ι _ s t h
  have hc (x : ℝ) : a + b*((x-a)/b) = x := by field_simp; ring
  have h' : DisjointIntervals l r (fun i => (s i - a)/b) (fun i => (t i - a)/b) := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · rw [le_div_iff₀ hb]; linarith [h.left i]
    · exact div_lt_div_of_pos_right (by linarith [h.lt i]) hb
    · rw [div_le_iff₀ hb]; linarith [h.right i]
    · exact (h.sep hij).imp (fun h => div_le_div_of_nonneg_right (by linarith) hb.le)
        fun h => div_le_div_of_nonneg_right (by linarith) hb.le
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (hu.bound h')
  have := sub_pos.mpr (h.lt i)
  simp only [hc]
  rw [← sub_div, div_pow, Real.sq_sqrt hb.le,
    show (t i - a)/b - (s i - a)/b = (t i - s i)/b by ring]
  field_simp

end OracleCount.SharpCount
